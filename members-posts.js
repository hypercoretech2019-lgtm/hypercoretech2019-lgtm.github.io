/**
 * פוסטים לחברי הקהילה בלבד.
 *
 * הטקסט, התמונות והסרטון מוצפנים במכשיר לפני שהם יוצאים ממנו. מפתח הקהילה נעטף בנפרד לכל חבר שהמנהל אישר, ולכן
 * אורח, מי שעוד לא אושר וקהילה אחרת לא יכולים לפתוח אותם, וגם לא השרתים. כשחבר מוסר או נחסם נוצר מפתח חדש.
 * הפוסטים האלה לא נושאים את תג הרשת הרגיל, ולכן שום מסך אחר לא קורא אותם.
 *
 * key record: kind 30078 by the admin (or a member manager), d `sos-mkey:<tag>:<part>`, up to PART members in each:
 *   { v, id, at, w: { <pubkey>: wrapped key }, prev: the earlier keys, sealed with this one }
 *   When the admin key is replaced, the old one hands its keys to the new one: d `sos-mkey-pass:<tag>`, { w, prev }.
 * post / comment: kind 1, `t` <tag>-members, content `enc.mem.v1.<key id>.<base64 of iv + AES-GCM>` of { content, tags, files }.
 * file: AES-GCM with a key of its own, inside a small picture file, because that is what the file servers accept.
 */
(function initMembersPosts(window) {
  'use strict';

  const App = window.NostrApp || (window.NostrApp = {});
  const PREFIX = 'enc.mem.v1.';
  const KEY_KIND = 30078;
  const PART = 20; // a community's own server finds a record by its first 24 tags
  const MAX_SEALED = 250 * 1024;
  const SAVED_POSTS = 400; // comments included
  const SAVED_CHARS = 1500000;
  const HEX64 = /^[0-9a-f]{64}$/;
  const HASH_IN = /[0-9a-f]{64}/gi;

  const low = (v) => String(v || '').toLowerCase();
  const now = () => Math.floor(Date.now() / 1000);
  const net = () => String(App.NETWORK_TAG || '');
  const postTag = () => net() + '-members';
  const keyTag = () => net() + '-keys';
  const me = () => (App.guestMode !== true && HEX64.test(low(App.publicKey)) && App.SosCryptoSigner?.hasIdentityKey?.() ? low(App.publicKey) : '');
  const MS = () => App.MembershipState || window.SosMembershipState;
  const GCS = () => App.GroupControlState || window.SosGroupControlState;
  const tagsOf = (ev, name) => ((ev && ev.tags) || []).filter((t) => Array.isArray(t) && t[0] === name).map((t) => String(t[1] || ''));
  const parentOf = (ev) => tagsOf(ev, 'e')[0] || '';
  const verified = (ev) => { try { return App.strictVerifyNostrEvent(ev) === true; } catch (_e) { return false; } };
  const read = (k) => { try { return JSON.parse(window.localStorage.getItem(k) || 'null'); } catch (_e) { return null; } };
  const write = (k, v) => { try { window.localStorage.setItem(k, JSON.stringify(v)); return true; } catch (_e) { return false; } };

  // ---------------------------------------------------------------- bytes and ciphers

  const utf8 = new TextEncoder();
  const b64 = (bytes) => {
    let s = '';
    for (let i = 0; i < bytes.length; i += 0x8000) s += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
    return btoa(s);
  };
  const unb64 = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
  const hex = (buf) => Array.from(new Uint8Array(buf), (b) => b.toString(16).padStart(2, '0')).join('');
  const sha256 = async (bytes) => hex(await crypto.subtle.digest('SHA-256', bytes));
  const random = (n) => crypto.getRandomValues(new Uint8Array(n));
  const aes = (raw, use) => crypto.subtle.importKey('raw', raw, 'AES-GCM', false, [use]);

  async function encrypt(raw, bytes) {
    const iv = random(12);
    const body = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, await aes(raw, 'encrypt'), bytes));
    const out = new Uint8Array(12 + body.length);
    out.set(iv);
    out.set(body, 12);
    return out;
  }
  const decrypt = async (raw, packed) =>
    new Uint8Array(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: packed.subarray(0, 12) }, await aes(raw, 'decrypt'), packed.subarray(12)));
  const sealJson = async (raw, obj) => b64(await encrypt(raw, utf8.encode(JSON.stringify(obj))));
  const openJson = async (raw, text) => JSON.parse(new TextDecoder().decode(await decrypt(raw, unb64(text))));

  // ---------------------------------------------------------------- who

  const admin = () => low((App.adminSourceKeys || [])[0]);
  const approved = (pk) => MS()?.isApproved?.(pk) === true;
  /** The same people who may approve and remove members. */
  const mayGiveKeys = (pk) => pk === admin() || (approved(pk) && (GCS()?.getCapabilities?.(pk) || []).includes('MANAGE_MEMBERS'));
  /** Everybody who is allowed to read, or null while the signed list was not read yet. */
  function readers() {
    const ms = MS();
    if (!ms || !ms.getVerifiedControlOrNull?.()) return null;
    const state = ms.getVerifiedControlOrNull();
    const helpers = Object.keys(state.capabilities || {}).filter((pk) => !(state.capabilities[pk] || []).some((c) => /^FINALIZE_/.test(c)));
    return new Set([admin()].concat(ms.getActiveMembers().map(low), helpers.map(low)).filter((pk) => HEX64.test(pk) && approved(pk)));
  }

  // ---------------------------------------------------------------- my keys, and the posts this device knows

  const mine = { who: '', keys: new Map(), posts: new Map() }; // key id -> { raw, at }, event id -> the sealed event
  const files = new Map(); // hash of the encrypted file -> { key, type }
  const views = new Map(); // event id -> the opened post or comment
  const waiting = new Map(); // comments and posts whose key is not here yet
  const storeKey = (pk) => 'sos_members_v1:' + net() + ':' + pk;

  function load() {
    if (mine.who === me()) return;
    mine.who = me();
    [mine.keys, mine.posts, files, views, waiting, late].forEach((m) => m.clear());
    const saved = mine.who && read(storeKey(mine.who));
    ((saved && saved.keys) || []).forEach((k) => mine.keys.set(k[0], { raw: unb64(k[1]), at: k[2] }));
    ((saved && saved.posts) || []).forEach((ev) => mine.posts.set(ev.id, ev));
  }

  let saveTimer = 0;
  function save() {
    clearTimeout(saveTimer);
    saveTimer = setTimeout(() => {
      if (!mine.who || mine.who !== me()) return;
      const gone = App.deletedEventIds instanceof Set ? App.deletedEventIds : new Set();
      let room = SAVED_CHARS;
      const posts = Array.from(mine.posts.values()).filter((ev) => !gone.has(ev.id)).sort((a, b) => b.created_at - a.created_at)
        .filter((ev, i) => i < SAVED_POSTS && (room -= ev.content.length + 400) > 0);
      const keys = Array.from(mine.keys, ([id, k]) => [id, b64(k.raw), k.at]);
      if (!write(storeKey(mine.who), { keys, posts })) write(storeKey(mine.who), { keys, posts: [] });
    }, 400);
  }

  /** The newest key; new posts are sealed with it. */
  const current = () => Array.from(mine.keys).filter((k) => k[1].at > 0).sort((a, b) => b[1].at - a[1].at || (a[0] < b[0] ? -1 : 1))[0] || null;

  function accept(ev) {
    return !!ev && ev.kind === KEY_KIND && tagsOf(ev, 't').includes(keyTag()) && mayGiveKeys(low(ev.pubkey)) && verified(ev);
  }

  /** From the key that was the admin before me. With it I can only read older posts; nothing new is sealed with it. */
  const passedOn = (ev) => tagsOf(ev, 'd')[0] === 'sos-mkey-pass:' + net() && me() === admin() && MS().contentUntil?.(low(ev.pubkey)) > 0
    && tagsOf(ev, 't').includes(keyTag()) && verified(ev);

  async function takePassed(ev) {
    const raw = unb64(await App.SosCryptoSigner.fileKeyUnwrap(JSON.parse(ev.content).w, ev.pubkey));
    const size = mine.keys.size;
    (await openJson(raw, JSON.parse(ev.content).prev)).forEach((k) => { if (!mine.keys.has(k[0])) mine.keys.set(k[0], { raw: unb64(k[1]), at: 0 }); });
    if (mine.keys.size === size) return;
    save();
    retry();
    giveSoon(3000);
  }

  /** This key is not the admin any more: what it held goes to the new one. */
  async function passOn() {
    if (!mine.keys.size || !read(sentKey()) || !HEX64.test(admin()) || admin() === me()) return;
    const raw = random(32);
    const ev = await App.SosCryptoSigner.signP2pFile({
      kind: KEY_KIND, pubkey: App.publicKey, created_at: now(),
      tags: [['d', 'sos-mkey-pass:' + net()], ['t', keyTag()], ['p', admin()]],
      content: JSON.stringify({
        v: 1, w: await App.SosCryptoSigner.fileKeyWrap(b64(raw), admin()),
        prev: await sealJson(raw, Array.from(mine.keys, ([id, k]) => [id, b64(k.raw), k.at])),
      }),
    });
    await publish(ev);
  }

  function retry() {
    const again = Array.from(waiting.values());
    waiting.clear();
    again.forEach(take);
  }

  const late = new Map();
  function takeLate() {
    const again = Array.from(late.values());
    late.clear();
    again.forEach((ev) => takeKey(ev).catch(() => {}));
  }

  /** A record with a key for me. */
  async function takeKey(ev) {
    if (passedOn(ev)) return takePassed(ev);
    if (!accept(ev)) {
      // Who signed it may be known only after the signed list is read.
      if (late.size < 60) late.set(ev.id, ev);
      return;
    }
    try {
      const body = JSON.parse(ev.content);
      const wrapped = body.w && body.w[me()];
      if (!wrapped || mine.keys.has(body.id)) return;
      const raw = unb64(await App.SosCryptoSigner.fileKeyUnwrap(wrapped, ev.pubkey));
      if (raw.length !== 32 || (await sha256(raw)).slice(0, 16) !== body.id) return;
      const before = body.prev ? await openJson(raw, body.prev).catch(() => []) : [];
      before.forEach((k) => { if (!mine.keys.has(k[0])) mine.keys.set(k[0], { raw: unb64(k[1]), at: Number(k[2]) || 0 }); });
      mine.keys.set(body.id, { raw, at: Math.min(Number(body.at) || 0, now() + 600) });
      save();
      syncChoice();
      retry();
    } catch (_e) { /* not for this account */ }
  }

  // ---------------------------------------------------------------- giving the keys (admin and member managers)

  const sentKey = () => 'sos_members_sent_v1:' + net() + ':' + me();
  let giving = null;
  let giveTimer = 0;

  function giveSoon(ms) {
    if (!me() || !mayGiveKeys(me())) return;
    clearTimeout(giveTimer);
    giveTimer = setTimeout(() => {
      giving = (giving || Promise.resolve()).then(give).catch((err) => console.warn('[members] keys', err?.message || err));
    }, ms);
  }

  async function publish(ev) {
    const sent = await Promise.allSettled([].concat(App.pool.publish(App.relayUrls, ev)));
    return sent.some((r) => r.status === 'fulfilled');
  }

  /**
   * Brings the records to what they should be: everybody who is approved has the newest key, and somebody who was
   * removed or blocked does not. Nothing is sent when that is already so.
   */
  async function give() {
    load();
    const who = me();
    const all = readers();
    if (!who || !mayGiveKeys(who) || !all || !all.has(who)) return;
    // What was given is read once a day, and again when another admin device changed it.
    let sent = read(sentKey());
    const top = current();
    if (!sent || Date.now() - sent.readAt > 86400000 || (top && sent.id !== top[0])) {
      const authors = Array.from(all).filter(mayGiveKeys);
      const found = (await App.pool.querySync(App.relayUrls, { kinds: [KEY_KIND], authors, '#t': [keyTag()] })) || [];
      for (const ev of found) await takeKey(ev);
      const best = current();
      sent = { id: best ? best[0] : '', readAt: Date.now(), parts: [], others: [] };
      found.filter((ev) => best && accept(ev)).sort((a, b) => b.created_at - a.created_at).forEach((ev) => {
        let body = null;
        try { body = JSON.parse(ev.content); } catch (_e) { return; }
        if (body.id !== best[0]) return;
        const part = Number(tagsOf(ev, 'd')[0].split(':').pop());
        if (low(ev.pubkey) !== who) sent.others.push(...Object.keys(body.w || {}));
        else if (!sent.parts[part]) sent.parts[part] = Object.entries(body.w || {});
      });
      for (let i = 0; i < sent.parts.length; i += 1) sent.parts[i] = sent.parts[i] || [];
      sent.ring = mine.keys.size;
    }
    let best = current();
    const have = new Set(sent.parts.flat().map((w) => w[0]).concat(sent.others));
    const gone = Array.from(have).some((pk) => !all.has(pk));
    // Only the admin makes the first key, so that there are never two.
    if (!best && who !== admin()) return;
    if (!best || gone) {
      const raw = random(32);
      const id = (await sha256(raw)).slice(0, 16);
      mine.keys.set(id, { raw, at: Math.max(now(), best ? best[1].at + 1 : 0) });
      save();
      best = current();
      sent = { id, readAt: Date.now(), parts: sent.parts.map(() => []), others: [], changed: sent.parts.map((_p, i) => i), ring: mine.keys.size };
      have.clear();
    }
    const changed = new Set(sent.changed || []);
    // Older keys that were learned since go to everybody, with the records that are already out.
    if (who === admin() && sent.ring !== mine.keys.size) sent.parts.forEach((_p, i) => changed.add(i));
    sent.ring = mine.keys.size;
    let n = 0;
    for (const pk of all) {
      if (have.has(pk)) continue;
      n += 1;
      if (n % 10 === 0) await new Promise((r) => setTimeout(r, 0)); // a large community must not freeze the page
      const wrapped = await App.SosCryptoSigner.fileKeyWrap(b64(best[1].raw), pk);
      let i = sent.parts.findIndex((p) => p.length < PART);
      if (i < 0) i = sent.parts.push([]) - 1;
      sent.parts[i].push([pk, wrapped]);
      changed.add(i);
    }
    if (!changed.size) {
      write(sentKey(), sent);
      syncChoice();
      return;
    }
    const before = Array.from(mine.keys).filter(([id]) => id !== best[0]).map(([id, k]) => [id, b64(k.raw), k.at]);
    const prev = before.length ? await sealJson(best[1].raw, before) : '';
    for (const i of Array.from(changed)) {
      const ev = await App.SosCryptoSigner.signP2pFile({
        kind: KEY_KIND,
        pubkey: App.publicKey,
        created_at: Math.max(now(), best[1].at),
        tags: [['d', 'sos-mkey:' + net() + ':' + i], ['t', keyTag()]].concat(sent.parts[i].map((w) => ['p', w[0]])),
        content: JSON.stringify({ v: 1, id: best[0], at: best[1].at, w: Object.fromEntries(sent.parts[i]), prev }),
      });
      if (await publish(ev)) changed.delete(i);
      await new Promise((r) => setTimeout(r, 150)); // relays refuse many records at once
    }
    // What was not sent is sent on the next turn.
    sent.changed = Array.from(changed);
    write(sentKey(), sent);
    syncChoice();
    console.log('[members] keys given', { members: all.size, left: changed.size });
    if (changed.size) giveSoon(60000);
  }

  // ---------------------------------------------------------------- reading posts

  const isSealed = (ev) => !!ev && ev.kind === 1 && typeof ev.content === 'string' && ev.content.indexOf(PREFIX) === 0;

  /** The post as it was written, or null: no key, not a member, or not from this community. */
  async function open(ev) {
    if (!isSealed(ev)) return ev;
    if (!me() || !approved(me())) return null;
    load();
    if (views.has(ev.id)) return views.get(ev.id);
    const [id, text] = ev.content.slice(PREFIX.length).split('.');
    const key = mine.keys.get(id);
    if (!key) {
      if (waiting.size < 500) waiting.set(ev.id, ev);
      return null;
    }
    if (!tagsOf(ev, 't').includes(postTag()) || !verified(ev)) return null;
    try {
      const body = await openJson(key.raw, text);
      Object.entries(body.files || {}).forEach(([hash, f]) => { if (HEX64.test(hash) && f && f.k) files.set(hash, { key: f.k, type: String(f.m || '') }); });
      const tags = (Array.isArray(body.tags) ? body.tags : []).filter((t) => Array.isArray(t) && t[0] !== 'e' && (t[0] !== 't' || t[1] === 'sos-album'));
      const view = {
        id: ev.id, pubkey: ev.pubkey, kind: 1, created_at: ev.created_at, sig: ev.sig, content: String(body.content || ''),
        tags: tags.concat([['t', net()]], (ev.tags || []).filter((t) => t[0] === 'e')), membersOnly: true,
      };
      Object.defineProperty(view, 'sealed', { value: ev });
      views.set(ev.id, view);
      return view;
    } catch (_e) {
      return null;
    }
  }
  const openAll = async (list) => (await Promise.all((list || []).map(open))).filter(Boolean);

  const fresh = new Map(); // opened and not yet in the feed
  let showTimer = 0;
  function showSoon() {
    clearTimeout(showTimer);
    showTimer = setTimeout(() => {
      if (!App.showGroupPosts || !me()) return;
      const items = Array.from(fresh.values()).filter((ev) => !App.deletedEventIds?.has(ev.id));
      fresh.clear();
      if (!items.length) return;
      App.showGroupPosts(items.map((event) => ({ event, group: '' }))).catch(() => {});
      App.checkRemovals?.(items.map((ev) => ev.id));
    }, 150);
  }

  function showMissing() {
    views.forEach((v, id) => { if (!parentOf(v) && !App.hasFeedPost?.(id)) fresh.set(id, v); });
    if (fresh.size) showSoon();
  }

  /** A sealed record that arrived from anywhere. */
  async function take(ev) {
    if (!isSealed(ev) || !me()) return null;
    const view = await open(ev);
    if (!view) return null;
    if (!mine.posts.has(ev.id)) {
      mine.posts.set(ev.id, ev);
      save();
    }
    if (parentOf(ev)) await App.registerComment?.(view, parentOf(ev), { opened: true });
    else if (!App.hasFeedPost?.(ev.id) && !fresh.has(ev.id)) {
      fresh.set(ev.id, view);
      showSoon();
    }
    return view;
  }

  // ---------------------------------------------------------------- writing

  const canWrite = () => {
    load();
    return !!me() && approved(me()) && !!current();
  };

  /** Every uploaded file of a post for the members is encrypted, and no file of a post for everybody is. */
  function fits({ content, mediaTags, tags }, members) {
    const urls = (String(content || '').match(/https?:\/\/\S+/g) || []).concat((mediaTags || tags || []).filter((t) => t[0] === 'media').map((t) => String(t[2] || '')));
    return urls.filter((u) => /^https?:/i.test(u) && (members || hashOf(u))).every((u) => files.has(hashOf(u)) === members);
  }

  /** `{ content, tags }` of a post or a comment -> what is published. */
  async function seal({ content, tags }, parent) {
    const key = canWrite() && current();
    if (!key) throw Object.assign(new Error('NO_KEY'), { code: 'NO_KEY' });
    if (!parent && !fits({ content, tags }, true)) throw Object.assign(new Error('OPEN_FILE'), { code: 'OPEN_FILE' });
    const own = {};
    (content + ' ' + JSON.stringify(tags || [])).replace(HASH_IN, (h) => {
      const f = files.get(low(h));
      if (f) own[low(h)] = { k: f.key, m: f.type };
      return h;
    });
    const sealed = PREFIX + key[0] + '.' + await sealJson(key[1].raw, { content, tags: (tags || []).filter((t) => t[0] !== 't' || t[1] === 'sos-album'), files: own });
    if (sealed.length > MAX_SEALED) throw Object.assign(new Error('TOO_LARGE'), { code: 'TOO_LARGE' });
    // The addresses of the encrypted files are outside, so that the community's own server keeps a copy of them.
    const urls = Array.from(new Set((content.match(/https?:\/\/\S+/g) || []).map((u) => u.split('#')[0]).filter((u) => own[hashOf(u)])));
    return {
      content: sealed,
      tags: [['t', postTag()]].concat(parent ? [['e', parent, '', 'root'], ['e', parent, '', 'reply']] : [], urls.map((u) => ['media', 'image/jpeg', u, hashOf(u)])),
    };
  }

  // ---------------------------------------------------------------- files

  const hashOf = (url) => low((String(url || '').match(/\/([0-9a-f]{64})(?:\.[a-z0-9]+)?(?:[?#]|$)/i) || [])[1]);
  const MAGIC = utf8.encode('SOSMEM01');
  // A 1x1 picture. The encrypted bytes are its comment.
  const PICTURE = unb64('/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAgGBgcGBQgHBwcJCQgKDBQNDAsLDBkSEw8UHRofHh0aHBwgJC4nICIsIxwcKDcpLDAxNDQ0Hyc5PTgyPC4zNDL/2wBDAQkJCQwLDBgNDRgyIRwhMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjIyMjL/wAARCAABAAEDASIAAhEBAxEB/8QAFQABAQAAAAAAAAAAAAAAAAAAAAn/xAAUEAEAAAAAAAAAAAAAAAAAAAAA/8QAFQEBAQAAAAAAAAAAAAAAAAAAAAX/xAAUEQEAAAAAAAAAAAAAAAAAAAAA/9oADAMBAAIQAxAAAAGcP//EABQQAQAAAAAAAAAAAAAAAAAAAAD/2gAIAQEAAQUCf//EABQRAQAAAAAAAAAAAAAAAAAAAAD/2gAIAQMBAT8Bf//EABQRAQAAAAAAAAAAAAAAAAAAAAD/2gAIAQIBAT8Bf//Z');
  const COMMENT = 65533;

  function wrapFile(bytes) {
    const parts = [PICTURE.subarray(0, 2), new Uint8Array([0xff, 0xfe, 0, MAGIC.length + 2]), MAGIC];
    for (let at = 0; at < bytes.length; at += COMMENT) {
      const piece = bytes.subarray(at, at + COMMENT);
      const len = piece.length + 2;
      parts.push(new Uint8Array([0xff, 0xfe, len >> 8, len & 255]), piece);
    }
    parts.push(PICTURE.subarray(2));
    return new Blob(parts, { type: 'image/jpeg' });
  }
  function unwrapFile(bytes) {
    const pieces = [];
    let at = 2;
    while (bytes[at] === 0xff && bytes[at + 1] === 0xfe) {
      const len = (bytes[at + 2] << 8) | bytes[at + 3];
      pieces.push(bytes.subarray(at + 4, at + 2 + len));
      at += 2 + len;
    }
    if (new TextDecoder().decode(pieces.shift()) !== 'SOSMEM01') throw new Error('not a members file');
    const out = new Uint8Array(pieces.reduce((n, p) => n + p.length, 0));
    pieces.reduce((n, p) => { out.set(p, n); return n + p.length; }, 0);
    return out;
  }

  /** Encrypts a picture or a video and uploads it. Returns its address; a video's address ends with `#v.mp4`. */
  async function uploadFile(blob, opts) {
    const raw = random(32);
    const wire = wrapFile(await encrypt(raw, new Uint8Array(await blob.arrayBuffer())));
    const hash = await sha256(await wire.arrayBuffer());
    const url = await App.uploadToBlossom(wire, Object.assign({}, opts, { sameFile: hash }));
    files.set(hash, { key: b64(raw), type: blob.type || 'application/octet-stream' });
    Promise.resolve(App.cacheMedia?.(url, hash, wire, 'image/jpeg', { pinned: true })).catch(() => {});
    Promise.resolve(App.registerFileAvailability?.(hash, wire, 'image/jpeg')).catch(() => {});
    return url.split('#')[0] + (/^video\//.test(blob.type) ? '#v.mp4' : '');
  }

  const isFile = (hash) => files.has(low(hash));
  const opened = new Map(); // the last few files that were opened
  /** The real file behind an encrypted one. Any other file is returned as it is. Only kept in memory. */
  function openFile(hash, blob) {
    const h = low(hash);
    const f = files.get(h);
    if (!f || !blob) return Promise.resolve(blob || null);
    if (!opened.has(h)) {
      const job = blob.arrayBuffer().then((b) => decrypt(unb64(f.key), unwrapFile(new Uint8Array(b)))).then((plain) => new Blob([plain], { type: f.type }));
      job.catch(() => opened.delete(h));
      opened.set(h, job);
      if (opened.size > 6) opened.delete(opened.keys().next().value);
    }
    return opened.get(h).catch(() => null);
  }

  // ---------------------------------------------------------------- the choice when publishing

  /** Shown only when there is something to choose: an approved member, and the community has a key. */
  function syncChoice() {
    const box = document.getElementById('composeAudience');
    if (!box) return;
    const state = App.composeState || {};
    box.hidden = !canWrite() || !!state.editingOriginalId;
    const on = state.membersOnly === true && canWrite();
    box.querySelectorAll('[data-audience]').forEach((b) => {
      const mineNow = (b.dataset.audience === 'members') === on;
      b.classList.toggle('is-active', mineNow);
      b.setAttribute('aria-checked', String(mineNow));
    });
  }
  document.addEventListener('click', (e) => {
    const b = e.target.closest?.('#composeAudience [data-audience]');
    if (!b || !App.composeState) return;
    App.composeState.membersOnly = b.dataset.audience === 'members';
    syncChoice();
  });

  // ---------------------------------------------------------------- running

  let sub = null;
  let subFilters = null;
  let subFor = '';
  function close() {
    try { sub?.close(); } catch (_e) {}
    sub = null;
    subFor = '';
  }

  /** One subscription for my keys and for the posts. */
  function listen() {
    if (sub && subFor === me() && App.relaysServe?.(subFilters, App.relayUrls) !== false) return;
    close();
    const newest = Math.max(0, ...Array.from(mine.posts.values(), (ev) => ev.created_at));
    const posts = { kinds: [1], '#t': [postTag()], limit: SAVED_POSTS };
    if (newest && mine.keys.size) posts.since = Math.min(newest, now()) - 2 * 86400;
    subFilters = [{ kinds: [KEY_KIND], '#p': [me()], '#t': [keyTag()], limit: 20 }, posts];
    subFor = me();
    sub = App.pool.subscribeMany(App.relayUrls, subFilters, { onevent: (ev) => { (ev.kind === KEY_KIND ? takeKey(ev) : take(ev)).catch(() => {}); } });
  }

  /** This account is not a member any more: nothing that was opened stays on the screen or on the device. */
  function forget() {
    close();
    const ids = Array.from(views.keys());
    if (mine.who) {
      try { window.localStorage.removeItem(storeKey(mine.who)); } catch (_e) {}
    }
    [mine.keys, mine.posts, files, views, waiting, fresh, opened].forEach((m) => m.clear());
    ids.forEach((id) => {
      App.dropFeedPost?.(id);
      App.postsById?.delete?.(id);
      App.commentsByParent?.delete?.(id);
    });
    syncChoice();
  }

  function check(ms) {
    if (!me() || !net() || !App.pool || !App.showGroupPosts || !App.relayUrls?.length) return;
    const known = !!MS()?.getVerifiedControlOrNull?.();
    if (!approved(me())) {
      // Not known yet, or still waiting for the approval: nothing is asked. Removed or blocked: everything goes.
      if (known && ['REMOVED', 'BLOCKED'].includes(MS().getMemberState?.(me()))) {
        load();
        passOn().catch(() => {}).then(forget);
      }
      return;
    }
    const first = mine.who !== me();
    load();
    if (first) {
      Array.from(mine.posts.values()).forEach((ev) => take(ev).catch(() => {}));
      setTimeout(showMissing, 9000); // the feed may have been read again from its own memory meanwhile
    }
    listen();
    takeLate();
    syncChoice();
    if (mayGiveKeys(me())) giveSoon(ms || (low(App.publicKey) === admin() ? 4000 : 12000 + Math.random() * 8000));
  }

  App.MembersPosts = Object.freeze({
    PREFIX, isSealed, open, openAll, take, seal, fits, canWrite, uploadFile, openFile, isFile, hashOf, syncChoice,
    has: (id) => views.get(low(id))?.membersOnly === true,
    raw: (id) => views.get(low(id))?.sealed || null,
  });

  let lastCheck = 0;
  window.addEventListener('sos-first-group-state-changed', () => check(2500));
  window.addEventListener('sos-identity-ready', () => check());
  document.addEventListener('visibilitychange', () => { if (!document.hidden && Date.now() - lastCheck > 60000) { lastCheck = Date.now(); check(); } });
  let n = 0;
  const boot = setInterval(() => {
    n += 1;
    if (sub || n > 60) clearInterval(boot);
    else check();
  }, 1000);
  setInterval(() => { if (!document.hidden && sub) listen(); }, 120000);
})(window);
