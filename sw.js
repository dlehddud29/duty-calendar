// 앱 파일을 기기에 저장해 두어 인터넷 없이도 열리게 한다. 새 버전은 다음에 열 때 반영된다.
const CACHE = 'duty-v6';
const SHELL = ['./', 'index.html', 'reader.js', 'manifest.webmanifest', 'icon-180.png', 'icon-192.png', 'icon-512.png'];
self.addEventListener('install', e => {
  e.waitUntil(caches.open(CACHE).then(c => c.addAll(SHELL)).then(() => self.skipWaiting()));
});
self.addEventListener('activate', e => {
  e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k !== CACHE && k !== 'duty-share').map(k => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener('fetch', e => {
  const req = e.request, url = new URL(req.url);
  // 안드로이드의 「공유」로 받은 사진: 기기에 잠깐 담아 두고 앱의 사진 화면을 연다
  if (req.method === 'POST' && url.origin === location.origin && url.pathname.endsWith('/share')) {
    e.respondWith((async () => {
      const f = (await req.formData()).get('photo');
      if (f && f.size) await (await caches.open('duty-share')).put('photo', new Response(f));
      return Response.redirect('./?shared=1#photo', 303);
    })().catch(() => Response.redirect('./#photo', 303)));
    return;
  }
  if (req.method !== 'GET') return;
  const own = url.origin === location.origin, font = /fonts\.(googleapis|gstatic)\.com$/.test(url.hostname);
  if (!own && !font) return;
  e.respondWith(caches.open(CACHE).then(async c => {
    const hit = await c.match(req, {ignoreSearch: own});
    const net = fetch(req).then(r => { if (r.ok || r.type === 'opaque') c.put(req, r.clone()); return r; }).catch(() => hit);
    return hit || net;
  }));
});
