/* 근무표 사진을 인터넷 없이 이 기기에서 읽는다.
   1) 사용자가 누른 네 귀퉁이 칸으로 날짜 칸 영역을 대강 잡고
   2) 표의 선을 찾아 칸 위치를 정확히 맞춘 뒤
   3) 칸을 하나씩 잘라 글자 모양을 견본과 비교한다. */
(function (root) {
  'use strict';
  var C = 48, M = 7, S = C - 2 * M, F = 14;

  function solve(A, b) {
    var n = b.length, i, j, k;
    for (i = 0; i < n; i++) {
      var p = i;
      for (j = i + 1; j < n; j++) if (Math.abs(A[j][i]) > Math.abs(A[p][i])) p = j;
      var t = A[i]; A[i] = A[p]; A[p] = t; var tb = b[i]; b[i] = b[p]; b[p] = tb;
      for (j = i + 1; j < n; j++) {
        var f = A[j][i] / A[i][i];
        for (k = i; k < n; k++) A[j][k] -= f * A[i][k];
        b[j] -= f * b[i];
      }
    }
    var x = new Array(n);
    for (i = n - 1; i >= 0; i--) { var s = b[i]; for (j = i + 1; j < n; j++) s -= A[i][j] * x[j]; x[i] = s / A[i][i]; }
    return x;
  }
  /* 네 쌍의 (u,v) → (x,y) 대응으로 원근 변환을 구한다 */
  function fitH(uv, xy) {
    var A = [], b = [];
    for (var i = 0; i < 4; i++) {
      var u = uv[i][0], v = uv[i][1], x = xy[i].x, y = xy[i].y;
      A.push([u, v, 1, 0, 0, 0, -x * u, -x * v]); b.push(x);
      A.push([0, 0, 0, u, v, 1, -y * u, -y * v]); b.push(y);
    }
    return solve(A, b);
  }
  var UNIT = [[0, 0], [1, 0], [1, 1], [0, 1]];
  /* 펴진 좌표 (u,v: 0..1) → 사진 좌표. corners = [좌상, 우상, 우하, 좌하] */
  function homography(c) { return fitH(UNIT, c); }
  function map(h, u, v) { var w = h[6] * u + h[7] * v + 1; return [(h[0] * u + h[1] * v + h[2]) / w, (h[3] * u + h[4] * v + h[5]) / w]; }
  function px(img, x, y) {
    var W = img.w, H = img.h;
    if (x < 0) x = 0; if (y < 0) y = 0; if (x > W - 1.001) x = W - 1.001; if (y > H - 1.001) y = H - 1.001;
    var x0 = x | 0, y0 = y | 0, fx = x - x0, fy = y - y0, i = y0 * W + x0, g = img.g;
    return (g[i] * (1 - fx) + g[i + 1] * fx) * (1 - fy) + (g[i + W] * (1 - fx) + g[i + W + 1] * fx) * fy;
  }
  /* 네 귀퉁이 칸의 가운데를 누른 점 → 날짜 칸 영역의 네 모서리 */
  function cornersFromCenters(t, cols, rows) {
    var a = 0.5 / cols, b = 0.5 / rows, h = fitH([[a, b], [1 - a, b], [1 - a, 1 - b], [a, 1 - b]], t);
    return UNIT.map(function (d) { var p = map(h, d[0], d[1]); return { x: p[0], y: p[1] }; });
  }

  /* ---- 표의 선 찾기 ---- */
  function highpass(prof, P) {
    var L = prof.length, out = new Float32Array(L), acc = new Float64Array(L + 1), i;
    for (i = 0; i < L; i++) acc[i + 1] = acc[i] + prof[i];
    for (i = 0; i < L; i++) { var a = Math.max(0, i - P), b = Math.min(L, i + P + 1); out[i] = prof[i] - (acc[b] - acc[a]) / (b - a); }
    return out;
  }
  function at(a, x) { var x0 = Math.floor(x); if (x0 < 0 || x0 + 1 >= a.length) return -1e4; var f = x - x0; return a[x0] * (1 - f) + a[x0 + 1] * f; }
  /* 같은 간격으로 n+1개 늘어선 선이 프로필의 어디에 놓이는지: 가운데 위치 c 근처에서 밀림 d 와 간격 비율 s 를 찾는다 */
  function comb(hp, n, c, pitch, dMax, s0, sRange) {
    var best = -1e18, bd = 0, bs = s0, step = Math.max(0.0015, sRange / 6);
    for (var s = s0 - sRange; s <= s0 + sRange + 1e-9; s += step) for (var d = -dMax; d <= dMax + 1e-9; d += 0.5) {
      var sum = 0; for (var i = 0; i <= n; i++) sum += at(hp, c + d + (i - n / 2) * pitch * s);
      if (sum > best) { best = sum; bd = d; bs = s; }
    }
    return { d: bd, s: bs, score: best / (n + 1) };
  }
  function linfit(xs, ys) {
    var n = xs.length, sx = 0, sy = 0, sxx = 0, sxy = 0;
    for (var i = 0; i < n; i++) { sx += xs[i]; sy += ys[i]; sxx += xs[i] * xs[i]; sxy += xs[i] * ys[i]; }
    var den = n * sxx - sx * sx, b = den ? (n * sxy - sx * sy) / den : 0;
    return { a: (sy - b * sx) / n, b: b };
  }
  /* 대강 잡은 모서리(오차 반 칸 이내)를 표의 선에 맞춘다 */
  function refine(img, corners, cols, rows) {
    var P = 20, c = corners.map(function (p) { return { x: p.x, y: p.y }; });
    for (var it = 0; it < 3; it++) {
      var h = homography(c), Wd = (cols + 2) * P, Hd = (rows + 2) * P, D = new Float32Array(Wd * Hd), X, Y;
      for (Y = 0; Y < Hd; Y++) for (X = 0; X < Wd; X++) { var p = map(h, ((X + 0.5) / P - 1) / cols, ((Y + 0.5) / P - 1) / rows); D[Y * Wd + X] = 255 - px(img, p[0], p[1]); }
      var dMax = (it === 0 ? 0.5 : it === 1 ? 0.25 : 0.12) * P, first = it === 0;
      /* vertical=true: 세로선의 x 위치를, y 범위 [from,to) 를 더한 프로필에서 찾는다 */
      var profile = function (vertical, from, to) {
        var L = vertical ? Wd : Hd, pr = new Float32Array(L);
        for (var a = 0; a < L; a++) { var s2 = 0; for (var q = from; q < to; q++) s2 += vertical ? D[q * Wd + a] : D[a * Wd + q]; pr[a] = s2; }
        return highpass(pr, P);
      };
      var edges = function (vertical) {
        var n = vertical ? cols : rows, other = vertical ? rows : cols, L = vertical ? Wd : Hd, len = other * P;
        /* 누른 점이 칸 가운데에서 벗어난 만큼 간격이 달라 보인다. 칸 수가 적을수록 그 비율이 크다 */
        var g = comb(profile(vertical, P, P + len), n, L / 2, P, dMax, 1, first ? Math.max(0.03, 0.7 / n) : 0.012);
        var nb = Math.max(2, Math.min(4, Math.floor(other / 3))), pos = [], lo = [], hi = [];
        for (var k = 0; k < nb; k++) {
          var f0 = Math.round(P + len * k / nb), f1 = Math.round(P + len * (k + 1) / nb);
          var hp = profile(vertical, f0, f1), base = L / 2 + g.d, r = comb(hp, n, base, P * g.s, 0.2 * P, 1, 0.006);
          pos.push((f0 + f1) / 2); lo.push(base + r.d - n / 2 * P * g.s * r.s); hi.push(base + r.d + n / 2 * P * g.s * r.s);
        }
        return [linfit(pos, lo), linfit(pos, hi)];
      };
      var ve = edges(true), he = edges(false);
      var meet = function (v, hl) { var x = v.a, y = 0; for (var k = 0; k < 8; k++) { y = hl.a + hl.b * x; x = v.a + v.b * y; } return [x, y]; };
      var pts = [meet(ve[0], he[0]), meet(ve[1], he[0]), meet(ve[1], he[1]), meet(ve[0], he[1])];
      c = pts.map(function (q) { var m = map(h, (q[0] / P - 1) / cols, (q[1] / P - 1) / rows); return { x: m[0], y: m[1] }; });
    }
    return { corners: c };
  }
  /* 긴 방향(a)으로 3차, 짧은 방향(b)으로 2차인 매끈한 곡면. a, b 는 -1..1 */
  function basis(a, b) { return [1, a, b, a * b, a * a, b * b, a * a * b, a * b * b, a * a * a]; }
  function polyfit(ms) { // ms: [{a,b,v,w}] → 계수. 튀는 값은 버려 가며 몇 번 다시 맞춘다
    var K = 9, co = new Array(K).fill(0), it, i, j, k;
    for (it = 0; it < 5; it++) {
      var res = ms.map(function (m) { var B = basis(m.a, m.b), p = 0; for (k = 0; k < K; k++) p += co[k] * B[k]; return Math.abs(m.v - p); });
      var sorted = res.slice().sort(function (x, y) { return x - y; }), cut = it === 0 ? 1e9 : Math.max(1.2, 3 * sorted[(sorted.length * 0.5) | 0]);
      var A = [], bb = new Array(K).fill(0);
      for (i = 0; i < K; i++) { A.push(new Array(K).fill(0)); A[i][i] = i === 0 ? 1e-9 : 0.02; }
      ms.forEach(function (m, q) { if (res[q] > cut) return; var B = basis(m.a, m.b); for (i = 0; i < K; i++) { bb[i] += m.w * B[i] * m.v; for (j = 0; j < K; j++) A[i][j] += m.w * B[i] * B[j]; } });
      co = solve(A, bb);
    }
    return co;
  }
  function polyval(co, a, b) { var B = basis(a, b), p = 0; for (var k = 0; k < B.length; k++) p += co[k] * B[k]; return p; }
  /* 대강 맞춘 뒤, 선을 하나하나 찾아 종이가 휘거나 비스듬해 생기는 어긋남까지 따라간다 */
  function fitGrid(img, corners, cols, rows, skipRough) {
    var c = skipRough ? corners : refine(img, corners, cols, rows).corners, P = 24, h = homography(c), Wd = (cols + 2) * P, Hd = (rows + 2) * P, D = new Float32Array(Wd * Hd), X, Y;
    for (Y = 0; Y < Hd; Y++) for (X = 0; X < Wd; X++) { var p = map(h, ((X + 0.5) / P - 1) / cols, ((Y + 0.5) / P - 1) / rows); D[Y * Wd + X] = 255 - px(img, p[0], p[1]); }
    /* prev: 앞서 맞춘 곡면이 있으면 그 자리 근처만 좁게 다시 찾는다 */
    var lines = function (vertical, prev) {
      var n = vertical ? cols : rows, other = vertical ? rows : cols, L = vertical ? Wd : Hd, len = other * P;
      var nb = Math.max(2, Math.min(12, Math.round(other / (vertical ? 2 : 3)))), ms = [], k, i;
      for (k = 0; k < nb; k++) {
        var f0 = Math.round(P + len * k / nb), f1 = Math.round(P + len * (k + 1) / nb), pr = new Float32Array(L);
        for (var a = 0; a < L; a++) { var s2 = 0; for (var q = f0; q < f1; q++) s2 += vertical ? D[q * Wd + a] : D[a * Wd + q]; pr[a] = s2 / (f1 - f0); }
        var hp = highpass(pr, Math.round(P / 2)), sm = new Float32Array(L);
        for (i = 1; i < L - 1; i++) sm[i] = (hp[i - 1] + 2 * hp[i] + hp[i + 1]) / 4;
        for (i = 0; i <= n; i++) {
          var ca = 2 * i / n - 1, cb = 2 * ((f0 + f1) / 2 - P) / len - 1, base = P * (1 + i), pred = base + (prev ? polyval(prev, ca, cb) : 0), win = (prev ? 0.14 : 0.3) * P;
          var lo = Math.max(1, Math.round(pred - win)), hi = Math.min(L - 2, Math.round(pred + win)), bx = lo, x;
          for (x = lo; x <= hi; x++) if (sm[x] > sm[bx]) bx = x;
          if (sm[bx] < 4 || bx === lo || bx === hi) continue;
          var den = sm[bx - 1] - 2 * sm[bx] + sm[bx + 1], sub = den < 0 ? 0.5 * (sm[bx - 1] - sm[bx + 1]) / den : 0;
          ms.push({ a: ca, b: cb, v: bx + 0.5 + sub - base, w: Math.min(40, sm[bx]) });
        }
      }
      if (prev) { found += ms.length; want += nb * (n + 1); }
      return ms.length >= 12 ? polyfit(ms) : (prev || new Array(9).fill(0));
    };
    var found = 0, want = 0;
    var g = { h: h, P: P, cols: cols, rows: rows, cv: lines(true, lines(true)), ch: lines(false, lines(false)), corners: c };
    g.quality = want ? found / want : 0; // 있어야 할 자리에서 실제로 찾은 선의 비율
    return g;
  }
  function vx(g, i, Y) { return g.P * (1 + i) + polyval(g.cv, 2 * i / g.cols - 1, 2 * (Y / g.P - 1) / g.rows - 1); }
  function hy(g, j, X) { return g.P * (1 + j) + polyval(g.ch, 2 * j / g.rows - 1, 2 * (X / g.P - 1) / g.cols - 1); }
  /* 세로선 i 와 가로선 j 가 만나는 점의 사진 좌표 (i, j 는 소수여도 된다) */
  function point(g, i, j) {
    var X = g.P * (1 + i), Y = g.P * (1 + j); for (var k = 0; k < 3; k++) { Y = hy(g, j, X); X = vx(g, i, Y); }
    var m = map(g.h, (X / g.P - 1) / g.cols, (Y / g.P - 1) / g.rows); return { x: m[0], y: m[1] };
  }
  /* 첫 사람과 마지막 사람 칸을 누른 점 사이의 거리를 줄 간격으로 나눠 사람 수를 구한다.
     줄 간격은 가로선이 되풀이되는 주기에서 찾는다 */
  function countRows(img, taps) {
    var h = fitH(UNIT, taps), N = 1200, pad = 0.06, pr = new Float32Array(N), i, L;
    for (i = 0; i < N; i++) {
      var v = -pad + (1 + 2 * pad) * (i + 0.5) / N, s = 0;
      for (var u = 0; u <= 1.0001; u += 0.004) { var p = map(h, u, v); s += 255 - px(img, p[0], p[1]); }
      pr[i] = s;
    }
    var hp = highpass(pr, 12), span = N / (1 + 2 * pad), lo = Math.floor(span / 60), hi = Math.floor(span * 0.55), ac = new Float32Array(hi + 3), m = 0;
    for (i = 0; i < N; i++) if (hp[i] < 0) hp[i] = 0;
    for (L = lo - 2; L <= hi + 2; L++) { var a = 0; for (i = 0; i + L < N; i++) a += hp[i] * hp[i + L]; ac[L] = a / (N - L); }
    for (L = lo; L <= hi; L++) if (ac[L] > m) m = ac[L];
    var peak = function (c, w) { var b = Math.max(lo, Math.round(c - w)), e = Math.min(hi, Math.round(c + w)), bx = b; for (var q = b; q <= e; q++) if (ac[q] > ac[bx]) bx = q;
      var den = ac[bx - 1] - 2 * ac[bx] + ac[bx + 1]; return bx + (den < 0 ? 0.5 * (ac[bx - 1] - ac[bx + 1]) / den : 0); };
    var pitch = 0;
    for (L = lo; L <= hi; L++) if (ac[L] >= 0.55 * m && ac[L] >= ac[L - 1] && ac[L] >= ac[L + 1] && ac[L] >= ac[L - 2] && ac[L] >= ac[L + 2]) { pitch = peak(L, 1); break; }
    if (!pitch) return 0;
    for (var k = 2; k * pitch <= hi; k++) pitch = peak(k * pitch, Math.max(2, pitch * 0.15)) / k; // 여러 줄에 걸쳐 재서 더 정확하게
    return Math.max(1, Math.round(span / pitch)) + 1;
  }

  /* ---- 칸 읽기 ---- */
  /* 칸 (r,c) 의 네 변 위치(펴진 좌표) */
  function rect(g, r, c) {
    var Xc = g.P * (1.5 + c), Yc = g.P * (1.5 + r);
    return [vx(g, c, Yc), vx(g, c + 1, Yc), hy(g, r, Xc), hy(g, r + 1, Xc)];
  }
  /* 칸을 n×n 으로 잘라 온다. from..to 는 칸 안에서 쓸 범위(0..1) */
  function sample(img, g, r, c, n, from, to, out, off, stride) {
    var q = rect(g, r, c), P = g.P;
    for (var y = 0; y < n; y++) for (var x = 0; x < n; x++) {
      var X = q[0] + (q[1] - q[0]) * (from + (to - from) * (x + 0.5) / n), Y = q[2] + (q[3] - q[2]) * (from + (to - from) * (y + 0.5) / n);
      var p = map(g.h, (X / P - 1) / g.cols, (Y / P - 1) / g.rows);
      out[off + y * stride + x] = px(img, p[0], p[1]);
    }
  }
  function cell(img, g, r, c) { var out = new Float32Array(S * S); sample(img, g, r, c, S, M / C, 1 - M / C, out, 0, S); return out; }
  function blur(a) { // 3x3 평균 두 번: 주말 칸의 점무늬를 뭉갠다
    var b = new Float32Array(a.length);
    for (var pass = 0; pass < 2; pass++) {
      for (var y = 0; y < S; y++) for (var x = 0; x < S; x++) {
        var s = 0, n = 0;
        for (var dy = -1; dy <= 1; dy++) for (var dx = -1; dx <= 1; dx++) {
          var yy = y + dy, xx = x + dx; if (yy < 0 || yy >= S || xx < 0 || xx >= S) continue; s += a[yy * S + xx]; n++;
        }
        b[y * S + x] = s / n;
      }
      var t = a; a = b; b = t;
    }
    return a;
  }
  /* 칸 → 글자 모양 특징. minInk 보다 흐리면 빈칸(null). info.max 에 글자의 진하기를 남긴다 */
  function feature(cellPx, minInk, info) {
    var n = cellPx.length, sorted = Array.prototype.slice.call(cellPx).sort(function (a, b) { return a - b; });
    var bg = sorted[(n * 0.75) | 0], ink = new Float32Array(n), i, x, y;
    for (i = 0; i < n; i++) ink[i] = Math.max(0, bg - cellPx[i]);
    ink = blur(ink);
    var mx = 0, e0 = 4;
    for (i = 0; i < n; i++) { x = i % S; y = (i / S) | 0; if (x >= e0 && x < S - e0 && y >= e0 && y < S - e0 && ink[i] > mx) mx = ink[i]; }
    if (info) info.max = mx;
    var th = Math.max(minInk || 22, mx * 0.45), mask = new Uint8Array(n), cnt = 0, sx = 0, sy = 0, k;
    for (i = 0; i < n; i++) if (ink[i] > th) mask[i] = 1;
    /* 칸이 조금 어긋나게 잘려 가장자리에 표의 선이 걸렸으면(가장자리 줄의 대부분이 잉크) 그 줄을 지운다 */
    for (k = 0; k < 5; k++) [k, S - 1 - k].forEach(function (q) {
      var a = 0, b2 = 0, j; for (j = 0; j < S; j++) { a += mask[j * S + q]; b2 += mask[q * S + j]; }
      if (a >= S * 0.62) for (j = 0; j < S; j++) mask[j * S + q] = 0;
      if (b2 >= S * 0.62) for (j = 0; j < S; j++) mask[q * S + j] = 0;
    });
    for (i = 0; i < n; i++) if (mask[i]) { cnt++; sx += i % S; sy += (i / S) | 0; }
    if (info) info.count = cnt;
    if (cnt < 12) return null;
    var dx = Math.round(S / 2 - sx / cnt), dy = Math.round(S / 2 - sy / cnt), cen = new Float32Array(n);
    for (i = 0; i < n; i++) if (mask[i]) { x = (i % S) + dx; y = ((i / S) | 0) + dy; if (x >= 0 && x < S && y >= 0 && y < S) cen[y * S + x] = 1; }
    var f = new Float32Array(F * F), q = S / F, norm = 0;
    for (var fy = 0; fy < F; fy++) for (var fx = 0; fx < F; fx++) {
      var s = 0, m = 0;
      for (var y2 = Math.floor(fy * q); y2 < Math.ceil((fy + 1) * q); y2++) for (var x2 = Math.floor(fx * q); x2 < Math.ceil((fx + 1) * q); x2++) { s += cen[y2 * S + x2]; m++; }
      f[fy * F + fx] = s / m; norm += (s / m) * (s / m);
    }
    norm = Math.sqrt(norm) || 1; for (i = 0; i < f.length; i++) f[i] /= norm;
    return f;
  }
  function dot(a, b) { var s = 0; for (var i = 0; i < a.length; i++) s += a[i] * b[i]; return s; }
  /* 견본 중 가장 닮은 것. 닮은 정도가 낮거나 다른 글자와 비슷비슷하면 sure=false */
  function classify(f, protos) {
    var best = -1, code = '?', second = -1, i, s;
    for (i = 0; i < protos.length; i++) { s = dot(f, protos[i].f); if (s > best) { best = s; code = protos[i].code; } }
    for (i = 0; i < protos.length; i++) if (protos[i].code !== code) { s = dot(f, protos[i].f); if (s > second) second = s; }
    return { code: best < 0.6 ? '?' : code, sim: best, sure: best >= 0.8 && best - second >= 0.05 };
  }
  /* 표 전체를 읽는다. 결과 [행][열] = {code, sure, f}. f 는 글자 모양(빈칸은 null)으로, 사용자가 고친 값을 배우는 데 쓴다.
     한 사진 안에서 닮은 칸끼리 먼저 묶어 묶음의 평균 모양으로도 판정한다. 한 칸씩 볼 때보다 덜 틀리고, 둘이 어긋나면 표시한다 */
  function read(img, g, protos) {
    var cols = g.cols, rows = g.rows, cells = [], maxes = [], r, c, i, j, k;
    for (r = 0; r < rows; r++) for (c = 0; c < cols; c++) { var p = cell(img, g, r, c), inf = {}; feature(p, 1e9, inf); cells.push(p); maxes.push(inf.max); }
    /* 글자 진하기는 사진 밝기마다 다르므로, 이 사진의 보통 글자 진하기에 견주어 빈칸 문턱을 정한다 */
    var sorted = maxes.slice().sort(function (a, b) { return a - b; }), typical = sorted[(sorted.length * 0.6) | 0], minInk = Math.max(10, typical * 0.42);
    var feats = cells.map(function (p2) { return feature(p2, minInk); }), groups = [], member = [];
    for (i = 0; i < feats.length; i++) {
      var f = feats[i]; if (!f) continue;
      var best = -1, bi = -1;
      for (j = 0; j < groups.length; j++) { var s = dot(f, groups[j].f); if (s > best) { best = s; bi = j; } }
      if (best >= 0.86) {
        var g = groups[bi], nn = 0; g.n++;
        for (k = 0; k < f.length; k++) g.sum[k] += f[k];
        for (k = 0; k < f.length; k++) { g.f[k] = g.sum[k] / g.n; nn += g.f[k] * g.f[k]; }
        nn = Math.sqrt(nn); for (k = 0; k < f.length; k++) g.f[k] /= nn; member[i] = bi;
      } else { groups.push({ n: 1, sum: Float32Array.from(f), f: Float32Array.from(f) }); member[i] = groups.length - 1; }
    }
    groups.forEach(function (g2) { g2.res = classify(g2.f, protos); });
    var out = [];
    for (r = 0; r < rows; r++) {
      var row = [];
      for (c = 0; c < cols; c++) {
        i = r * cols + c;
        if (!feats[i]) { row.push({ code: '', sure: maxes[i] < minInk * 0.75, f: null }); continue; }
        var own = classify(feats[i], protos), grp = groups[member[i]], res;
        if (grp.n >= 3 && grp.res.code !== '?') res = { code: grp.res.code, sure: grp.res.sure && (own.code === grp.res.code || !own.sure) && own.sim >= 0.7 };
        else res = { code: own.code, sure: own.sure };
        if (own.code !== res.code && own.sure) res.sure = false;
        res.f = feats[i]; row.push(res);
      }
      out.push(row);
    }
    return out;
  }
  /* 표의 한 부분을 반듯하게 펴서 잘라 온다(칸 단위 좌표, 칸당 n픽셀). 날짜 칸 밖(이름 열, 날짜 머리글)도 된다.
     확인 화면에서 사진의 해당 줄을 그대로 보여 주는 데 쓴다 */
  function ext(co, a, b, da, db, e) {
    var v = polyval(co, a, b);
    if (da) v += da * (polyval(co, a, b) - polyval(co, a - (da > 0 ? e : -e), b)) / (da > 0 ? e : -e);
    if (db) v += db * (polyval(co, a, b) - polyval(co, a, b - (db > 0 ? e : -e))) / (db > 0 ? e : -e);
    return v;
  }
  function patch(img, g, r0, r1, i0, i1, n) {
    var W = Math.round((i1 - i0) * n), H = Math.round((r1 - r0) * n), out = new Uint8ClampedArray(W * H), P = g.P;
    for (var y = 0; y < H; y++) for (var x = 0; x < W; x++) {
      var i = i0 + (x + 0.5) / n, j = r0 + (y + 0.5) / n, ic = Math.min(g.cols, Math.max(0, i)), jc = Math.min(g.rows, Math.max(0, j));
      /* 날짜 칸 밖에서는 가장자리에서의 기울기를 그대로 이어 간다 */
      var a = 2 * ic / g.cols - 1, b = 2 * jc / g.rows - 1, da = 2 * (i - ic) / g.cols, db = 2 * (j - jc) / g.rows, e = 0.02;
      var X = P * (1 + i) + ext(g.cv, a, b, da, db, e), Y = P * (1 + j) + ext(g.ch, b, a, db, da, e);
      var p = map(g.h, (X / P - 1) / g.cols, (Y / P - 1) / g.rows);
      out[y * W + x] = px(img, p[0], p[1]);
    }
    return { g: out, w: W, h: H };
  }
  /* 주말 칸이 회색으로 칠해진 근무표라면, 칠해진 열이 달력의 주말과 맞는지 보고 격자가 옆으로 몇 칸 밀렸는지 알아낸다.
     weekend[c] = c번째 날이 토·일이면 true. 반환: 격자를 옮겨야 할 칸 수(0 이면 그대로). 칠이 없는 표면 0 */
  function columnShift(img, g, weekend) {
    var E = 3, n = 6, pt = patch(img, g, 0, g.rows, -E, g.cols + E, n), dark = [], c, k;
    for (c = 0; c < g.cols + 2 * E; c++) {
      var v = []; for (var y = 0; y < pt.h; y++) for (var x = 1; x < n - 1; x++) v.push(pt.g[y * pt.w + c * n + x]);
      v.sort(function (p, q) { return p - q; }); dark.push(255 - v[(v.length * 0.7) | 0]); // 글자가 아닌 바탕의 어둡기
    }
    var corr = function (sh) {
      var sx = 0, sy = 0, sxx = 0, syy = 0, sxy = 0, m = g.cols;
      for (c = 0; c < m; c++) { var a = dark[c + sh + E], b = weekend[c] ? 1 : 0; sx += a; sy += b; sxx += a * a; syy += b * b; sxy += a * b; }
      var den = Math.sqrt((m * sxx - sx * sx) * (m * syy - sy * sy)); return den > 1e-6 ? (m * sxy - sx * sy) / den : 0;
    };
    var c0 = corr(0), best = 0, bv = c0;
    for (k = -E; k <= E; k++) { var q2 = corr(k); if (q2 > bv) { bv = q2; best = k; } }
    return (best !== 0 && bv > 0.6 && bv - c0 > 0.25) ? best : 0;
  }
  function pack(f) { var a = new Array(f.length); for (var i = 0; i < f.length; i++) a[i] = Math.round(f[i] * 255); return a; }
  function unpack(a) { var f = new Float32Array(a.length), n = 0, i; for (i = 0; i < a.length; i++) { f[i] = a[i]; n += a[i] * a[i]; } n = Math.sqrt(n) || 1; for (i = 0; i < f.length; i++) f[i] /= n; return f; }

  /* 근무표 글자의 견본(14×14 모양). 글자 모양일 뿐 근무표 내용은 들어 있지 않다 */
  var BUILTIN = [
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQCAAAAAAAAAAAAAAANNRMAAAAAAAAAAAAAACZOEwAAAAAAAAAAAAAAPT4GAAAAAAAAAAAAAAJQKAAAAAAAAAAAAAAAEE8YAAAAAAAAAAAAAAAqOQQAAAAAAAAAAAAABTwoAAAAAAAAAAAAAAAZTxMAAAAAAAAAAAAAAC9OAgAAAAAAAAAAAAABMjQAAAAAAAAAAAAAAAAOCgAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["연*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAg8VEwkAAAYCAAAAAAAVKiUpJxESIQ0AAAAABSMaBxEnKyspEwAAAAAIJA4ABiMrKycQAAABAAYkGAIMJysrJw4AAhIAAhUqKSslFx4mCwAEHgAABhwfGgoACCIKAAAUAAANGQQAAAACDgUAAAUAABUnDwcFAAAAAAAAAAAACiMlJSQhIBYDAAAAAAAABQwOEBAQCwEAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADBwcBAAAAAAAAAAAABiMuLSMWBAAAAAAAAAATMyggLDQeAwAAAAAAABcxDQEFIjERAAAAAAAAFy4GAAALKxkBAAAAAAAXLAQAAAEfGwIAAAAAABYrBAAAAiAbAgAAAAAAFysEAAENKxgBAAAAAAAWMRUFFCosDQAAAAAAAAwtMywvKhMBAAAAAAAAAA8dHhYKAQAAAAAAAAAAAAEBAQEAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAKGBoYEQQAAAAAAAAAASI1MTI0IAMAAAAAAAADKSILDRsvGQEAAAAAAAQqGAAAASIsBgAAAAAABCoXAAAAGTELAAAAAAAFKhcAAAAXMgsAAAAAAAUrFwAAABwuCAAAAAAABSsbAQIOLCACAAAAAAADKS8gIzAqCQAAAAAAAAATJiglHQsAAAAAAAAAAAABAQAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQAAAAAAAAAAAAAABCE9FwAAAAAAAAABAQAfXGdLCwAAAAAAAAQAABZVZ0sHAAAAAAAABgAABTBKLAEAAAAAAAICAAAAAgQCAAAAAAAAAwAAAAAAAAAAAAAAAAABAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["E", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAChodHRsJAAAAAAAAAAMpOy4rKRAAAAAAAAAACTQqBQQDAQAAAAAAAAALNigBAAAAAAAAAAAAAAw3OCMgFgIAAAAAAAAACzc3IR8WAgAAAAAAAAAKNiUAAAAAAAAAAAAAAAo1JAAAAAAAAAAAAAAABzA2IB4bDAAAAAAAAAABFCYpKSgSAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["N", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJBwAAAAEAAAAAAAAAASgpBwAAFAkAAAAAAAACLTofAAAkEgAAAAAAAAEsOzUDACYSAAAAAAAAACouNBQBKBMAAAAAAAAAJxAMNB0wEwAAAAAAAAAmDgAvODkTAAAAAAAAACYOABU2OhQAAAAAAAAAIQsAAiI5EwAAAAAAAAAJAgAABxgGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHDwAAAAAAAAAAAAAAABMYAAAAAAAAAAAAAAAAFwsAAAYIAAAAAAAAAAMYAgAONDkPAAAAAAAAESAAAC5TUzgGAAAAAAEoGwAAIlFULwEAAAAABjMSAAAROD8dAAAAAAARMAYAAAEEBwMAAAAAAB4kAQAAAAAAAAAAAAAADQoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAChQAAAUiHwQAAAAAAAAXHQADLFpZJgAAAAAAABgHAAQ1X18xAAAAAAAADQEAABtWVyMAAAAAAAAEAAAAAhITCAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMCAAAAAAAAAAAAAAAACQQAAAAAAAAAAAAAAAUgAAAAAAAAAAAAAAAANz4AAAAAAAAAAAAAAABmKQAAAAAAAAAAAAAAAmwLAAAAAAAAAAAAAAA1QQAAAAAAAAAAAAAAAWAXAAAAAAAAAAAAAAAccwEAAAAAAAAAAAAAABUrAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["연*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACCxQTBwEDCwQAAAAAAAojJCUiFBknEQAAAAAAERgGCiQqKysSAAAAAAARDwAAHCsrKxIAAAgTABIWAgckKysrEAAGHikACiQoKiMWHCoQAAckKwABFiAYCQEJIw4ABB0qAAYbCQAAAAIJBAABBwwACiYXAwEBAAAAAAAAAAAEGCMhICAgGwYAAAAAAAABBg0PDw8JAQAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACGQYAAAAAAAAAAAAAABhDAwAAAAAAAAAAAAAASEQAAAAAAAAAAAAAAABcHQAAAAAAAAAAAAAABlECAAAAAAAAAAAAAAAuLgAAAAAAAAAAAAAAAlMRAAAAAAAAAAAAAAAcZwAAAAAAAAAAAAAAADtPAAAAAAAAAAAAAAAAGhQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHhAAAAAAAAAAAAAAAAZBDwAAAAAAAAAAAAAALEkBAAAAAAAAAAAAAABSMAAAAAAAAAAAAAAAAV8VAAAAAAAAAAAAAAAdRwAAAAAAAAAAAAAAADwoAAAAAAAAAAAAAAAMXwcAAAAAAAAAAAAAAC1jAAAAAAAAAAAAAAAAFh8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEBAAAAAAAAAAAAAAADIxMAAAAAAAAAAAAAABVSGwAAAAAAAAAAAAAAL00KAAAAAAAAAAAAAABMNgAAAAAAAAAAAAAAA1kfAAAAAAAAAAAAAAAbQwUAAAAAAAAAAAAAADEtAAAAAAAAAAAAAAANSRQAAAAAAAAAAAAAACZYAgAAAAAAAAAAAAAAKTcAAAAAAAAAAAAAAAAHBwAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMCAAAAAAAAAAAAAAABNA8AAAAAAAAAAAAAABRRBAAAAAAAAAAAAAAANzoAAAAAAAAAAAAAAAAoBwAAAAAAAAAAAAAAASgAAAAAAAAAAAAAAAA8JQAAAAAAAAAAAAAABHEEAAAAAAAAAAAAAAAmbAAAAAAAAAAAAAAAAFhNAAAAAAAAAAAAAAAAGgwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABDxQVDAEAAAAAAAAAABIwGiQxJwEAAAAAAAAACQsAAAkvDAAAAAAAAAACAgAAABQiAg4qIAIAAAICAAAABSwEKkpDGQEAAgIAAAAFHgEjSkYWAAACAgAAABIUABAxLw8AARgOAAAHIgYAAAAAAAADLTsoLiEQAAAAAAAAAAAHGCAXBQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABxIUDQMAAg0VEQUAAAUeIh8lFQEQIh4lGgQADyIJBBkiAxYRAxQmDgAPJA4JHiIBAwEBFSYOAAwnJSMoHQAAARAkIggADyYcGCUgAAABDiElCwAUHgQBFScDAQAADCUUABQaAQAQJw4aCAAGIhYADSMTECEfBR0dDhglDgACEx4fGAkACBkeHA8CAAAAAgMAAAAAAAIBAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AQEBAQEBAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQMEAwAAAAAAAAAAAAQYJSckEwIAAAAAAAAAETMoHCQtGgIAAAAAAAAZNBMBBCIxCwAAAAAAABoxDwAAEzQPAAAAAAAAGjANAAANNBEAAAAAAAAbLQsAAA40DgAAAAAAABsvDQABGywIAAAAAAAAGzQdDxkuGgEAAAAAAAATMC8sLRwFAAAAAAAAAAMOEQ4MAwAAAAAAAAAAAAABAQAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAIAAAAAAAAAAAAAAAATAAAAAAAAAAAAAAAAH1EAAAAAAAAAAAAAAABmTQAAAAAAAAAAAAAAAGQeAAAAAAAAAAAAAAAaXgAAAAAAAAAAAAAAAE02AAAAAAAAAAAAAAAAZQcAAAAAAAAAAAAAAAAnAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFFgEAAAAAAAAAAAAAACRSAQAAAAAAAAAAAAAAUz8AAAAAAAAAAAAAAABnFAAAAAAAAAAAAAAADFQAAAAAAAAAAAAAAAA6IwAAAAAAAAAAAAAAAEcGAAAAAAAAAAAAAAAWOQAAAAAAAAAAAAAAAE89AAAAAAAAAAAAAAAAORkAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAUBAAAAAAAAAAAAAAAUOg0AAAAAAAAAAAAAADJGCgAAAAAAAAAAAAAASDAAAAAAAAAAAAAAAApSGwAAAAAAAAAAAAAAHEMKAAAAAAAAAAAAAAE1KwAAAAAAAAAAAAAAD0gbAAAAAAAAAAAAAAAmUwcAAAAAAAAAAAAAAjpFAAAAAAAAAAAAAAAHPSkAAAAAAAAAAAAAAAEPBgAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["E", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAg0TEhAHAAAAAAAAAAAZOT08OhsAAAAAAAAAAyozEQ4NBAAAAAAAAAAELSoAAAAAAAAAAAAAAAYxOBcTCwAAAAAAAAAABjI/MS0hAwAAAAAAAAAFMC8IAwEAAAAAAAAAAAUwIgAAAAAAAAAAAAAABS80DwwJAgAAAAAAAAABGC0rKCUOAAAAAAAAAAAAAQEBAQAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADAAAAAAAAAAAAAAAAAQUAAAAAAAAAAAAAAAAFBQAAAwgBAAAAAAAAARcMAAIwRyQCAAAAAAAFHQcADFdcTBAAAAAAABAgAAAIUFxDBQAAAAAAGRgAAAIyQywBAAAAAAIeCQAAAAEFAwAAAAAABxgAAAAAAAAAAAAAAAABBAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJRsAAAAAAAAAAAAAAABZIQAAAAAAAAAAAAAAAy0EAAAAAAAAAAAAAAAEAAAAAAAAAAAAAAAAAEcAAAAAAAAAAAAAAAA1awAAAAAAAAAAAAAAAGlCAAAAAAAAAAAAAAAGcBAAAAAAAAAAAAAAABQ9AAAAAAAAAAAAAAAAAwMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOAAAAAAAAAAAAAAAAEzoAAAAAAAAAAAAAAAAyKwAAAAAAAAAAAAAACkMdAAAAAAAAAAAAAAAdVgoAAAAAAAAAAAAAADpNAAAAAAAAAAAAAAAOTToAAAAAAAAAAAAAABZWJAAAAAAAAAAAAAAAJEMKAAAAAAAAAAAAAAA2MgAAAAAAAAAAAAAAADoTAAAAAAAAAAAAAAAADgAAAAAAAAAAAA=="],
    ["/", "AAAAAAoAAAAAAAAAAAAAAAAAJgAAAAAAAAAAAAAAABEtAAAAAAAAAAAAAAAANCAAAAAAAAAABAQAAAtBCwAAAAAAAAAREQAAIDAAAAAAAAAAABwcAAAcEwAAAAAAAAAAJiYAEzkAAAAAAAAAAAArKwAvPQAAAAAAAAAAACsrADweAAAAAAAAAAAAMSsABAAAAAAAAAAAAABMKwAAAAAAAAAAAAAAAFYrAAAAAAAAAAAAAAAAHQ4AAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABAsMzMrEQAAAAAAAAAFJycXFyk4DgAAAAAAAAcrDAAAAiYlAAAAAAAABysHAAAAFigAAAAAAAALLwcAAAAKIgAAAAAAABEtAAAAABIfAAAAAAAAES0AAAADLB8AAAAAAAAeNRUREy0wCwAAAAAAAA4nOkRAJggAAAAAAAAAAAUPEQ4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAFBwcFAAAAAAAAAAAABCQtLiwUAwAAAAAAAAANLCIiLjgZAAAAAAAAAA0VAQAGMjUJAAAAAAAACgsAAAAcQBIAAAAAAAAKBgAAABVAFQAAAAAAAAoGAAAAHj4QAAAAAAAEDQYAAAIsNAcAAAAAAAwTEhARITcYAQAAAAAAAg4rODg5FQIAAAAAAAAABBYbGxIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABkAAAAAAAAAAAAAAAARRAAAAAAAAAAAAAAAAExMAAAAAAAAAAAAAAANZSIAAAAAAAAAAAAAADNUAAAAAAAAAAAAAAAAWSIAAAAAAAAAAAAAADNlAAAAAAAAAAAAAAAAMzAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARSkAAAAAAAAAAAAAAA5cEgAAAAAAAAAAAAAAPmEAAAAAAAAAAAAAAABTJQAAAAAAAAAAAAAAAEUAAAAAAAAAAAAAAAAlKQAAAAAAAAAAAAAAAEocAAAAAAAAAAAAAAAfYQAAAAAAAAAAAAAAABw3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJGhcGAAIVHRsOAQAAAAkdLBsCECkjKSoMAAAAAAMcJAkTEQQTLRQAAAAEEiYgBQEAAxotEgAAAAwnLxoCAAMYKykMAAAABRkrHgMAAg4lLBAAAAAAAhkkCQIAAA0qFQEAAAACGCUdHwYACCYVAgAABxkoFw0jIhcgJg0BAAAJHBYFAQwgIyAQAwAAAAECAQAAAAACAgAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACBAQEAsAAAAAAAAAAAAmJRYlLBYAAAAAAAAAACEAAAAFMQsAAAAAAAAAIQAAAAAlHQAPJh0HAAAhAAAAABYsBTNCQh0AABsAAAAAFhYALEJCFgAAEAAAAAAdDwAWLCUHAAAdBQAACxYAAAAAAAAAADEzLCwlAAAAAAAAAAAADBsdEAUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAANISIeFwQAAAAAAAAAAis3KjM/JAEAAAAAAAADKRABBhc2FAAAAAAAAAQlAwAAASgnAAAAAAAABiQAAAAAHikAAAAAAAAHJgIAAAAaKAAAAAAAAAsqAwAAACIfAAAAAAAADjEMAAgbLQwAAAAAAAANOTMmMzkYAQAAAAAAAAEaKCggEQMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAA5JgAAAAAAAAAAAAAAADkmAAAAAAAAAAAAAAAAOSYAAAAAAAAAAAAAAAA5JgAACgAAAAAAAAAAADkmAA0zAAAAAAAAAAAAOSYAMzMAAAAAAAAAAAA5JgBADQAAAAAAAAAAAB0AAEAAAAAAAAAAAAANCgAAEwAAAAAAAAAAACYAAAAAAAAAAAAAAAAAJgAAAAAAAAAAAAAAAAAmAAAAAAAAAAAAAAAACjMAAAAAAAAAAAAAAAAdTQAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACcAAAAAAAAAAAAAAAA6DgAAAAAAAAAAAAAAAGEAAAAAAAAAAAAAAAATJwAAAAAAAAAAAAAAAHQ6AAAAAAAAAAAAAAAddBMAAAAAAAAAAAAAAEFIAAAAAAAAAAAAAAAAOgAAAAAAAAAAAAAAAA5BAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEGRwMAAAIFhgWBgAAAAUWIiYLACUrIC0cAAAAAAAGJBoAIgwBHCQAAAAABhMsEwADAAYiJAAAAAUiLS4NAAADIDAeAAAABRYdLBAAAAMYKiIAAAAAAAMkGwAAAAISJgUAAAAAAiIcDhYCAAolCAAAAxAdKgsILR0WIyAAAAAIJSQQAAAaJCceDAAAAAMIAwAAAAADBAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAADDAAAAAAAAAAAAAAAAA2PQAAAAAAAAAAAAAAAD0gAAAAAAAAAAAAAAAMNgAAAAAAAAAAAAAAADBJAAAAAAAAAAAAAAAAQTAAAAAAAAAAABAAABhRAAAAAAAAAAAAMAAAMFEAAAAAAAAAAAAwAAAtGAAAAAAAAAAAADAAAAAAAAAAAAAAAAAAMAAAAAAAAAAAAAAAAAAwAAAAAAAAAAAAAAAAADAAAAAAAAAAAAAAAAAAIA=="],
    ["D*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGExMFAAAAAAAAAAAAABAxMTEZAAAAAAAAAAAAAAAAEzEfAAAAAAAAAAAAAAAACDEAAAYZBgAAAAAAAAAAMQAIMUolAAAAAAAAAAAxAAg+SjEAAAAAAAAAACkAADhKJQAAAAAAAAAZJQAADhMJAAAACBkZHykIAAAAAAAAAAAMLiscBgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAB4XAAAAAAAAAAAAAAAAHhcAAAgXAAAAAAAAAAAeFwAAHikAAAAAAAAAAB4XAAA9FwAAAAAAAAARNQsAADMAAAAAAAAAABc9AAAAHgAAAAAAAAAAFz0AAAAAAAAAAAAAAAAXPQAAAAAAAAAAAAAAABc9AAAAAAAAAAAAAAAAIj0AAAAAAAAAAAAAAAAuPQAAAAAAAAAAAAAAAC49AAAAAAAAAAAAAAAALj0AAAAAAAAAAAAAAAAuPQAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMEhIFAAAAAAAAAAAAADFKSjEIAAAAAAAAAAAAEhIZMzcSAAAAAAAAAAAAAAAGMTEAAAAAAAAAAAAAAAAZQgAAAAAAAAAAAAAAABlKAAAAAAAAAAAAAAAAGTkAAAAAAAAAAAAAAAUxJQAAAAAAEhIAAAAIMTEIAAAAAAAZGQAlKisqBgAAAAAAABkZABAGAAAAAAAAAAAAGRkAAAAAAAAAAAAAAAAZGQ=="],
    ["N", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJAAAAAAAAAAAAAAAAADAQAAAADAAAAAAAAAAANjAGAAAkAAAAAAAAAAA2SBgAECoAAAAAAAAAADBAMAAYJAAAAAAAAAAADAgwGCAkAAAAAAAAAAAAABBAQCQAAAAAAAAAAAAAAEJIJAAAAAAAAAAAAAAAKEgkAAAAAAAAAAAAAAAGHg0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["N", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABEUAQAAAwcAAAAAAAAAJTQSAAAQHwAAAAAAAAAlNykJABwgAAAAAAAAACU3Nx8AHyAAAAAAAAAAJSgnLwIfIAAAAAAAAAAlFQYnKy8gAAAAAAAAACUSABU3NyAAAAAAAAAAJRIABTA3IAAAAAAAAAAhDgAAGzUYAAAAAAAAAAYBAAADDAUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAoAAAAAAAAAAAAAAAAdHQAAAAAAAAAAAAAADkgWAAAAAAAAAAAAAAAmVgAAAAAAAAAAAAAABUFBAAAAAAAAAAAAAAAWViYAAAAAAAAAAAAAACRNEwAAAAAAAAAAAAAAOTAAAAAAAAAAAAAAAApIHQAAAAAAAAAAAAAAK0EHAAAAAAAAAAAAAAA5KwAAAAAAAAAAAAAAAA4LAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAREwAAAAAAAAAAAAAAADQ6AAAAAAAAAAAAAAAANDUAAAAAAAAAAAAAAAA0JwAAAAAAAAAAAAAAADQnAAAAAAAAAAAAAAAANCcAAAAAAAAAAAAAAAA0JwAAAAAAAAAAAAAAADQgAAAAAAAAAAAAAAAANBMAAAAAAAAAAAAAAAA0EwAAAAAAAAAAAAAAEUUTAAAAAAAAAAAAAAAaTRMAAAAAAAAAAAAAABpNEwAAAAAAAAAAAAAAGk0TAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAVAAAAAAAAAAAAAAAADikAABAQBAAAAAAAAAAVLwAANz4kBwAAAAAAABUvAAAKECcpBAAAAAAAFS8AAAAACjcQAAAAAAAVLwAAAAAAKRAAAAAAACIpAAAAAAApEAAAAAAAKR8AAAAABTAQAAAAAAApHwAAAAAbKQQAAAAAACkfAAAVHC8OAAAAAAAAKR8AAC8kDAAAAAAAAAApGwAAAAAAAAAAAAAAACkQAAAAAAAAAAAAAAAFMBAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALDgAAAAAAAAAAAAAAACpLOC8JAAAAAAAAAAAAECMqTjgFAAAAAAAAAAAAAAAcSxUAAAAAAAAAAAAAAAA4IwAAAAAAAAAAAAAAADgjAAAAAAAAAAAAAAAAOBUAAAAAAAAAAAAAABU4CwAAAAAAAAAAAAATQhwAAAAAAAAAAAAgQEAVAAAAAAAAAAAAAA4cCQAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAADAwAAAAAAAAAAAAAAAASEgkcHBwKAAAAAAAAABISEisqNy4SAAAAAAAAEhIFBQMSLS4JAAAAAAASEgAAAAASNxkAAAAAABISAAAAAA43JQAAAAAJHxIAAAAADjcfAAAAAA4lEgAAAAASNxIAAAAADiUMAAAACSoqCQAAAAAOJQAMJSUxKgYAAAAAAA4lAA4qKiAKAAAAAAAADiUAAAAAAAAAAAAAAAAOJQAAAAAAAAAAAAAAAA4lAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFSsAAAAAAAAAAAAAAAA5QgAAAAAAAAAAAAAAEE4rAAAAAAAAAAAAAAAkQgkAAAAAAAAAAAAAADkvAAAAAAAAAAAAAAATRxMAAAAAAAAAAAAAACZAAAAAAAAAAAAAAAAQRysAAAAAAAAAAAAAACtVFQAAAAAAAAAAAAAAK0AFAAAAAAAAAAAAAAAcHAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAEwoAAAAAAAAAAAAAAAdIFgAAAAAAAAAAAAAAHToAAAAAAAAAAAAAAAc6JAAAAAAAAAAAAAAAHVcTAAAAAAAAAAAAAAAwVwAAAAAAAAAAAAAADk0wAAAAAAAAAAAAAAAdVx0AAAAAAAAAAAAAADFBBwAAAAAAAAAAAAAAQScAAAAAAAAAAAAAAAAhDgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAADgTAAAAAAAAAAAAAAAAVBwAAAAAAAAAAAAAAA5UHAAAAAAAAAAAAAAAHEsTAAAAAAAAAAAAAAAcOAAAAAAAAAAAAAAAABw4AAAAAAAAAAAAAAAAHDgAAAAAAAAAAAAAAAAcOAAAAAAAAAAAAAAAABwlAAAAAAAAAAAAAAAAMRwAAAAAAAAAAAAAAAA4HAAAAAAAAAAAAAAAADgcAAAAAAAAAAAAAAAAOBwAAAAAAAAAAAAAABNLEwAAAAAAAA=="],
    ["/", "AAAAAAAAAAkaBgAAAAAAAAAAAAAAGk0TAAAAAAAAAAAAAAAaQQoAAAAAAAAAAAAAACs0AAAAAAAAAAAAAAAANDQAAAAAAAAAAAAAAAA0NAAAAAAAAAAAAAAAADQ0AAAAAAAAAAAAAAAANBoAAAAAAAAAAAAAAAA0GgAAAAAAAAAAAAAAADoaAAAAAAAAAAAAAAAATRoAAAAAAAAAAAAAAABNGgAAAAAAAAAAAAAAAEURAAAAAAAAAAAAAAAANAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABwLQAAAAAAAAAAAAAALZwWAAAAAAAAAAAAAABDcAAAAAAAAAAAAAAAAEMtAAAAAAAAAAAAAAAAEQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["83", "AAAAAAAAAAAAAAAVCwAAAAAAAAAAAAAAAB8RAAAACRsgGQkAAAAEIhEAAAMhLSQvJQAAAAglDgAHBhwLAR0wBwAACCQGAAMAAAAIJzADAAAIHwAAAAAACyYyJwAAAAgfAAAAAAAIHS8qAAAACx8AAAYAAAACGS0GAAAWJAAABhkTAAAOLAcAABkmAAAAEygUFSolAAAAGSQAAAAEGSQmGwkAAAAZIAAAAAAAAAAAAAAAABkgAAAAAAAAAAAAAAAAGSAAAA=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEBgADFSIiFQMAAAAAABEiABUuIigzFQAAAAAAESYAFhUADS8aAAAAAAARIgAAAAAcMxoAAAAGABEaAAAAETMzEQAAABEAESIAAAAGIjMVAAAAEQARKwYEAAAGKCIAAAARABEtFSYJAAQmIAAAABEAERoGJigcKDMVAAAAEQAEAwAKIiYiFQMAAAARAAAAAAAAAAAAAAAAABEAAAAAAAAAAAAAAAAAEQ=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIEAAACBUZGQoAAAAAABEvCwQoLSItIgAAAAAABCMeCiINABUmAAAAAAALLxcAAAAGIiYAAAAAABEzEQAAACgzJgAAAAAAETMXAAAAFygqBgAAAAAGJiIAAAAABioRAAAAAAQjGRMeBAAEIwgAAA0AES8LETMoFygiAAAAEQAIEAADFSImHgoAAAARAAAAAAAAAAAAAAAAABEAAAAAAAAAAAAAAAAAEQ=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADgAAAAAAAAAAAAAAAA4uAAAAAAAAAAAAAAAAECMAAAAAAAAAAAAAAAAcEgAACSMJAAAAAAAAADESAAk3UzcHAAAAAAAJKgAACUFTSg4AAAAAABwqAAAAN1M3AAAAAAAAMRoAAAAVGhwAAAAAAAc3DgAAAAAAAAAAAAAAAA4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="]
  ];
  function b64(s) { var t = atob(s), a = new Array(t.length); for (var i = 0; i < t.length; i++) a[i] = t.charCodeAt(i); return a; }
  /* 기본 견본 + 사용자가 고쳐서 배운 견본([{code, f:[0..255]}]) */
  function protos(learned) {
    var out = BUILTIN.map(function (p) { return { code: p[0], f: unpack(b64(p[1])) }; });
    (learned || []).forEach(function (p) { if (p && typeof p.code === 'string' && p.f && p.f.length === F * F) out.push({ code: p.code, f: unpack(p.f) }); });
    return out;
  }
  root.DutyReader = { homography: homography, map: map, cornersFromCenters: cornersFromCenters, fitGrid: fitGrid, point: point, columnShift: columnShift, countRows: countRows, read: read, patch: patch, pack: pack, protos: protos };
  if (typeof module !== 'undefined') module.exports = root.DutyReader;
})(typeof self !== 'undefined' ? self : globalThis);
