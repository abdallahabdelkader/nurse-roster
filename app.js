/* جدول ورديات التمريض — منطق بناء الجدول + الواجهة */
(function (root) {
  'use strict';

  var DAYS = ['السبت', 'الأحد', 'الاثنين', 'الثلاثاء', 'الأربعاء', 'الخميس', 'الجمعة'];
  var DAY_LETTER = ['س', 'ح', 'ن', 'ث', 'ر', 'خ', 'ج'];
  var SHIFT_NAME = ['صباحي', 'مسائي', 'ليلي'];
  var SHIFT_LETTER = ['ص', 'م', 'ل'];
  var SHIFT_COST = [250, 280, 340];

  /* ---------- أدوات ---------- */

  function mulberry32(a) {
    return function () {
      a |= 0; a = a + 0x6D2B79F5 | 0;
      var t = Math.imul(a ^ a >>> 15, 1 | a);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }

  function emptyWeek(n) {
    var w = [], i;
    for (i = 0; i < n; i++) w.push([0, 0, 0, 0, 0, 0, 0]);
    return w;
  }

  function less(a, b) {
    for (var i = 0; i < a.length; i++) {
      if (a[i] < b[i]) return true;
      if (a[i] > b[i]) return false;
    }
    return false;
  }

  function nurseTally(week, n) {
    var s = 0, ng = 0, off = 0, d;
    for (d = 0; d < 7; d++) {
      if (week[n][d]) { s++; if (week[n][d] === 3) ng++; } else off++;
    }
    return { shifts: s, nights: ng, off: off };
  }

  function allTallies(week) {
    var out = [], n;
    for (n = 0; n < week.length; n++) out.push(nurseTally(week, n));
    return out;
  }

  /* وردية واحدة في اليوم، راحة بعد الليلي، ممنوع صباحي بعد مسائي */
  function canPlace(week, n, d, s) {
    if (week[n][d] !== 0) return false;
    if (d > 0) {
      var prev = week[n][d - 1];
      if (prev === 3) return false;
      if (prev === 2 && s === 1) return false;
    }
    if (s === 3 && d < 6 && week[n][d + 1] !== 0) return false;
    if (s === 2 && d < 6 && week[n][d + 1] === 1) return false;
    return true;
  }

  function coverage(week, N) {
    var cov = [], d, s, n;
    for (d = 0; d < 7; d++) cov.push([0, 0, 0]);
    for (n = 0; n < N; n++) {
      for (d = 0; d < 7; d++) {
        s = week[n][d];
        if (s) cov[d][s - 1]++;
      }
    }
    return cov;
  }

  /* ---------- بناء حل ممكن ---------- */


  /* لو مفيش ممرضة متاحة للوردية، ننقل وردية زميلة على نفس اليوم لممرضة تانية
     عشان نفضّي واحدة تقدر تشيل الوردية دي. بترجع رقم الممرضة اللي اتفضّت أو -1. */
  function repairSlot(week, d, s, sh, ni, cfg, rnd) {
    var N = cfg.N, i, j, tmp;
    var order = [];
    for (i = 0; i < N; i++) order.push(i);
    for (i = N - 1; i > 0; i--) {
      j = Math.floor(rnd() * (i + 1));
      tmp = order[i]; order[i] = order[j]; order[j] = tmp;
    }
    for (var oi = 0; oi < N; oi++) {
      var m = order[oi], s2 = week[m][d];
      if (!s2 || s2 === s) continue;
      week[m][d] = 0;
      var nightsM = ni[m] - (s2 === 3 ? 1 : 0) + (s === 3 ? 1 : 0);
      if (!canPlace(week, m, d, s) || sh[m] > cfg.maxShifts || nightsM > cfg.maxNights) {
        week[m][d] = s2;
        continue;
      }
      for (var pi = 0; pi < N; pi++) {
        var p = order[pi];
        if (p === m || week[p][d] !== 0) continue;
        if (sh[p] + 1 > cfg.maxShifts) continue;
        if (s2 === 3 && ni[p] + 1 > cfg.maxNights) continue;
        if (!canPlace(week, p, d, s2)) continue;
        week[p][d] = s2;
        sh[p] += 1;
        if (s2 === 3) ni[p] += 1;
        sh[m] -= 1;
        if (s2 === 3) ni[m] -= 1;
        return m;
      }
      week[m][d] = s2;
    }
    return -1;
  }

  function buildRoster(cfg, rnd) {
    var N = cfg.N, demand = cfg.demand;
    var week = emptyWeek(N);
    var sh = [], ni = [], n;
    for (n = 0; n < N; n++) { sh.push(0); ni.push(0); }

    var orders = [[3, 1, 2], [3, 2, 1], [1, 3, 2]];
    var oi, s, d, k, need, best, bestKey, key, workedPrev;

    for (d = 0; d < 7; d++) {
      var order = orders[Math.floor(rnd() * orders.length)];
      for (oi = 0; oi < 3; oi++) {
        s = order[oi];
        need = demand[d][s - 1];
        for (k = 0; k < need; k++) {
          best = -1; bestKey = null;
          for (n = 0; n < N; n++) {
            if (sh[n] >= cfg.maxShifts) continue;
            if (s === 3 && ni[n] >= cfg.maxNights) continue;
            if (!canPlace(week, n, d, s)) continue;
            workedPrev = (d > 0 && week[n][d - 1] !== 0) ? 1 : 0;
            key = [sh[n], s === 3 ? ni[n] : 0, workedPrev, rnd()];
            if (bestKey === null || less(key, bestKey)) { bestKey = key; best = n; }
          }
          if (best < 0) {
            best = repairSlot(week, d, s, sh, ni, cfg, rnd);
            if (best < 0) return null;
          }
          week[best][d] = s;
          sh[best]++;
          if (s === 3) ni[best]++;
        }
      }
    }
    return week;
  }


  /* بحث رجعي محدود (backtracking) لما البناء السريع ميوصلش لحل */
  function dfsRoster(cfg, rnd, budget) {
    var N = cfg.N, week = emptyWeek(N), sh = [], ni = [], n, d, k, oi;
    for (n = 0; n < N; n++) { sh.push(0); ni.push(0); }
    var slots = [];
    for (d = 0; d < 7; d++) {
      var order = [3, 2, 1];
      for (oi = 0; oi < 3; oi++) {
        for (k = 0; k < cfg.demand[d][order[oi] - 1]; k++) slots.push([d, order[oi]]);
      }
    }
    var nodes = 0;

    function capacityOk(from) {
      var cap = 0, i;
      for (i = 0; i < N; i++) cap += cfg.maxShifts - sh[i];
      return (slots.length - from) <= cap;
    }

    function go(i) {
      if (i === slots.length) return true;
      if (++nodes > budget) return false;
      var dd = slots[i][0], ss = slots[i][1], cands = [], nn;
      for (nn = 0; nn < N; nn++) {
        if (sh[nn] >= cfg.maxShifts) continue;
        if (ss === 3 && ni[nn] >= cfg.maxNights) continue;
        if (!canPlace(week, nn, dd, ss)) continue;
        cands.push([sh[nn], ss === 3 ? ni[nn] : 0, rnd(), nn]);
      }
      cands.sort(function (a, b) { return (a[0] - b[0]) || (a[1] - b[1]) || (a[2] - b[2]); });
      for (var ci = 0; ci < cands.length; ci++) {
        var m = cands[ci][3];
        week[m][dd] = ss; sh[m] += 1; if (ss === 3) ni[m] += 1;
        if (capacityOk(i + 1) && go(i + 1)) return true;
        week[m][dd] = 0; sh[m] -= 1; if (ss === 3) ni[m] -= 1;
        if (nodes > budget) return false;
      }
      return false;
    }
    return go(0) ? week : null;
  }

  /* ---------- تقييم ---------- */

  function score(week, cfg) {
    var N = cfg.N, cov = coverage(week, N), tall = allTallies(week);
    var d, s, unc = 0;
    for (d = 0; d < 7; d++) {
      for (s = 0; s < 3; s++) unc += Math.max(0, cfg.demand[d][s] - cov[d][s]);
    }
    var minS = Infinity, maxS = -Infinity, minN = Infinity, maxN = -Infinity;
    var sumS = 0, sumN = 0, varS = 0, varN = 0, i, t, meanS, meanN;
    for (i = 0; i < tall.length; i++) {
      t = tall[i];
      if (t.shifts < minS) minS = t.shifts;
      if (t.shifts > maxS) maxS = t.shifts;
      if (t.nights < minN) minN = t.nights;
      if (t.nights > maxN) maxN = t.nights;
      sumS += t.shifts; sumN += t.nights;
    }
    meanS = sumS / N; meanN = sumN / N;
    for (i = 0; i < tall.length; i++) {
      varS += (tall[i].shifts - meanS) * (tall[i].shifts - meanS);
      varN += (tall[i].nights - meanN) * (tall[i].nights - meanN);
    }
    varS /= N; varN /= N;
    return 1000 * unc + 20 * (maxN - minN) + 2 * (maxS - minS) + varN + 0.5 * varS;
  }

  /* ---------- تحسين: تبديل ورديات بين الممرضات ---------- */

  function improve(week, cfg, rnd, iters) {
    var N = cfg.N, cur = score(week, cfg), it;
    for (it = 0; it < iters; it++) {
      var a = Math.floor(rnd() * N), b = Math.floor(rnd() * N);
      if (a === b) continue;
      var d = Math.floor(rnd() * 7);
      var sa = week[a][d], sb = week[b][d];
      if (sa === 0 && sb === 0) continue;
      var rowA = week[a].slice(), rowB = week[b].slice();
      var ta = nurseTally(week, a), tb = nurseTally(week, b);

      if (sa !== 0 && sb === 0) {
        week[a][d] = 0;
        if (!canPlace(week, b, d, sa) || tb.shifts + 1 > cfg.maxShifts ||
            (sa === 3 && tb.nights + 1 > cfg.maxNights)) { week[a][d] = sa; continue; }
        week[b][d] = sa;
      } else if (sa === 0 && sb !== 0) {
        week[b][d] = 0;
        if (!canPlace(week, a, d, sb) || ta.shifts + 1 > cfg.maxShifts ||
            (sb === 3 && ta.nights + 1 > cfg.maxNights)) { week[b][d] = sb; continue; }
        week[a][d] = sb;
      } else if (sa !== 0 && sb !== 0 && sa !== sb) {
        week[a][d] = 0; week[b][d] = 0;
        if (!canPlace(week, a, d, sb) || !canPlace(week, b, d, sa)) {
          week[a][d] = sa; week[b][d] = sb; continue;
        }
        week[a][d] = sb; week[b][d] = sa;
      } else {
        continue;
      }

      var sc = score(week, cfg);
      if (sc <= cur + 1e-9) { cur = sc; } else { week[a] = rowA; week[b] = rowB; }
    }
  }

  /* ---------- الحل ---------- */

  function solveRoster(cfg) {
    var attempts = cfg.attempts || 150, best = null, bestScore = Infinity, t, w, sc, rnd;
    for (t = 0; t < attempts; t++) {
      rnd = mulberry32((cfg.seed || 1) + t * 7919);
      w = buildRoster(cfg, rnd);
      if (!w) continue;
      improve(w, cfg, rnd, 2500);
      sc = score(w, cfg);
      if (sc < bestScore - 1e-9) { bestScore = sc; best = w; }
      if (bestScore === 0) break;
    }
    if (!best) {
      for (t = 0; t < 4 && !best; t++) {
        rnd = mulberry32((cfg.seed || 1) + 99991 + t * 104729);
        w = dfsRoster(cfg, rnd, 400000);
        if (w) { improve(w, cfg, rnd, 2500); best = w; bestScore = score(w, cfg); }
      }
    }
    if (!best) return { week: null, score: Infinity };
    return { week: best, score: bestScore };
  }

  /* ---------- فحص الاحتياج ---------- */

  function demandCheck(cfg) {
    var N = cfg.N, d, s, total = 0, nights = 0, dayLoad, problems = [];
    for (d = 0; d < 7; d++) {
      dayLoad = 0;
      for (s = 0; s < 3; s++) { dayLoad += cfg.demand[d][s]; }
      total += dayLoad;
      nights += cfg.demand[d][2];
      if (dayLoad > N) {
        problems.push('يوم ' + DAYS[d] + ' محتاج ' + dayLoad + ' ممرضة في نفس اليوم وعندك ' + N + ' بس.');
      }
    }
    for (d = 1; d < 7; d++) {
      var dayTotal = cfg.demand[d][0] + cfg.demand[d][1] + cfg.demand[d][2];
      var prevNights = cfg.demand[d - 1][2];
      if (dayTotal + prevNights > N) {
        problems.push('يوم ' + DAYS[d] + ' محتاج ' + dayTotal + ' ممرضة، وفيه ' + prevNights +
          ' ممرضة لازم ترتاح بعد ليلي اليوم اللي قبله، فالمطلوب أكبر من ' + N + ' ممرضة.');
      }
    }
    if (total > N * cfg.maxShifts) {
      problems.push('الأسبوع محتاج ' + total + ' وردية، والطاقة القصوى ' + (N * cfg.maxShifts) +
        ' وردية (' + N + ' ممرضة × ' + cfg.maxShifts + '). قللي الاحتياج أو ارفعي الحد الأقصى أو زودي ممرضة.');
    }
    if (nights > N * cfg.maxNights) {
      problems.push('الليالي ' + nights + ' وردية، والحد الأقصى ' + (N * cfg.maxNights) +
        ' (' + N + ' ممرضة × ' + cfg.maxNights + ' ليلي).');
    }
    return { total: total, nights: nights, problems: problems };
  }

  function minNurses(cfg) {
    var d, s, total = 0, nights = 0, worstDay = 0, load;
    for (d = 0; d < 7; d++) {
      load = 0;
      for (s = 0; s < 3; s++) { load += cfg.demand[d][s]; total += cfg.demand[d][s]; }
      if (load > worstDay) worstDay = load;
      nights += cfg.demand[d][2];
    }
    return Math.max(
      worstDay,
      Math.ceil(total / cfg.maxShifts),
      cfg.maxNights > 0 ? Math.ceil(nights / cfg.maxNights) : 0
    );
  }

  function weekCost(cfg) {
    var d, s, c = 0;
    for (d = 0; d < 7; d++) for (s = 0; s < 3; s++) c += cfg.demand[d][s] * SHIFT_COST[s];
    return c;
  }

  /* ================= الواجهة ================= */

  var DEFAULT_NAMES = ['هبة', 'منى', 'سارة', 'نورهان', 'أميرة', 'رانيا', 'دعاء', 'إيمان', 'شيماء', 'مروة', 'أسماء'];

  var state = {
    names: DEFAULT_NAMES.slice(),
    demand: [[3, 2, 2], [3, 2, 2], [3, 2, 2], [3, 2, 2], [3, 2, 2], [3, 2, 2], [3, 2, 2]],
    maxShifts: 5,
    maxNights: 3,
    ward: 'القسم الداخلي — الدور الثالث',
    weekStart: '2026-12-19'
  };

  function $(id) { return document.getElementById(id); }

  function num(v, fallback) {
    var x = parseInt(v, 10);
    return isNaN(x) ? fallback : x;
  }

  function clamp(v, lo, hi) { return Math.max(lo, Math.min(hi, v)); }

  function fmt(n) { return n.toLocaleString('en-US'); }

  function saveState() {
    try { localStorage.setItem('ward-roster-v1', JSON.stringify(state)); } catch (e) {}
  }

  function loadState() {
    try {
      var raw = localStorage.getItem('ward-roster-v1');
      if (!raw) return;
      var s = JSON.parse(raw);
      if (s && s.names && s.names.length && s.demand && s.demand.length === 7) {
        state = s;
      }
    } catch (e) {}
  }

  function renderNurses() {
    var box = $('nurseList');
    box.innerHTML = '';
    state.names.forEach(function (name, i) {
      var row = document.createElement('div');
      row.className = 'nurse-item';
      var badge = document.createElement('span');
      badge.className = 'idx';
      badge.textContent = fmt(i + 1);
      var input = document.createElement('input');
      input.type = 'text';
      input.value = name;
      input.placeholder = 'اسم الممرضة';
      input.setAttribute('aria-label', 'اسم الممرضة ' + (i + 1));
      input.addEventListener('input', function () {
        state.names[i] = input.value;
        saveState();
        $('nurseCount').textContent = fmt(state.names.length) + ' ممرضة';
      });
      var del = document.createElement('button');
      del.type = 'button';
      del.className = 'del';
      del.title = 'حذف';
      del.setAttribute('aria-label', 'حذف ' + name);
      del.textContent = '×';
      del.addEventListener('click', function () {
        if (state.names.length <= 1) return;
        state.names.splice(i, 1);
        saveState();
        renderNurses();
      });
      row.appendChild(badge);
      row.appendChild(input);
      row.appendChild(del);
      box.appendChild(row);
    });
    $('nurseCount').textContent = fmt(state.names.length) + ' ممرضة';
  }

  function renderDemand() {
    var box = $('demandTable');
    var html = '<div class="dem-head"><span></span>';
    for (var s = 0; s < 3; s++) html += '<span class="dh s' + (s + 1) + '">' + SHIFT_NAME[s] + '</span>';
    html += '</div>';
    for (var d = 0; d < 7; d++) {
      html += '<div class="dem-row"><span class="dl">' + DAYS[d] + '</span>';
      for (var k = 0; k < 3; k++) {
        html += '<span class="di"><input type="number" min="0" max="40" inputmode="numeric" data-d="' + d +
          '" data-s="' + k + '" value="' + state.demand[d][k] + '" aria-label="' + DAYS[d] + ' ' + SHIFT_NAME[k] + '"></span>';
      }
      html += '</div>';
    }
    box.innerHTML = html;
    Array.prototype.forEach.call(box.querySelectorAll('input'), function (inp) {
      inp.addEventListener('input', function () {
        var d = num(inp.getAttribute('data-d'), 0), s = num(inp.getAttribute('data-s'), 0);
        state.demand[d][s] = clamp(num(inp.value, 0), 0, 40);
        saveState();
      });
      inp.addEventListener('change', function () {
        inp.value = state.demand[num(inp.getAttribute('data-d'), 0)][num(inp.getAttribute('data-s'), 0)];
      });
    });
  }

  function datesFor(startStr) {
    var out = [], i, d;
    var m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(startStr || '');
    if (!m) return out;
    d = new Date(Date.UTC(+m[1], +m[2] - 1, +m[3]));
    for (i = 0; i < 7; i++) {
      var x = new Date(d.getTime() + i * 86400000);
      out.push((x.getUTCDate()) + '/' + (x.getUTCMonth() + 1));
    }
    return out;
  }

  function renderRoster(week, cfg) {
    var dates = datesFor(state.weekStart);
    var html = '';
    var tall = allTallies(week);
    week.forEach(function (row, n) {
      var t = tall[n];
      html += '<div class="nrow">';
      html += '<div class="nhead"><span class="nname">' + escapeHtml(state.names[n] || ('ممرضة ' + (n + 1))) + '</span>';
      html += '<span class="nchips"><b>' + fmt(t.shifts) + '</b> وردية · <b>' + fmt(t.nights) + '</b> ليلي · <b>' + fmt(t.off) + '</b> راحة</span></div>';
      html += '<div class="week">';
      for (var d = 0; d < 7; d++) {
        html += '<div class="cell dh">' + DAY_LETTER[d] + (dates[d] ? '<i>' + dates[d] + '</i>' : '') + '</div>';
      }
      for (var d2 = 0; d2 < 7; d2++) {
        var s = row[d2];
        if (s) html += '<div class="cell s' + s + '" title="' + DAYS[d2] + ' — ' + SHIFT_NAME[s - 1] + '">' + SHIFT_LETTER[s - 1] + '</div>';
        else html += '<div class="cell off" title="' + DAYS[d2] + ' — راحة">·</div>';
      }
      html += '</div></div>';
    });
    $('roster').innerHTML = html;
  }

  function escapeHtml(s) {
    return String(s).replace(/[&<>"']/g, function (c) {
      return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
    });
  }

  function renderCoverage(week, cfg) {
    var cov = coverage(week, cfg.N);
    var html = '<div class="cov-grid">';
    html += '<div class="cov-cell head"></div>';
    for (var d = 0; d < 7; d++) html += '<div class="cov-cell head">' + DAY_LETTER[d] + '</div>';
    for (var s = 0; s < 3; s++) {
      html += '<div class="cov-cell rowhead s' + (s + 1) + '">' + SHIFT_NAME[s] + '</div>';
      for (var d2 = 0; d2 < 7; d2++) {
        var got = cov[d2][s], need = cfg.demand[d2][s];
        var cls = got >= need ? 'ok' : 'short';
        html += '<div class="cov-cell ' + cls + '">' + fmt(got) + '/' + fmt(need) + '</div>';
      }
    }
    html += '</div>';
    $('coverage').innerHTML = html;
  }

  function renderSummary(week, cfg, check) {
    var tall = allTallies(week);
    var minN = Infinity, maxN = -Infinity, minOff = Infinity, maxS = -Infinity;
    tall.forEach(function (t) {
      if (t.nights < minN) minN = t.nights;
      if (t.nights > maxN) maxN = t.nights;
      if (t.off < minOff) minOff = t.off;
      if (t.shifts > maxS) maxS = t.shifts;
    });
    var cost = weekCost(cfg);
    var cards = [
      { k: 'ورديات الأسبوع', v: fmt(check.total), s: 'تغطية كاملة لكل الورديات' },
      { k: 'تكلفة التمريض', v: fmt(cost) + ' ج.م', s: 'بمتوسط ' + fmt(Math.round(cost / (check.total || 1))) + ' ج.م للوردية' },
      { k: 'الليالي لكل ممرضة', v: fmt(minN) + ' – ' + fmt(maxN), s: 'توزيع متساوي على الفريق' },
      { k: 'أقل راحة', v: fmt(minOff) + ' أيام', s: 'أقصى ورديات للممرضة ' + fmt(maxS) }
    ];
    $('summaryCards').innerHTML = cards.map(function (c) {
      return '<div class="sum"><span class="k">' + c.k + '</span><span class="v">' + c.v + '</span><span class="s">' + c.s + '</span></div>';
    }).join('');
  }

  function renderCost(week, cfg, check) {
    var need = minNurses(cfg), have = cfg.N, cost = weekCost(cfg);
    var diff = have - need;
    var html = '';
    html += '<h2>حساب الأسبوع</h2>';
    html += '<div class="cost-row"><span>تكلفة الورديات (' + fmt(check.total) + ' وردية)</span><b>' + fmt(cost) + ' ج.م</b></div>';
    html += '<div class="cost-row"><span>سعر الوردية</span><b>صباحي ' + fmt(SHIFT_COST[0]) + ' · مسائي ' + fmt(SHIFT_COST[1]) + ' · ليلي ' + fmt(SHIFT_COST[2]) + ' ج.م</b></div>';
    html += '<div class="cost-row"><span>أقل عدد ممرضات يكفي الاحتياج ده</span><b>' + fmt(need) + ' ممرضة</b></div>';
    if (diff > 0) {
      html += '<p class="note">عندك <b>' + fmt(have) + '</b> ممرضة، يعني فيه <b>' + fmt(diff) +
        '</b> زيادة عن الحد الأدنى — تقدر تشيلهم من غير ما تغطية الورديات تقل.</p>';
    } else if (diff === 0) {
      html += '<p class="note">عندك <b>' + fmt(have) + '</b> ممرضة، وده بالظبط الحد الأدنى اللي يغطي الاحتياج.</p>';
    } else {
      html += '<p class="note warn">العدد أقل من الحد الأدنى بـ <b>' + fmt(-diff) +
        '</b> ممرضة، فمفيش جدول يغطي كل الورديات بالشروط الحالية.</p>';
    }
    $('costCard').innerHTML = html;
  }

  function renderModel(cfg, check) {
    var vars = cfg.N * 7 * 3;
    var covC = 21;
    var onePerDay = cfg.N * 7;
    var maxSh = cfg.N;
    var maxNi = cfg.N;
    var restC = cfg.N * 6;
    var cons = covC + onePerDay + maxSh + maxNi + restC * 2;
    var html = '';
    html += '<p class="lead">الجدول ده ناتج حل موديل برمجة صحيحة (Integer Programming): كل قرار «هل الممرضة تشتغل الوردية دي ولا لأ» متغير 0/1، والموديل بيختار القيم اللي تغطي كل الورديات بأقل تكلفة وبأعدل توزيع لليالي.</p>';

    html += '<h3>المتغيرات</h3>';
    html += '<div class="formula">x<sub>n,d,s</sub> = 1 لو الممرضة n تشتغل الوردية s في اليوم d، و 0 لو لا.</div>';
    html += '<p class="small">n = 1..' + fmt(cfg.N) + ' (الممرضات)، d = 1..7 (أيام الأسبوع)، s = 1..3 (صباحي، مسائي، ليلي).<br>عدد المتغيرات = ' +
      fmt(cfg.N) + ' × 7 × 3 = <b>' + fmt(vars) + '</b> متغير 0/1.</p>';

    html += '<h3>دالة الهدف</h3>';
    html += '<div class="formula">min Z = Σ<sub>n,d,s</sub> c<sub>s</sub> · x<sub>n,d,s</sub></div>';
    html += '<p class="small">c<sub>s</sub> = تكلفة الوردية: صباحي ' + fmt(SHIFT_COST[0]) + '، مسائي ' + fmt(SHIFT_COST[1]) +
      '، ليلي ' + fmt(SHIFT_COST[2]) + ' ج.م. التغطية بالظبط على الاحتياج معناها أقل تكلفة ممكنة، والأوزان الصغيرة في الهدف بتقلل الفرق في عدد الليالي بين الممرضات.</p>';

    html += '<h3>القيود</h3>';
    html += '<ol class="cons">';
    html += '<li><b>تغطية كل وردية:</b> Σ<sub>n</sub> x<sub>n,d,s</sub> ≥ الاحتياج<sub>d,s</sub> &nbsp; لكل يوم ووردية (21 قيد).</li>';
    html += '<li><b>وردية واحدة في اليوم:</b> Σ<sub>s</sub> x<sub>n,d,s</sub> ≤ 1 &nbsp; لكل ممرضة وكل يوم (' + fmt(onePerDay) + ' قيد).</li>';
    html += '<li><b>أقصى ورديات في الأسبوع:</b> Σ<sub>d,s</sub> x<sub>n,d,s</sub> ≤ ' + fmt(cfg.maxShifts) + ' (' + fmt(maxSh) + ' قيد).</li>';
    html += '<li><b>أقصى ليالي في الأسبوع:</b> Σ<sub>d</sub> x<sub>n,d,3</sub> ≤ ' + fmt(cfg.maxNights) + ' (' + fmt(maxNi) + ' قيد).</li>';
    html += '<li><b>راحة بعد الليلي:</b> x<sub>n,d,3</sub> + Σ<sub>s</sub> x<sub>n,d+1,s</sub> ≤ 1 (' + fmt(restC) + ' قيد).</li>';
    html += '<li><b>ممنوع صباحي بعد مسائي:</b> x<sub>n,d,2</sub> + x<sub>n,d+1,1</sub> ≤ 1 (' + fmt(restC) + ' قيد).</li>';
    html += '<li>x<sub>n,d,s</sub> ∈ {0, 1} — شرط الصحة (integrality).</li>';
    html += '</ol>';
    html += '<p class="small">إجمالي القيود في الموديل الحالي: <b>' + fmt(cons) + '</b> قيد.</p>';

    html += '<h3>طريقة الحل</h3>';
    html += '<p class="small">الحل بيتم على مرحلتين، وكلها على المتغيرات الصحيحة 0/1:</p>';
    html += '<ol class="cons">';
    html += '<li><b>بناء حل ممكن:</b> توزيع الورديات بترتيب من الأصعب للأسهل (الليلي الأول لأنه بيقفل اليوم اللي بعده)، وفي كل خطوة بتختار الممرضة الأقل تحميلاً واللي قواعدها بتسمح.</li>';
    html += '<li><b>تحسين بالتبديل:</b> نقل أو تبديل ورديات بين ممرضتين على نفس اليوم، والقبول بس لو التكلفة أو عدالة توزيع الليالي اتحسنت، لحد ما مفيش تبديل بيحسّن الهدف.</li>';
    html += '</ol>';
    html += '<p class="small">الطريقة دي بتوصل لحل بيغطي كل الورديات بالظبط، وبأقل تكلفة ممكنة في الغالب، وبتوزع الليالي بالتساوي (فرق ليلي واحد أو اتنين بين أي ممرضتين).</p>';
    $('modelBody').innerHTML = html;
  }

  function showError(msg) {
    var el = $('error');
    if (!msg) { el.hidden = true; el.innerHTML = ''; return; }
    el.hidden = false;
    el.innerHTML = msg;
  }

  function run() {
    var cfg = {
      N: state.names.length,
      demand: state.demand,
      maxShifts: clamp(num($('maxShifts').value, 5), 1, 7),
      maxNights: clamp(num($('maxNights').value, 3), 0, 7),
      seed: 20261214
    };
    state.maxShifts = cfg.maxShifts;
    state.maxNights = cfg.maxNights;
    saveState();

    if (!cfg.N) { showError('ضيفي ممرضات الأول.'); return; }

    var check = demandCheck(cfg);
    if (check.problems.length) {
      showError('<b>الاحتياج ده مش ممكن يغطى بالعدد والقواعد الحالية:</b><ul><li>' +
        check.problems.join('</li><li>') + '</li></ul>');
      $('results').hidden = true;
      return;
    }

    var res = solveRoster(cfg);
    if (!res.week) {
      showError('<b>مش لاقي جدول يغطي كل الورديات بالقواعد دي.</b> جرّبي تقللي الاحتياج في يوم أو ترفعي أقصى ورديات للممرضة أو تزودي ممرضة.');
      $('results').hidden = true;
      return;
    }

    var cov = coverage(res.week, cfg.N);
    var short = [];
    for (var d = 0; d < 7; d++) for (var s = 0; s < 3; s++) {
      if (cov[d][s] < cfg.demand[d][s]) short.push(DAYS[d] + ' ' + SHIFT_NAME[s]);
    }
    if (short.length) {
      showError('<b>مش قادر أوزّع كل الورديات بالقواعد دي.</b> ناقص في: ' + short.join('، ') +
        '. قللي احتياج الورديات دي أو ارفعي أقصى ورديات للممرضة.');
      $('results').hidden = true;
      return;
    }

    showError('');
    $('results').hidden = false;
    renderSummary(res.week, cfg, check);
    renderRoster(res.week, cfg);
    renderCoverage(res.week, cfg);
    renderCost(res.week, cfg, check);
    renderModel(cfg, check);
    var out = $('results');
    if (out.scrollIntoView) out.scrollIntoView({ behavior: 'smooth', block: 'start' });
  }

  function nextSaturday() {
    var d = new Date(), add = (6 - d.getDay() + 7) % 7;
    var x = new Date(d.getTime() + add * 86400000);
    return x.getFullYear() + '-' + ('0' + (x.getMonth() + 1)).slice(-2) + '-' + ('0' + x.getDate()).slice(-2);
  }

  function init() {
    state.weekStart = nextSaturday();
    loadState();
    $('wardName').value = state.ward || '';
    $('weekStart').value = state.weekStart || '2026-12-19';
    $('maxShifts').value = state.maxShifts;
    $('maxNights').value = state.maxNights;
    renderNurses();
    renderDemand();

    $('wardName').addEventListener('input', function () {
      state.ward = $('wardName').value;
      var t = document.querySelector('.ward-title');
      if (t) t.textContent = state.ward || 'قسم داخلي';
      saveState();
    });
    $('weekStart').addEventListener('change', function () {
      state.weekStart = $('weekStart').value;
      saveState();
    });
    $('addNurse').addEventListener('click', function () {
      state.names.push('ممرضة ' + (state.names.length + 1));
      saveState();
      renderNurses();
    });
    $('sameAll').addEventListener('click', function () {
      for (var d = 1; d < 7; d++) {
        for (var s = 0; s < 3; s++) state.demand[d][s] = state.demand[0][s];
      }
      saveState();
      renderDemand();
    });
    $('run').addEventListener('click', run);
    $('print').addEventListener('click', function () { window.print(); });
    var wt = document.querySelector('.ward-title');
    if (wt && state.ward) wt.textContent = state.ward;
  }

  if (typeof module !== 'undefined' && module.exports) {
    module.exports = {
      solveRoster: solveRoster, buildRoster: buildRoster, score: score,
      coverage: coverage, allTallies: allTallies, demandCheck: demandCheck,
      minNurses: minNurses, weekCost: weekCost, canPlace: canPlace,
      DAYS: DAYS, SHIFT_NAME: SHIFT_NAME
    };
  }
  if (typeof document !== 'undefined') {
    if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
    else init();
  }
  root.WardRoster = root.WardRoster || {};
})(typeof window !== 'undefined' ? window : global);
