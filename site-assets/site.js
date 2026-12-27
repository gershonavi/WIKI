/* Search, menus and table of contents. No dependencies; the site stays readable without it. */
(function () {
  var root = document.documentElement.getAttribute('data-root') || '';
  var KINDS = ['שיעור', 'ערך', 'קורס', 'קטגוריה'];
  var index = null, waiting = null;

  function norm(s) {
    return s.toLowerCase().normalize('NFD').replace(/[\u0300-\u036f\u0591-\u05c7]/g, '')
      .replace(/["'`\u05f3\u05f4\u2018\u2019\u201c\u201d]/g, '')
      .replace(/[\u2010-\u2015\u2212\u05be\-_\/(),.:;]+/g, ' ')
      .replace(/ך/g, 'כ').replace(/ם/g, 'מ').replace(/ן/g, 'נ').replace(/ף/g, 'פ').replace(/ץ/g, 'צ')
      .replace(/\s+/g, ' ').trim();
  }
  function load() {
    if (!waiting) waiting = fetch(root + 'search-index.json').then(function (r) {
      if (!r.ok) throw new Error(r.status);
      return r.json();
    }).then(function (rows) {
      /* row: [title, path, kind, note, other names] */
      index = rows.map(function (r) {
        return { t: r[0], u: r[1], k: r[2], n: r[3], a: norm(r[0]), b: norm(r[3] + ' ' + (r[4] || '')) };
      });
    }).catch(function (e) { waiting = null; throw e; });
    return waiting;
  }
  function score(e, q, words) {
    var s;
    if (e.a === q) s = 0;
    else if (e.a.indexOf(q) === 0) s = 1;
    else if ((' ' + e.a).indexOf(' ' + q) >= 0) s = 2;
    else {
      var where = 0;
      for (var i = 0; i < words.length; i++) {
        var w = words[i], inA = (' ' + e.a).indexOf(' ' + w) >= 0 || (' ' + e.a).indexOf(' ה' + w) >= 0;
        if (inA) continue;
        if (e.a.indexOf(w) >= 0) where = Math.max(where, 1);
        else if (e.b.indexOf(w) >= 0) where = Math.max(where, 2);
        else return -1;
      }
      s = 3 + where;
    }
    return s * 1000 + (e.k === 1 ? 5 : 0) + e.a.length / 10;
  }
  function find(text, max) {
    var q = norm(text), words = q.split(' ');
    if (!q) return [];
    return index.map(function (e) { return [score(e, q, words), e]; })
      .filter(function (x) { return x[0] >= 0; })
      .sort(function (x, y) { return x[0] - y[0]; })
      .slice(0, max).map(function (x) { return x[1]; });
  }
  function item(e) {
    var li = document.createElement('li'), a = document.createElement('a'), sm = document.createElement('small');
    a.href = root + e.u; a.textContent = e.t;
    sm.textContent = KINDS[e.k] + (e.n ? ': ' + e.n : '');
    sm.dir = 'auto';
    return { li: li, a: a, sm: sm };
  }

  document.querySelectorAll('form.find').forEach(function (form, n) {
    var input = form.querySelector('input'), list = document.createElement('ul'), at = -1;
    if (form.hasAttribute('data-full')) return;
    list.className = 'hits'; list.id = 'hits' + n; list.hidden = true; list.setAttribute('role', 'listbox');
    list.setAttribute('aria-label', 'הצעות חיפוש');
    form.appendChild(list);
    input.setAttribute('role', 'combobox'); input.setAttribute('aria-controls', list.id);
    input.setAttribute('aria-expanded', 'false'); input.setAttribute('aria-autocomplete', 'list');
    function close() { list.hidden = true; at = -1; input.setAttribute('aria-expanded', 'false'); input.removeAttribute('aria-activedescendant'); }
    function none(text) {
      list.textContent = '';
      var li = document.createElement('li'); li.className = 'none'; li.textContent = text; list.appendChild(li);
      list.hidden = false;
    }
    function show() {
      var v = input.value;
      if (!norm(v)) return close();
      load().then(function () {
        if (input.value !== v) return;
        var hits = find(v, 8);
        if (!hits.length) return none('אין תוצאות. נסו מילה אחת, או את השם באנגלית.');
        list.textContent = ''; at = -1; input.removeAttribute('aria-activedescendant');
        hits.forEach(function (e, i) {
          var x = item(e); x.a.appendChild(x.sm); x.a.tabIndex = -1; x.li.id = list.id + '-' + i;
          x.li.setAttribute('role', 'option'); x.li.setAttribute('aria-selected', 'false');
          x.li.appendChild(x.a); list.appendChild(x.li);
        });
        list.hidden = false; input.setAttribute('aria-expanded', 'true');
      }).catch(function () { none('החיפוש לא נטען. בדקו את החיבור ונסו שוב.'); });
    }
    function move(d) {
      var o = list.querySelectorAll('[role=option]');
      if (list.hidden || !o.length) return;
      if (at >= 0) o[at].setAttribute('aria-selected', 'false');
      at = (at + d + o.length + (at < 0 && d < 0 ? 1 : 0)) % o.length;
      o[at].setAttribute('aria-selected', 'true'); o[at].scrollIntoView({ block: 'nearest' });
      input.setAttribute('aria-activedescendant', o[at].id);
    }
    input.addEventListener('focus', function () { load().catch(function () {}); if (input.value) show(); });
    input.addEventListener('input', show);
    input.addEventListener('keydown', function (ev) {
      if (ev.key === 'ArrowDown') { ev.preventDefault(); move(1); }
      else if (ev.key === 'ArrowUp') { ev.preventDefault(); move(-1); }
      else if (ev.key === 'Escape') close();
      else if (ev.key === 'Enter' && at >= 0) { ev.preventDefault(); location.href = list.querySelectorAll('a')[at].href; }
    });
    document.addEventListener('click', function (ev) { if (!form.contains(ev.target)) close(); });
    form.addEventListener('focusout', function (ev) { if (ev.relatedTarget && !form.contains(ev.relatedTarget)) close(); });
  });

  /* search page */
  var out = document.getElementById('results');
  if (out) {
    var box = document.querySelector('form[data-full] input'), head = document.getElementById('results-count');
    var run = function () {
      var v = box.value;
      if (!norm(v)) { out.textContent = ''; head.textContent = ''; return; }
      load().then(function () {
        if (box.value !== v) return;
        var hits = find(v, 201), more = hits.length > 200;
        hits = hits.slice(0, 200);
        out.textContent = '';
        head.textContent = !hits.length ? 'אין תוצאות עבור "' + v + '". נסו מילה אחת, או את השם באנגלית.'
          : more ? 'מוצגות 200 התוצאות הקרובות ביותר. הוסיפו מילה כדי לצמצם.'
          : hits.length === 1 ? 'תוצאה אחת' : hits.length + ' תוצאות';
        hits.forEach(function (e) { var x = item(e); x.li.appendChild(x.a); x.li.appendChild(x.sm); out.appendChild(x.li); });
      }).catch(function () { head.textContent = 'החיפוש לא נטען. בדקו את החיבור ונסו שוב.'; });
    };
    box.value = new URLSearchParams(location.search).get('q') || '';
    box.addEventListener('input', run);
    run();
    if (!box.value) box.focus();
  }

  /* menus: one open at a time */
  var menus = document.querySelectorAll('.menu details');
  menus.forEach(function (d) {
    d.addEventListener('toggle', function () { if (d.open) menus.forEach(function (o) { if (o !== d) o.open = false; }); });
  });
  document.addEventListener('click', function (e) { menus.forEach(function (d) { if (!d.contains(e.target)) d.open = false; }); });
  document.addEventListener('keydown', function (e) {
    if (e.key === 'Escape') menus.forEach(function (d) { if (d.open) { d.open = false; d.querySelector('summary').focus(); } });
    if (e.key === '/' && !/^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement.tagName) && !e.ctrlKey && !e.metaKey && !e.altKey) {
      var all = [].filter.call(document.querySelectorAll('form.find input'), function (i) { return i.offsetParent; });
      if (all.length) { e.preventDefault(); all[0].focus(); }
    }
  });

  /* table of contents: open beside the text on wide screens, folded on narrow ones; marks the current section */
  var toc = document.querySelector('.toc details');
  if (toc) {
    var wide = window.matchMedia('(min-width:64.01rem)');
    var fit = function () { toc.open = wide.matches; };
    fit(); wide.addEventListener('change', fit);
    toc.addEventListener('click', function (e) { if (e.target.closest('a') && !wide.matches) toc.open = false; });
    var links = {}, heads = [];
    toc.querySelectorAll('a').forEach(function (a) {
      var id = decodeURIComponent(a.hash.slice(1)), h = document.getElementById(id);
      if (h) { links[id] = a; heads.push(h); }
    });
    if ('IntersectionObserver' in window && heads.length) {
      var mark = function () {
        var cur = null;
        heads.forEach(function (h) { if (h.getBoundingClientRect().top < 130) cur = h; });
        toc.querySelectorAll('a.here').forEach(function (a) { a.classList.remove('here'); a.removeAttribute('aria-current'); });
        if (cur) { links[cur.id].classList.add('here'); links[cur.id].setAttribute('aria-current', 'true'); }
      };
      var io = new IntersectionObserver(mark, { rootMargin: '-120px 0px -60% 0px' });
      heads.forEach(function (h) { io.observe(h); });
      mark();
    }
  }

  /* old links such as index.html#subject now live on ARTICLES.html */
  if (document.body.classList.contains('home') && location.hash) {
    var old = decodeURIComponent(location.hash.slice(1));
    if (old && !document.getElementById(old)) location.replace('ARTICLES.html' + location.hash);
  }
})();
