"""Insert exercise figures. MAPFILE lines: lesson-prefix TAB exercise-number TAB fig-key TAB caption.
The figure (with a visible caption) goes after the exercise statement, before its <details> solution."""
import re, sys, glob
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1], encoding='utf-8') if l.strip() and not l.startswith('#')]
for pre, num, key, cap in rows:
    f, = glob.glob(f'course/{pre}-*.md')
    t = open(f, encoding='utf-8').read()
    if f'img/{key}.svg' in t:
        continue
    m = re.search(rf'^\*\*תרגיל {num}\.?\*\*', t, re.M)
    assert m, (pre, num)
    d = t.find('<details>', m.end())
    nxt = re.search(r'^\*\*תרגיל \d+\.?\*\*|^#{1,3} ', t[m.end():], re.M)
    if d < 0 or (nxt and m.end() + nxt.start() < d):
        d = m.end() + (nxt.start() if nxt else len(t) - m.end())
    ins = f'![{cap}](img/{key}.svg)\n\n<sub>{cap}</sub>\n\n'
    t = t[:d] + ins + t[d:]
    open(f, 'w', encoding='utf-8').write(t)
    print('added', key)
