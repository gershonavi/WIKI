"""Insert example figures into lessons.
Usage: python3 tools/add_example_figs.py MAPFILE
MAPFILE lines: lesson-prefix <TAB> example-number <TAB> q|s <TAB> fig-key <TAB> caption
q = after the question (before **פתרון), s = after the solution (end of the example)."""
import re, sys, glob
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1], encoding='utf-8') if l.strip() and not l.startswith('#')]
for pre, num, where, key, cap in rows:
    f, = glob.glob(f'course/{pre}-*.md')
    t = open(f, encoding='utf-8').read()
    if f'img/{key}.svg' in t:
        continue
    m = re.search(rf'\n#{{2,3}} דוגמה {num}\b[^\n]*\n', t)
    assert m, (pre, num)
    start = m.end()
    nxt = re.search(r'\n(?=#{2,3} |---\n)', t[start:])
    end = start + (nxt.start() if nxt else len(t) - start)
    block = t[start:end]
    img = f'![{cap}](img/{key}.svg)'
    if where == 'q' and '**פתרון' in block:
        i = block.index('**פתרון')
        block = block[:i] + img + '\n\n' + block[i:]
    else:
        block = block.rstrip('\n') + '\n\n' + img + '\n'
    t = t[:start] + block + t[end:]
    open(f, 'w', encoding='utf-8').write(t)
    print('added', key)
