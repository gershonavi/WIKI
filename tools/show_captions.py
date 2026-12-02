"""Add a visible <sub>caption</sub> line right under every figure in the school/geometry lessons
(gfm input to pandoc does not turn alt text into a caption). Idempotent."""
import re, glob
n = 0
for f in sorted(glob.glob('course/[SG][0-9]*.md')):
    L = open(f, encoding='utf-8').read().split('\n')
    out = []
    for i, line in enumerate(L):
        out.append(line)
        m = re.match(r'^!\[([^\]]*)\]\(img/[^)]+\)\s*$', line)
        if not m:
            continue
        nxt = next((x for x in L[i + 1:] if x.strip()), '')
        if nxt.startswith('<sub>'):
            continue
        out += ['', f'<sub>{m.group(1)}</sub>']
        n += 1
    open(f, 'w', encoding='utf-8').write('\n'.join(out))
print('captions added:', n)
