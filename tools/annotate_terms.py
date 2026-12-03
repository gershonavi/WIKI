"""Mark terms that exist in he.wikipedia with a he: prefix, using a cached list of titles.

Usage: python3 tools/annotate_terms.py <tsv> <file-with-he-titles-one-per-line>
"""
import sys, re

tsv, helist = sys.argv[1], sys.argv[2]
have = {l.strip() for l in open(helist, encoding='utf-8') if l.strip()}
out = []
for line in open(tsv, encoding='utf-8').read().splitlines():
    if not line.strip() or line.startswith('#'):
        out.append(line); continue
    parts = line.split('\t')
    arts = [a.strip() for a in parts[3].split('|') if a.strip()]
    parts[3] = '|'.join(('he:' + a if a in have and not a.startswith('he:') else a) for a in arts)
    out.append('\t'.join(parts))
open(tsv, 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print('annotated', tsv)
