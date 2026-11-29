# usage: missinglinks.py FILE.wiki ... -- report links to titles recorded as missing on hewiki (and not local)
import re,sys,glob
miss={l.strip() for l in open('tools/missing_checked.txt') if l.strip()}
local={f[5:-5] for f in glob.glob('wiki/*.wiki')}
for f in sys.argv[1:]:
    s=open(f).read()
    for m in re.finditer(r'\[\[([^\]|#]+)(?:#[^\]|]*)?(?:\|[^\]]*)?\]\]',s):
        t=m.group(1).strip()
        if t in miss and t not in local: print(f[5:-5],'->',t)
