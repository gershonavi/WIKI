"""Turn [[Title]] / [[Title|text]] into he.wikipedia links in the given markdown files."""
import re, sys, urllib.parse
for f in sys.argv[1:]:
    t = open(f).read()
    def rep(m):
        title, _, text = m.group(1).partition('|')
        url = 'https://he.wikipedia.org/wiki/' + urllib.parse.quote(title.replace(' ', '_'))
        return f'[{text or title}]({url})'
    open(f, 'w').write(re.sub(r'\[\[([^\]]+)\]\]', rep, t))
