import re,sys
t=open(sys.argv[1]).read()
for d in sys.argv[2:]:
    m=re.search(r'((?:^#[^\n]*\n)*)^def '+re.escape(d)+r'\(.*?(?=\n\n|\Z)',t,re.S|re.M)
    print((m.group(0)[:2600] if m else '-- none '+d)+'\n')
