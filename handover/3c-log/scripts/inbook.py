import re,sys
H=re.compile(rb'^(opaque )?([^ ]+) : '); cur=None; ln={}
for l in open(sys.argv[1],'rb'):
    m=H.match(l)
    if m: cur=m[2].decode(); ln[cur]=0
    if cur: ln[cur]+=len(l)
for pat in sys.argv[2:]:
    hits=[(k,v) for k,v in ln.items() if re.search(pat,k)]
    print(pat,len(hits)); [print('   ',k,v) for k,v in hits[:14]]
