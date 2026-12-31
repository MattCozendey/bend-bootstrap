# which defs of some source files are in a book. usage: asked.py BOOK SRCROOT FILE...
import re,sys,collections
H=re.compile(rb'^(?:opaque )?([^ ]+) : '); have=collections.Counter()
for l in open(sys.argv[1],'rb'):
    m=H.match(l)
    if m: have[re.sub(r'\.qv+(_\d+)?$','',m[1].decode())]+=1
esc=lambda s: s.replace('_','__')
tot=0; miss=[]
for f in sys.argv[3:]:
    t=open(sys.argv[2]+'/'+f,encoding='utf8').read(); pre=esc(f[:-5]).replace('/','_2f_')+'_3a_'
    for m in re.finditer(r'^(def|type|law) ([^\s(<:]+)(\(\s*~|<\s*~)?',t,re.M):
        tot+=1
        if not have[pre+esc(m[2])]: miss.append((f.split('/')[-1],m[1],m[2],'template' if m[3] else ''))
print('names in the source',tot,'not in the book',len(miss),collections.Counter((k,z) for _,k,_,z in miss)); print(miss[:12])
