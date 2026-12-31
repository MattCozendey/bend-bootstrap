import sys,re,collections
k=dict(l.rstrip('\n').split('\t') for l in open(sys.argv[1])); n=collections.Counter(); c=collections.Counter(); seen=collections.defaultdict(set); tot=0; cur=None; files=collections.Counter(); inst=collections.Counter()
H=re.compile(rb'^(?:opaque )?([^ ]+) : ')
for l in open(sys.argv[2],'rb'):
    m=H.match(l)
    if m:
        w=m[1].decode(); b=re.sub(r'\.qv+(_\d+)?$','',w); b=b.split('_7e_')[0]; cur=k.get(b); f=b.split('_3a_')[0]
        if cur: c[cur]+=1; seen[cur].add(b)
        isq='.qv' in w or '_7e_' in w
    tot+=len(l); 
    if cur: n[cur]+=len(l)
    if m: ff=f; qq=isq
    files[ff]+=len(l)
    if qq: inst[ff]+=len(l)
print('book',tot)
for x in n: print(x,'defs',c[x],'names',len(seen[x]),'bytes',n[x],f'{100*n[x]/tot:.2f}%')
print('instances and constants of templates',sum(inst.values()),f'{100*sum(inst.values())/tot:.1f}%')
print('largest files'); 
for f,b in files.most_common(25): print(f'{b:10} {100*b/tot:5.2f}%  instances {inst[f]:10}  {f}')
