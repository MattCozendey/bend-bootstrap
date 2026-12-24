import json,glob,collections,sys,re
fs=sorted(glob.glob(sys.argv[1]+'/*.cpuprofile'))
p=json.load(open(fs[-1]))
target=sys.argv[2]
depth=int(sys.argv[3]) if len(sys.argv)>3 else 1
nodes={n['id']:n for n in p['nodes']}
parent={}
for n in p['nodes']:
    for c in n.get('children',[]): parent[c]=n['id']
def nm(i):
    fn=nodes[i]['callFrame']['functionName']
    m=re.search(r'\[(.*)\]',fn); name=m.group(1) if m else fn
    name=name.replace('_2f_','/').replace('_3a_',':')
    return re.sub(r':\d+$','',name).split('/')[-1]
self=collections.Counter()
for s,d in zip(p.get('samples',[]),p.get('timeDeltas',[])): self[s]+=d
agg=collections.Counter(); tot=0
for i,t in self.items():
    if target not in nm(i): continue
    tot+=t
    # walk up skipping same-name frames
    j=i; chain=[]
    while j in parent and len(chain)<depth:
        j=parent[j]
        n=nm(j)
        if target in n or (chain and chain[-1]==n): continue
        chain.append(n)
    agg[' <- '.join(chain)]+=t
print(f'{target} total {tot/1000:.1f} ms')
for k,t in agg.most_common(25): print(f'{t/1000:7.1f} ms  {k}')
