import json,glob,collections,sys,re
fs=sorted(glob.glob(sys.argv[1]+'/*.cpuprofile'))
p=json.load(open(fs[-1]))
nodes={n['id']:n for n in p['nodes']}
parent={}
for n in p['nodes']:
    for c in n.get('children',[]): parent[c]=n['id']
def name(i):
    fn=nodes[i]['callFrame']['functionName']
    m=re.search(r'\[(.*)\]',fn); nm=m.group(1) if m else fn
    nm=nm.replace('_2f_','/').replace('_3a_',':')
    return re.sub(r':\d+$','',nm)
self=collections.Counter()
for s,d in zip(p.get('samples',[]),p.get('timeDeltas',[])): self[s]+=d
target=sys.argv[2]
agg=collections.Counter()
for i,t in self.items():
    if name(i).endswith(target):
        j=i
        # first ancestor with different name
        while j in parent and name(j).endswith(target): j=parent[j]
        agg[name(j)]+=t
for fn,t in agg.most_common(12): print(f'{t/1000:7.1f} ms  {fn}')
