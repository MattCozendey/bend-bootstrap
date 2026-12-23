import json,glob,collections,sys,re
fs=sorted(glob.glob(sys.argv[1]+'/*.cpuprofile'))
p=json.load(open(fs[-1]))
nodes={n['id']:n for n in p['nodes']}
self=collections.Counter()
for s,d in zip(p.get('samples',[]),p.get('timeDeltas',[])): self[s]+=d
agg=collections.Counter()
for i,t in self.items():
    fn=nodes[i]['callFrame']['functionName']
    if 'wasm-function' in fn:
        m=re.search(r'\[(.*)\]',fn); name=m.group(1) if m else fn
        name=name.replace('_2f_','/').replace('_3a_',':')
        name=re.sub(r':\d+$','',name)
        agg[name]+=t
tot=sum(agg.values())
print(f'wasm total {tot/1000:.0f} ms')
for fn,t in agg.most_common(int(sys.argv[2]) if len(sys.argv)>2 else 24): print(f'{t/tot*100:5.1f}%  {t/1000:7.1f} ms  {fn}')
