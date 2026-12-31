import re,collections
src=open('../../bend-bootstrap/.cache/merge/sup-size-check.py').read()
src=src.split("norm=lambda")[0]
import sys; exec(src)
w=g('show',A+':src/Compiler/Flat/proofs/weight_nums.bend').decode().replace('\r\n','\n')
wv={d:v for d,v in re.findall(r'^def (\w+)\(\) -> \w+:\n  (.+)$',w,re.M)}
def ev(e):
    e=e.strip()
    return e
def clean(t,extra):
    names={}
    for m in list(re.finditer(r'^import (\S*nums\.bend) as (\w+)\n',t,re.M)):
        table=val if ('Shared/proofs/nums' in m[1] or m[1]=='./nums.bend') else (wv if 'weight_nums' in m[1] else None)
        if table is None: continue
        t=t.replace(m[0],'',1); names[m[2]]=table
    for a,tb in names.items(): t=re.sub(r'\b'+a+r'\.(\w+)\(\)',lambda k: tb.get(k[1],'??'+k[1]),t)
    return re.findall(r'[A-Za-z_0-9.~]+|\S',t)
rest=[]
for f,o,n in zip(files,texts[0::2],texts[1::2]):
    if o is None or n is None: print('only in one version:',f); continue
    a,b=clean(o,0),clean(n,0)
    if a!=b:
        k=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
        rest.append((f,' '.join(a[max(0,k-4):k+10]),' '.join(b[max(0,k-4):k+10])))
print('still not equal:',len(rest))
for f,x,y in rest[:14]: print(f,'\n   old',x[:150],'\n   new',y[:150])
