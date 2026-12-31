import re,os,glob,sys
OUT=sys.argv[1] if len(sys.argv)>1 else 'src/Targets/Spirv/Build/proofs/seen_col/'
src=open('handover/inside/seen_col.py').read(); a=src.index('def split('); b=src.index('SG={}'); exec(src[a:b])
F={}
def L(p):
    if p not in F:
        s=open(p).read(); F[p]=({m[1]:len(split(s,m.end()-1)[0]) for m in re.finditer(r'(?m)^def ([\w.]+)\(',s)},{m[2]:os.path.normpath(os.path.join(os.path.dirname(p),m[1])) for m in re.finditer(r'(?m)^import (\S+) as (\S+)',s)},s)
    return F[p]
for p in sorted(glob.glob(OUT+'*.bend')):
    ds,im,s=L(p)
    for m in re.finditer(r'(?<![\w.])([A-Za-z]\w*(?:\.\w+)*)\(',s):
        if s[max(0,m.start()-4):m.start()]=='def ': continue
        w=m[1]; h,_,r=w.partition('.'); n=None
        if w in ds: n=ds[w]
        elif h in im and 'proofs' in im[h] and os.path.exists(im[h]) and r in L(im[h])[0]: n=L(im[h])[0][r]
        if n is None: continue
        k=len(split(s,m.end()-1)[0])
        if k>n or (k<n and k>0): 
            d=re.findall(r'(?m)^def ([\w.]+)',s[:m.start()])[-1]; print(os.path.basename(p),d,'calls',w,k,'has',n)
for p in sorted(glob.glob(OUT+'*.bend')):
    ds,im,s=L(p); t=re.sub(r'(?m)#.*$','',re.sub(r'(?m)^import.*$','',s))
    for h in set(re.findall(r'(?<![\w.])([A-Z][a-z]\w*)\.[\w]',t))|{'L','K'}:
        if h not in im and h not in('Nat','List','Bool','Maybe','Equal','U32','Empty','Word','Sigma','Unit') and re.search(r'(?<![\w.])'+h+r'\.\w',t) and not re.search(r'(?m)^(def|type|law) '+h+r'\b',t): print('NO IMPORT',os.path.basename(p),h)
