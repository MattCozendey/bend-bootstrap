import subprocess,re,sys
A,B=sys.argv[1:3]
g=lambda *a: subprocess.run(['git',*a],capture_output=True).stdout
files=[f for f in g('diff','--name-only',A,B).decode().split('\n') if f]
req=''.join(f'{r}:{f}\n' for f in files for r in (A,B)).encode()
out=subprocess.run(['git','cat-file','--batch'],input=req,capture_output=True).stdout
texts=[];i=0
while i<len(out):
    j=out.index(b'\n',i); h=out[i:j].split()
    if h[-1]==b'missing': texts.append(None); i=j+1; continue
    n=int(h[-1]); texts.append(out[j+1:j+1+n].decode('utf-8').replace('\r\n','\n')); i=j+2+n
nums=next(t for f,t in zip(files,texts[1::2]) if f=='src/Shared/proofs/nums.bend')
defs=re.findall(r'^def (\w+)\(\) -> (\w+):\n  (.+)$',nums,re.M); val={d:v for d,_,v in defs}
bad=[d for d,t,v in defs if not (re.fullmatch(r'n(\d+)',d) and v==d[1:]+'n' and t=='Nat')]
print(len(defs),'names; not simply nK = Kn:',len(bad),bad[:8]); print([ (d,t,v) for d,t,v in defs if d in bad][:4])
norm=lambda t: re.sub(r'\s+',' ',t)
diff=[]
for f,o,n in zip(files,texts[0::2],texts[1::2]):
    if f.endswith('proofs/nums.bend') and 'Shared' in f: continue
    if n is None: diff.append((f,'missing in new')); continue
    m=re.search(r'^import (\S*proofs/nums\.bend|\./nums\.bend) as (\w+)\n',n,re.M)
    if not m or o is None: diff.append((f,'no import or new')); continue
    n2=n.replace(m[0],'',1); n2=re.sub(r'\b'+m[2]+r'\.(\w+)\(\)',lambda k: val.get(k[1],'??'),n2)
    if norm(n2)!=norm(o): diff.append((f,'differs'))
print(len(files),'files; not equal after putting the numbers back:',len(diff)); [print(' ',*d) for d in diff[:12]]
