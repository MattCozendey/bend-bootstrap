# static check of all .bend files of src: imports that do not exist, and Alias.Name that the imported file does not define
import re,os,subprocess,sys
al=[f for f in subprocess.check_output(['git','ls-files','-co','--exclude-standard','src'],text=True).split() if f.endswith('.bend') and os.path.exists(f)]
T={f:open(f).read() for f in al}
D={}
for f,t in T.items():
    d=set(re.findall(r'^(?:def|type|law|@?record|data|object)\s+([A-Za-z_][\w.]*)',t,re.M))
    d|=set(re.findall(r'^\s+([A-Z][\w.]*)\s*\{',t,re.M))
    d|=set(re.findall(r'^([A-Za-z_][\w.]*)\s*(?::|=)',t,re.M))
    D[f]=d
n=0
for f,t in T.items():
    if '/bench/' in f: continue
    im={}
    for p,a in re.findall(r'^import (\.\S+\.bend) as (\w+)',t,re.M):
        g=os.path.normpath(os.path.join(os.path.dirname(f),p))
        if g not in T: print('NOFILE',f.split('/')[-1],p); n+=1; continue
        im[a]=g
    code='\n'.join(l.split('#')[0] for l in t.split('\n') if not l.startswith('import'))
    miss={}
    for a,x in re.findall(r'(?<![\w.])([A-Z]\w*)\.([A-Za-z_][\w.]*)',code):
        if a in im and x.rstrip('.') not in D[im[a]]: miss.setdefault((a,x),0)
    for (a,x) in miss:
        if (a+'.'+x) in D[f]: continue
        print('NONAME',f.split('/')[-1],a+'.'+x,'of',im[a].split('/')[-1]); n+=1
print('problems',n)
