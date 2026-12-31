# arity.py FILE: calls with another number of arguments than the def, also for the imported files
import re,sys,os
f=os.path.abspath(sys.argv[1]); d=os.path.dirname(f)
def split(s,i):
    # s[i]=='(' : the top-level parts
    n=0;k=i;st=i+1;r=[];q=0
    while True:
        c=s[k]
        if c in '([{<' and not(c=='<' and s[k-1] in ' ='): n+=1
        elif c in ')]}' or (c=='>' and s[k-1] not in '-=' and n>1):
            n-=1
            if n==0:
                p=s[st:k].strip(); 
                if p: r.append(p)
                return r,k
        elif c==',' and n==1: r.append(s[st:k]); st=k+1
        k+=1
def defs(p):
    t=open(p).read(); o={}
    for m in re.finditer(r'^def ([\w.]+)\(',t,re.M):
        try: o[m[1]]=len(split(t,m.end()-1)[0])
        except IndexError: pass
    return o
t=open(f).read(); al={'':defs(f)}
for m in re.finditer(r'^import (\S+) as (\w+)',t,re.M):
    p=os.path.join(d,m[1])
    if os.path.exists(p): al[m[2]]=defs(p)
for m in re.finditer(r"(?<![\w.])((?:([A-Z]\w*)\.)?([a-zA-Z][\w.]*))\(",t):
    a=m[2] or ''; n=m[3]
    if t[max(0,m.start()-4):m.start()]=='def ': continue
    if a not in al and a: n=a+'.'+n; a=''
    e=al.get(a,{}).get(n)
    if e is None: continue
    try: g=len(split(t,m.end()-1)[0])
    except IndexError: continue
    if g!=e: print(t.count('\n',0,m.start())+1,m[1],'has',e,'gets',g)
