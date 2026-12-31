# size-src.py REPO ROOT..: the bytes of source that a root reads, and what they are
import sys,re,os
R=sys.argv[1]
def go(p,s):
    p=os.path.normpath(p)
    if p in s or not os.path.exists(p): return
    t=open(p,encoding='utf8').read(); s[p]=t
    for m in re.finditer(r'^import (\S+)',t,re.M):
        if m[1]!='Base': go(os.path.join(os.path.dirname(p),m[1]),s)
for r in sys.argv[2:]:
    s={}; go(os.path.join(R,r),s); b=lambda t:len(t.encode())
    tot=sum(map(b,s.values())); com=sum(b(l.strip())+1 for t in s.values() for l in t.split('\n') if l.strip().startswith('#')); ind=sum(len(l)-len(l.lstrip(' ')) for t in s.values() for l in t.split('\n'))
    pr=sum(b(t) for p,t in s.items() if os.sep+'proofs'+os.sep in p or p.endswith('proof.bend')); ex=sum(len(re.findall(r'\S+',t)) for t in s.values())
    print(r,'files',len(s),'bytes',tot,'comments',com,'indent',ind,'proof files',pr,'words',ex)
