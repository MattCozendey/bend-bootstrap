# usage: swap.py FILE FROM DEF..: puts the text of FROM for these defs into FILE; a def that FROM does not have is removed, one that FILE does not have goes in before the next one that it has
import re,sys
f,src,*ks=sys.argv[1:]
def blocks(s):
    out=[]; cur=[]
    for l in s.split('\n'):
        if re.match(r'(def|type) ',l):
            cut=len(cur)
            while cut and cur[cut-1].startswith('#'): cut-=1
            out.append(cur[:cut]); cur=cur[cut:]
        cur.append(l)
    return out+[cur]
nm=lambda b:next((re.match(r'(?:def|type) ([\w.]+)',l)[1] for l in b if re.match(r'(def|type) ',l)),None)
A=blocks(open(f,encoding='utf8').read()); B=blocks(open(src,encoding='utf8').read())
bi={nm(b):i for i,b in enumerate(B)}
def body(b): # without a section head that follows the def
    e=len(b)
    while e and (not b[e-1].strip() or b[e-1].startswith('#')): e-=1
    return b[:e],b[e:]
for k in ks:
    ai={nm(b):i for i,b in enumerate(A)}
    if k in ai and k in bi: A[ai[k]]=body(B[bi[k]])[0]+body(A[ai[k]])[1]
    elif k in ai: A[ai[k]:ai[k]+1]=[[l for l in body(A[ai[k]])[1] if l.startswith('#')]] if any(l.startswith('#') for l in body(A[ai[k]])[1]) else []
    else:
        j=next(ai[nm(B[i])] for i in range(bi[k]+1,len(B)) if nm(B[i]) in ai); A.insert(j,body(B[bi[k]])[0]+[''])
open(f,'w',encoding='utf8',newline='\n').write('\n'.join('\n'.join(b) for b in A))
