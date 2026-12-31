# tpl.py NAME: writes NAME.bend from NAME.tpl. «X» is a macro of macros.txt (X = text, on one line), or of a line "#def X = text" of the template
import sys,re,os
R='WORKTREE/src/Targets/Pair/proofs/link/'
M={}
for line in open('macros.txt').read().split('\n'):
    if ' = ' in line and not line.startswith('#'): k,v=line.split(' = ',1); M[k]=v
for n in sys.argv[1:]:
    m=dict(M); out=[]
    for line in open(n+'.tpl').read().split('\n'):
        if line.startswith('#def '): k,v=line[5:].split(' = ',1); m[k]=v
        else: out.append(line)
    t='\n'.join(out)
    while '«' in t:
        t=re.sub('«([^«»]*)»',lambda x:m[x.group(1)],t)
    used=[l.split() for l in open('alias.txt').read().split('\n') if l]
    imp='import Base\n'+''.join(f'import {f} as {a}\n' for a,f in used if re.search(r'(?<![\w.])'+a+r'\.[A-Za-z]',t) and f!='./'+n+'.bend')
    t=t.replace('IMPORTS\n',imp)
    open(R+n+'.bend','w').write(t)
