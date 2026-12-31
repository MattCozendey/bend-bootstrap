import subprocess,re,sys
from vocab import *
import lawtext as LT
OUT='MAIN/.cache/merge/laws-3c.txt'
OLD={'Targets/Wasm/spec.bend':'Compiler/Wasm/spec.bend','Targets/Wasm/Build/spec.bend':'Compiler/Wasm/Build/spec.bend'}
def wt(f,n):
    t=open('WORKTREE/src/'+f,encoding='utf8',newline='').read()
    m=re.search(r'^law '+n+r':\n((?:[ \t].*\n?|\n(?=[ \t]))+)',t,re.M); return m[0].rstrip()
NEW={'edit_advances_revision':'Demand/wasm_spec.bend'}
notes={}
exec(open('notes3c.py',encoding='utf8').read())
o=[HEAD]
PP={'the_log_is_the_truth':'Wasm','every_function_has_the_right_origin':'Wasm','edit_advances_revision':'wasm_spec','a_module_has_a_last_part':'Session'}
for i,(f,n) in enumerate(LT.W,1):
    o.append(f'\n{"="*90}\nLAW {i}. {n}\n{"="*90}\n')
    pa,a=LT.find('44b0df73',n); pb,b=LT.find('e1acaabf',n); pc=NEW.get(n,f); c=wt(pc,n)
    o.append(f'Text on main ({pa}):\n{a}\n')
    o.append(f'Text on the branch ({pb}): '+('the same, word for word.' if a==b else '\n'+b)+'\n')
    o.append(f'Text now (src/{pc}): '+('the same as on main, word for word.' if c==a else 'the same as on the branch, word for word.' if c==b else '\n'+c)+'\n')
    V={r:vocab(r,n,PP.get(n,'') if r=='mine' else '')[0] for r in FS}
    T={r:{x[1]:x for x in V[r]} for r in FS}
    ch=[k for k in T['main'] if k!=n and k in T['mine'] and norm(body(FS['main'],T['main'][k]))!=norm(body(FS['mine'],T['mine'][k]))]
    gone=[k for k in T['main'] if k not in T['mine']]; new=[k for k in T['mine'] if k not in T['main']]
    same=[k for k in T['main'] if k in T['mine'] and k not in ch and k!=n]
    o.append('Definitions of the specification below it, main against now (names of files and aliases left out):')
    o.append('  same text: '+(', '.join(same) or 'none'))
    o.append('  other text: '+(', '.join(ch) or 'none')+'   (see part C)')
    o.append('  moved or gone: '+(', '.join(gone) or 'none')+'   (see part C)')
    E={r:{x[1] for x in vocab(r,n,PP.get(n,'') if r=='mine' else '')[1]} for r in('main','mine')}
    o.append('  named outside the specification files, only on main: '+(', '.join(sorted(E['main']-E['mine'])) or 'none'))
    o.append('  named outside the specification files, only now: '+(', '.join(sorted(E['mine']-E['main'])) or 'none'))
    o.append('  new: '+(', '.join(new) or 'none')+'\n')
    o.append(notes[n])
o.append(SPV)
o.append('\n'+'='*90+'\nPART C. The definitions with another text\n'+'='*90+'\n\n'+CNOTE)
done=set()
for f,n in LT.W:
    M={x[1]:x for x in vocab('main',n)[0]}; N={x[1]:x for x in vocab('mine',n,PP.get(n,''))[0]}
    for k in M:
        if k in done or k==n: continue
        if k in N and norm(body(FS['main'],M[k]))!=norm(body(FS['mine'],N[k])):
            done.add(k); o.append(f'\n{k}\nmain ({rel("main",M[k][0])}):\n{body(FS["main"],M[k])}\nnow ({rel("mine",N[k][0])}):\n{body(FS["mine"],N[k])}')
            w={'Host.count':'Session/pieces','Host.row':'Session/pieces','Host.pieces':'Session/pieces','Client.pieces':'Session/pieces','Server.replies':'Server/contract','Server.serves':'Server/contract','Used.if':'Server/contract','Book.found':'Server/contract','Step':'Engine/steps','Books.same':'Engine/steps','Book.steps':'Engine/steps','Known.replay':'shared/log','Side.replay':'shared/log'}.get(k)
            if w:
                for x in [(p,k) for p in FS['mine'] if w in p and k in FS['mine'][p].defs][:1]: o.append(f'which is ({rel("mine",x[0])}):\n{body(FS["mine"],x)}')
o.append('\nMOVED DEFINITIONS\n')
seen=set(); right=[]
for f,n in LT.W:
    M={x[1]:x for x in vocab('main',n)[0]}; N={x[1]:x for x in vocab('mine',n,PP.get(n,''))[0]}
    for k in M:
        if k in N or k in seen or k==n: continue
        seen.add(k)
        if k.startswith('Module.') or k=='Session.outcome_of': right.append(M[k]); continue
        c=[(p,k) for p in FS['mine'] if re.search('Session/pieces|Engine/steps',p) and k in FS['mine'][p].defs]
        assert c,(n,k)
        eq=norm(body(FS['main'],M[k]))==norm(body(FS['mine'],c[0]))
        o.append(f'{k}: {rel("main",M[k][0])} -> {rel("mine",c[0][0])}, '+('same body' if eq else 'OTHER BODY\n'+body(FS['main'],M[k])+'\n'+body(FS['mine'],c[0])))
o.append('\nRight, which the branch changed (laws 2 and 3)\n\nOn main:')
for x in right: o.append(body(FS['main'],x))
o.append('\nNow:')
N=vocab('mine','incremental_is_right')[0]; M={x[1] for x in vocab('main','incremental_is_right')[0]}
for x in N:
    if x[1] not in M: o.append(f'# {rel("mine",x[0])}\n'+body(FS['mine'],x))
o.append('\nTHE SHARED STATEMENTS\n')
def put(path,names):
    f=[p for p in FS['mine'] if p.endswith(path)][0]
    o.append(f'# {rel("mine",f)}')
    for k in (names or FS['mine'][f].defs): o.append(body(FS['mine'],(f,k))+'\n')
put('Session/Server/contract.bend',['Session','Session.bytes','History','Incremental','Incremental.right','Client.replies','Client.fresh','Client.right','Client.finishes','Tells','Server.tells','Work.is_new','Server.reuses'])
put('Targets/shared/log.bend',['Truth']); put('Targets/shared/origin.bend',None); put('Demand/spec.bend',['Edit.Good','Edit.advances'])
put('Targets/Wasm/spec.bend',['After','Fresh','Same','Live','Fast','Has']); put('Targets/Spirv/edits.bend',None); put('Targets/Spirv/Build/spec.bend',None)
o.append(PAIR)
open(OUT,'w',encoding='utf8',newline='').write('\n'.join(o)+'\n')
