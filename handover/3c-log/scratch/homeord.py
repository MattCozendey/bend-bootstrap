import bendlib as B,re,os,sys
P=lambda p:B.norm(B.ROOT+'/'+p)
NO='Targets/Wasm/Link/proofs/num_order.bend';NF='Targets/Wasm/Link/proofs/num_func.bend'
rd=lambda p:open(B.ROOT+'/'+p,encoding='utf8').read()
def cut(t,n):
    m=re.search(r'^def '+re.escape(n)+r'\(.*?(?=^(?:def|type|law|#) ?|\Z)',t,re.M|re.S); return m[0],t.replace(m[0],'')
t=rd(NO)
for n in('Name','name.eq','name.refl'):
    try: _,t=cut(t,n)
    except TypeError: print('no',n)
t=re.sub(r'# Names \(forwarded[^\n]*\n# -+\n+','',t)
t=t.replace('# Link: the orders of the linker\n# ==============================','# The order of homes\n# ==================')
nf=rd(NF)
for n in('home.same.l','home.same.r'): t=t.rstrip()+'\n\n'+cut(nf,n)[0].rstrip().replace('O.home.eq','home.eq')+'\n'
d=os.path.dirname(NO)
def r(m):
    q=os.path.relpath(os.path.normpath(d+'/'+m[1]),'Targets/shared/proofs').replace('\\','/'); return 'import '+(q if q.startswith('.') else './'+q)+' as '+m[2]
t=re.sub(r'^import (\.\S+) as (\w+)$',r,t,flags=re.M)
open(sys.argv[1],'w',encoding='utf8',newline='').write(t)
