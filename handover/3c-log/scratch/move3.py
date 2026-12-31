# Lemmas that the engine half needs leave the WASM linker. usage: move3.py [save]
import bendlib as B,re,sys
SAVE='save' in sys.argv; P=lambda p:B.norm(B.ROOT+'/'+p); E='Incremental/Engine/proofs/'; L='Targets/Wasm/Link/proofs/'
NE=P(L+'num_edit.bend'); NM=P(L+'num_mem.bend'); RG=P('Targets/shared/proofs/registry.bend'); HM=P('Targets/shared/proofs/home_map.bend')
fs=B.load(); old={p:f.text for p,f in fs.items()}
def take(f,n):
    k,a,b=f.defs[n]; t=f.text; c=a; ls=t[:a].split('\n')
    j=len(ls)-1
    while j>0 and ls[j-1].startswith('#') and not re.match(r'# -+$',ls[j-1]): j-=1
    if j<len(ls)-1 and not re.match(r'# -+$',ls[j] ) : c=len('\n'.join(ls[:j]))+1
    d=t[c:b]; f.set(t[:c]+t[b:]); return d.rstrip()+'\n\n'
def retoken(f,mp):
    """names of other files: (path,name) -> (path,name)"""
    s=f.text; todo=[]
    for m in B.tokens(f):
        q,r,z=B.resolve(fs,f,m.group())
        if (q,r) in mp and s[max(0,m.start()-4):m.start()]!='def ': todo.append((m.start(),m.end(),mp[(q,r)]))
    if not todo: return
    al={}
    for _,_,(q,r) in todo:
        if q!=f.path and q not in al: al[q]=f.need(q,{RG:'G',HM:'Hp'}[q])
    s=f.text; todo=[]
    for m in B.tokens(f):
        q,r,z=B.resolve(fs,f,m.group())
        if (q,r) in mp and s[max(0,m.start()-4):m.start()]!='def ': todo.append((m.start(),m.end(),mp[(q,r)]))
    out=[]; last=0
    for a,b,(q,r) in todo: out+= [s[last:a],(al[q]+'.' if q!=f.path else '')+r]; last=b
    f.set(''.join(out)+s[last:])
mp={(NE,'not.by'):(RG,'not.by'),(NE,'at.no'):(RG,'at.no'),(NM,'Apart'):(HM,'Apart'),(NM,'get.set'):(HM,'get.set'),(NM,'get.other'):(HM,'get.other'),(NM,'name.apart'):(HM,'name.apart')}
a1=take(fs[NE],'at.no'); a2=take(fs[NE],'not.by')
h=''.join(take(fs[NM],n) for n in('Apart','get.set','name.apart','get.other'))
r=fs[RG]; r.set(r.text.replace('# Homes in their order\n# ---','# Not equal\n# ---------\n\n'+a1+a2+'# Homes in their order\n# ---',1))
f=B.File.__new__(B.File); f.path=HM
al={a:q for a,q in fs[NM].imports.items()}
hd='# Maps by homes\n# =============\n#\n# What one finds for a home after a change of a map.\n\nimport Base\n'
used={m.split('.')[0] for m in B.TOK.findall(h)}
f.text=hd+'\nTAIL'; f.parse()
im=''
for a,q in al.items():
    if a in used:
        if q==NE: a2_='G'; q=RG
        im+=f'import {f.rel(q)} as {"G" if q==RG else a}\n'
f.text=hd+'\n'.join(sorted(set(im.strip().split('\n')),key=im.index))+'\n\n'+h.replace('E.not.by','G.not.by').replace('E.at.no','G.at.no').rstrip()+'\n'; f.parse(); fs[HM]=f
for p,g in list(fs.items()): retoken(g,mp)
ch=[p for p in fs if fs[p].text!=old.get(p)]
print(len(ch)); print(fs[HM].text[:1500])
if SAVE:
    for p in ch: fs[p].save()
