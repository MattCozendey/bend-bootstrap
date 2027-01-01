import re,sys; sys.path.insert(0,'C:/Users/mathe/AppData/Local/Temp/claude/s/607709163098/scratchpad')
from golf2 import defs
ar=[1,1,2,3,1,2,3,2,3,3,3,1,1,1,3,0,3,0,3]
def allby(x,P,args_tup,ind='  '):
    it=[]
    for i,n in enumerate(ar): it.append(args_tup if i==10 else '_ => '*n+'{==}')
    return f'Rt.by({x}, {P}, '+', '.join(it)+')'
def keeps(f):
    lab=f'{{Rt.lab(z) == Rt.lab({f}(z)) : Maybe<&2, List<&2, Word(8n)>>}}'; pr=lambda z:f'{{Rt.Two.map({f}, {f}, Rt.pair({z})) == Rt.pair({f}({z})) : Maybe<&2, Rt.Two>}}'
    return f'''def {f}.lab(x: Bk.Term) -> {lab.replace('(z)','(x)')}:
  {allby('x','z => '+lab,'_ => _ => _ => {==}')}

def {f}.pair(x: Bk.Term) -> {pr('x')}:
  {allby('x','z => '+pr('z'),'+q => +a => +b => Rt.quan.by(q, z => '+pr('Bk.Term.Tup{z, a, b}')+', {==}, {==}, {==})')}

'''
def put(p,new,imp):
    s=open(p,encoding='utf8',newline='').read()
    for names,txt in new:
        D={n:(a,b) for n,a,b in defs(s)}
        for n in names[1:]:
            a,b=D[n]; s=s[:a]+s[b:].lstrip('\n'); D={n:(a,b) for n,a,b in defs(s)}
        a,b=D[names[0]]; s=s[:a]+txt.strip('\n')+s[b:]
    if imp not in s:
        j=[m.end() for m in re.finditer(r'(?m)^import .*$',s)][-1]; s=s[:j]+'\n'+imp+s[j:]
    open(p,'w',encoding='utf8',newline='').write(s); print(p,s.count('\n'))
MW=lambda n:f'Maybe<&2, Word({n})>'; MB='Maybe<&2, List<&2, Word(8n)>>'
def dir_(flip,a,b): return (b,a) if flip else (a,b)
def eqs(f,flip,sfx,word,words,bytes_):
    # flip: the map is on the left
    st=lambda rd,x,T: '{%s == %s : %s}'%(*dir_(flip,rd(x),rd(f'{f}({x})')),T)
    nn=lambda T,x,y,hx,hy: f'Rt.nothing({T}, {x}, {y}, {hx}, {hy})' if not flip else f'Rt.nothing({T}, {y}, {x}, {hy}, {hx})'
    l=f'{f}.lab'; pp=f'{f}.pair'
    W0=lambda x:f'Pg.Program.unword(0n, {x})'; WS=lambda x:f'Pg.Program.unword(1n+p, {x})'; B=lambda x:f'Pg.Program.unbytes({x})'
    con=lambda z:f'Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(b), {z})'
    bc=lambda x,y:f'Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), {x}, {y})'
    rw=lambda ih,l0,r0: f'%{ih} : {{{l0} == {r0}}}'
    left=lambda t:t
    uw=lambda x:f'Pg.Program.unword(p, {x})'; u8=lambda x:f'Pg.Program.unword(8n, {x})'
    # after both rewrites the two sides are the same: rewrite the right-hand member away
    L,R=dir_(flip,'w',f'{f}(w)'); rL,rR=dir_(flip,'r',f'{f}(r)')
    out0=f'''def {word}.none(+t: Bk.Term, s: Rt.Bare<t>) -> {st(W0,'t',MW('0n'))}:
  match s:
    case Rt.Bare{{+k, +u, +e}}:
      %e : {st(W0,'_',MW('0n'))}
      {{==}}
    case Rt.BareNo{{+hs, +h}}:
      {nn(MW('0n'),W0('t'),W0(f+'(t)'),'h',f'Rt.bare.none({f}, t, Rt.is_bare({f}(t)), {l}, {l}, {pp}, hs)')}

def {words}(+p: Nat, +t: Bk.Term, s: Rt.Bits<p, t>, ih: @+w: Bk.Term -> {st(uw,'w',MW('p'))}) -> {st(WS,'t',MW('1n+p'))}:
  match s:
    case Rt.Bits{{+k, +b, +u1, +w, +u2, +e}}:
      %e : {st(WS,'_',MW('1n+p'))}
      %ih(w) : {{{con(uw(L))} == {con('_')} : {MW('1n+p')}}}
      {{==}}
    case Rt.BitsNo{{+hs, +h}}:
      {nn(MW('1n+p'),WS('t'),WS(f+'(t)'),'h',f'Rt.bits.none(p, {f}, t, Rt.is_bits(p, {f}(t)), {", ".join([l]*4+[pp]*4)}, hs)')}
'''
    outb=f'''def {bytes_}.go(+t: Bk.Term, s: Rt.Bytes<t>) -> {st(B,'t',MB)}:
  match s:
    case Rt.Nought{{+k, +u, +e}}:
      %e : {st(B,'_',MB)}
      {{==}}
    case Rt.More{{+k, +w, +r, +u, +e, s1}}:
      %e : {st(B,'_',MB)}
      %{'word' if flip else 'word_same'}(8n, w) : {{{bc(u8(L),B(rL))} == {bc('_',B(rR))} : {MB}}}
      %{bytes_}.go(r, s1) : {{{bc(u8(L),B(rL))} == {bc(u8(L),'_')} : {MB}}}
      {{==}}
    case Rt.No{{+he, +hc, +h}}:
      {nn(MB,B('t'),B(f+'(t)'),'h',f'Rt.bytes.none({f}, t, Rt.bytes({f}(t)), {", ".join([l]*4+[pp]*4)}, he, hc)')}

def {bytes_}(+t: Bk.Term) -> {st(B,'t',MB)}:
  {bytes_}.go(t, Rt.bytes(t))
'''
    return out0,outb
if __name__=='__main__':
    # shared: two readings that both give nothing
    p='src/Theory/proofs/read_terms.bend'; s=open(p,encoding='utf8').read()
    if 'def nothing(' not in s:
        s=s.rstrip('\n')+'''

def nothing(-A: Data, -x: Maybe<&2, A>, -y: Maybe<&2, A>, h: {x == None{} : Maybe<&2, A>}, g: {y == None{} : Maybe<&2, A>}) -> {x == y : Maybe<&2, A>}:
  Equal.trans(Maybe<&2, A>, x, None{}, y, h, Equal.sym(Maybe<&2, A>, y, None{}, g))
'''
        open(p,'w',encoding='utf8',newline='\n').write(s)
    q='src/Compiler/Naive/proofs/bytes.bend'
    a,b=eqs('nf',True,'','word0','word.s','bytes')
    a=a.replace('def word0.none(+t: Bk.Term, s: Rt.Bare<t>)','def word0(+t: Bk.Term, s: Rt.Bare<t>)')
    s=open(q,encoding='utf8',newline='').read(); D={n:s[x:y] for n,x,y in defs(s)}
    w=D['word'].replace('word0(t)','word0(t, Rt.is_bare(t))').replace('word.s(p, t, ','word.s(p, t, Rt.is_bits(p, t), ')
    put(q,[(['word0'],keeps('nf')+a.split('\n\ndef word.s')[0]),(['word.s'],'def word.s'+a.split('\n\ndef word.s')[1]),(['word'],w),(['bytes'],b)],'import ../../../Theory/proofs/read_terms.bend as Rt')
    q='src/Theory/proofs/quans.bend'
    a,b=eqs('nrm',False,'','word_same.0','word_same.s','bytes_same'); a=a.replace('word_same.0.none','word_same.0')
    w=f'''
def word_same(n: Nat, +t: Bk.Term) -> {{Pg.Program.unword(n, t) == Pg.Program.unword(n, nrm(t)) : Maybe<&2, Word(n)>}}:
  match n:
    case 0n:
      word_same.0(t, Rt.is_bare(t))
    case 1n++p:
      word_same.s(p, t, Rt.is_bits(p, t), w => word_same(p, w))
'''
    s=open(q,encoding='utf8',newline='').read(); D={n:s[x:y] for n,x,y in defs(s)}
    ask=D['ask_same']; sig=ask.split('\n')[0]
    hit=[l.strip() for l in ask.split('\n') if '%bytes_same(' in l or 'do_same(' in l]; print(sig); print('\n'.join(hit))
    hit='\n      '.join(hit); hit=re.sub(r'\bk25\b','k',hit); hit=re.sub(r'\bk61\b','u',hit); hit=re.sub(r'\ba36\b','w',hit); hit=re.sub(r'\ba47\b','r',hit)
    G=sig.split(' -> ',1)[1].rstrip(':')
    ad='Ss.Session.unstep.as_do'
    T='Maybe<&2, Ss.Session.DoPayload>'
    g=lambda x,y:f'{{nS(Ss.Session.unstep.from_do({x})) == nS(Ss.Session.unstep.from_do({y})) : Maybe<&2, Ss.Session.Step>}}'
    an=f'''def ask_same.go(+t: Bk.Term, s: Rt.Do<t>) -> {G}:
  match s:
    case Rt.Do{{+k, +w, +r, +u, +e}}:
      %e : {g(ad+'(_)',ad+'(nrm(_))')}
      {hit}
    case Rt.DoNo{{+hs, +h}}:
      %Equal.sym({T}, {ad}(t), None{{}}, h) : {g('_',ad+'(nrm(t))')}
      %Equal.sym({T}, {ad}(nrm(t)), None{{}}, Rt.do.none(nrm, t, Rt.is_do(nrm(t)), nrm.lab, nrm.lab, nrm.pair, nrm.pair, nrm.pair, hs)) : {g('None{}','_')}
      {{==}}

{sig.replace('(t: Bk.Term)','(+t: Bk.Term)')}
  ask_same.go(t, Rt.is_do(t))
'''
    put(q,[(['word_same'],keeps('nrm')+a+w),(['bytes_same'],b),(['ask_same'],an)],'import ./read_terms.bend as Rt')
