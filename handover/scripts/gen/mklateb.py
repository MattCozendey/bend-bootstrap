#!/usr/bin/env python3
# Late in the words of the state: src/Targets/Spirv/Build/proofs/lanes_late.bend
P='WORKTREE/src/Targets/Spirv/Build/proofs/'
im=open(P+'lanes_adopt.bend').read().split('\n')
im=[l for l in im if l.startswith('import ')]
im=[l for l in im if 'adopt' not in l]
out=['\n'.join(im)+'''
import ../../Machine/proofs/late_text.bend as X
import ../../Machine/proofs/late.bend as La
import ./lanes_adopt.bend as Da

# The first lane takes the value of a late entry, in the words of the state
# ===========================================================================
#
# Late of ../../Machine/group.bend. ws: what the 8 places for entries have, also those that no entry uses; fc: how many entries there are; ready: the entries that have a result. The entry f is the first one that is late:
# the lane runs its call itself (phase 2) and the record id has its value kl, kh. g: the frame that waits for it, and hd its first word, which names its function. fp: the frame of the machine that the next call reads. The
# watched frames of the lane end at 960 + ba, and the entry f has its frame at 1 + f + ba.

def Shape(ws: Lv.Ones()) -> X.Ents():
  match ws:
    case Nil{}:
      Nil{}
    case Con{Lv.One{_, _, r, p}, rest}:
      Con{X.Ent{Ar.Num{r}, p}, Shape(rest)}

def At(ws: Lv.Ones(), n: Nat) -> Maybe<&2, Lv.One>:
  match ws n:
    case Nil{} _:
      None{}
    case Con{x, _} 0n:
      Some{x}
    case Con{_, rest} 1n+p:
      At(rest, p)

# the entries stay, and the next call gives the value to the frame g. The epoch stays
def Went(+cs: Mm.Buffers, +two: Nat, +l: Nat, +fp: Nat, +g: Nat, +kl: U32, +kh: U32, +gh: U32, +e: U32, +ws: Lv.Ones()) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Gc.And(S.Link.is(u, two, G.At.epoch(), e), Gc.And(Lv.Entries.at(ws, u, two, 0n), Da.Args.at(u, fp, kl, kh, S.Bytes(g), gh)))))

# the word j of the buffer i is none that Late reads or writes here
def Other(+two: Nat, +l: Nat, +id: Nat, +ba: Nat, +fp: Nat, +g: Nat, +f: U32, +i: U32, +j: U32) -> Data:
  +o = {X.Ent{Ar.Num{0}, 0} : X.Ent}
  R.Miss(X.Words([o, o, o, o, o, o, o, o], f, Ar.Num{0}, Ar.Num{0}, Ar.Num{0}, 0, Ar.Num{0}, Ar.Num{0}, Ar.Num{0}, Ar.Num{0}), X.Areas(Ln.Halves(two), id, ba, fp, g), Ln.Start(l, two), i, j)

# STATEMENT. The lane has f entries now. i and j: any other word
def Late.law() -> Type:
  LAW

# STATEMENT. Without a late entry the memory is the very same
def Late.none.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+fc: U32 -> @+ready: U32 -> @+v: Mm.Buffers -> @+ws: Lv.Ones() -> L.Yes(Nat.is_eq(List.length(&2, Lv.One, ws), 8n)) -> X.None.late(Shape(ws), 8n, fc, ready, 0) -> Sw.Small(two) -> Ar.Areas.fine(X.Areas.none(Ln.Halves(two))) ->
    L.Room(vs) -> L.Has.all(V.Un(X.Facts.none(Ln.Start(l, two), fc, ready), X.Areas.none(Ln.Halves(two))), vs) -> S.View.of(bs, l, two, v) -> Lv.Entries.at(ws, v, two, 0n) ->
      {Me.Code.run(G.Group.slice(G.Late()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(X.Start(), X.Areas.none(Ln.Halves(two))), vs), bs}} : Maybe<&2, Me.St>}

# Their proofs
# ------------

# a run has one end
def Kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32) -> Data:
  Gc.And({Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>})

def Bs.of(+bs: Mm.Buffers, m: Maybe<&2, Me.St>) -> Mm.Buffers:
  match m:
    case Some{Me.St{_, cs}}:
      cs
    case None{}:
      bs

def kept.of(z: R.State, +m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: Ar.Areas(), +s: U32, +j: U32, +cs: Mm.Buffers, e: {m == Some{Me.St{L.Puts(V.Un(R.State.us(z), rs), vs), cs}} : Maybe<&2, Me.St>}, q: R.Ends(m, z, vs, fs, bs, rs, s, 0, j)) -> Kept(bs, cs, j):
  match z e q:
    case R.State{+us, _} e Tuple{+ds, (run, (_, (_, k)))}:
      +ws = L.Puts(V.Un(us, rs), vs)
      %Equal.cong(Maybe<&2, Me.St>, Mm.Buffers, z => Bs.of(bs, z), Some{Me.St{ws, ds}}, Some{Me.St{ws, cs}}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, run), e)) : Kept(bs, _, j)
      k

def open(z: R.State, +m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: Ar.Areas(), +s: U32, +i: U32, +j: U32, q: R.Ends(m, z, vs, fs, bs, rs, s, i, j)) ->
  Hp.Ex(Mm.Buffers, cs => Gc.And({m == Some{Me.St{L.Puts(V.Un(R.State.us(z), rs), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(R.State.ps(z), rs, s, cs), {Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}))):
  match z q:
    case R.State{_, _} Tuple{+cs, (run, ((_, (_, (_, al))), (_, (k, _))))}:
      (cs, (run, (al, k)))

''']
w=out.append
N=8
RS='X.Areas(Ln.Halves(two), id, ba, fp, g)';ST='Ln.Start(l, two)'
RID='U32.add(S.Bytes(id), 0)'
def lst(n,f,more=False,bind=False):
  p='+' if bind else ''
  t=(p+'more') if more else 'Nil{}'
  for i in range(n-1,-1,-1):
    t=('Con{Lv.One{%s, %s, %s, %s}, '%((p+f'l{i}',p+f'h{i}',p+f'r{i}',p+f'p{i}') if i!=f else ('S.Bytes(g)','gh','S.Bytes(id)','2')))+t+'}'
  return t
EB=lambda f:', '.join(f'+l{i}: U32, +h{i}: U32, +r{i}: U32, +p{i}: U32' for i in range(8) if i!=f)
EA=lambda f:', '.join(f'l{i}, h{i}, r{i}, p{i}' for i in range(8) if i!=f)
ents=lambda f:'['+', '.join('X.Ent{Ar.Ptr{2n, 0}, 2}' if i==f else f'X.Ent{{Ar.Num{{r{i}}}, p{i}}}' for i in range(8))+']'
r=lambda i,f:'S.Bytes(id)' if i==f else f'r{i}'
p=lambda i,f:'2' if i==f else f'p{i}'
words=lambda f,a:f'X.Words({ents(f)}, {f}, Ar.Num{{gh}}, Ar.Num{{kl}}, Ar.Num{{kh}}, hd, {a})'
NEW='Ar.Num{kl}, Ar.Num{kh}, Ar.Ptr{5n, 0}, Ar.Num{gh}'
OLD='Ar.Num{xa}, Ar.Num{xb}, Ar.Num{xc}, Ar.Num{xd}'
RUN='Me.Code.run(G.Group.slice(G.Late()), n, 0, 0, vs, bs)'
SETS=lambda f:f'X.Sets({f}, Ar.Num{{kl}}, Ar.Num{{kh}}, Ar.Num{{gh}}, hd)'
RES=lambda ws,f:f'Hp.Ex(Mm.Buffers, cs => Gc.And({{{RUN} == Some{{Me.St{{L.Puts(V.Un({SETS(f)}, {RS}), vs), cs}}}} : Maybe<&2, Me.St>}}, Gc.And(Went(cs, two, l, fp, g, kl, kh, gh, e, {ws}), {{Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}})))'
def prem(ws,f,names=True,head=False):
  P_=[('sm','Sw.Small(two)'),('fi',f'Ar.Areas.fine({RS})'),('r','L.Room(vs)'),('ha',f'L.Has.all(V.Un(X.Facts({ST}, fc, ready, own), {RS}), vs)'),('vw','S.View.of(bs, l, two, v)'),
   ('lf','Li.Le(Nat.add(Nat.double(fp), 4n), Sl.Slice.size(two))'),('ep','S.Link.is(v, two, G.At.epoch(), e)'),('mr','S.Control.is(v, G.Reg.base(), U32.add(S.Bytes(ba), 7680))'),
   ('va','Gc.And(S.Note.is(bs, id, 4, kl), S.Note.is(bs, id, 5, kh))'),('hg','S.Note.is(bs, g, 0, hd)'),('fr',f'Lv.Two.at(bs, Nat.add(1n+{f}, ba), S.Bytes(g), gh)'),
   ('fm','Hp.Ex(U32, x => Hp.Ex(U32, y => Hp.Ex(U32, z => Hp.Ex(U32, w => Da.Args.at(v, fp, x, y, z, w)))))'),('es',f'Lv.Entries.at({ws}, v, two, 0n)'),('mi',f'Other(two, l, id, ba, fp, g, {"U32.from_nat(f)" if f=="f" else f[:-1]}, i, j)')]
  return P_
VB='+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +id: Nat, +ba: Nat, +fp: Nat, +g: Nat, +kl: U32, +kh: U32, +gh: U32, +hd: U32, +e: U32, +fc: U32, +ready: U32, +own: U32, +i: U32, +j: U32, +v: Mm.Buffers'
VA='vs, bs, two, l, n, id, ba, fp, g, kl, kh, gh, hd, e, fc, ready, own, i, j, v'
VN=VA.split(', ')
def tup(xs): return xs[0] if len(xs)==1 else f'({xs[0]}, {tup(xs[1:])})'
def ptup(xs): return 'Tuple{%s, %s}'%(xs[0],tup(xs[1:]))
def nones(f,names=True): return [(f'n{i}',f'{{X.Is.late(X.Ent{{Ar.Num{{r{i}}}, p{i}}}, fc, ready, {i}) == False{{}} : Bool}}') for i in range(f)]+[('hf',f'{{X.Is.late(X.Ent{{Ar.Ptr{{2n, 0}}, 2}}, fc, ready, {f}) == True{{}} : Bool}}')]
for f in range(8):
  B=VB+', '+EB(f);A=VA+', '+EA(f)
  WS=lst(8,f)
  # done
  find=lambda r_,q,val:f'V.find({words(f,NEW)}, {r_}, {q}, {val}, {RS}, {ST}, cs, al, {{==}})'
  def lk(i,q,x):
    v_=lambda y:f'Ln.link([V.Cell{{1n, {q}, Ar.Num{{{y}}}}}], cs, two, l, Ln.Halves(two), u, {q}n, {y}, Ln.halves(two), sm, vw, {{==}}, ({find("1n",q,"Ar.Ptr{2n, 0}" if y==RID else f"Ar.Num{{{y}}}")}, Unit{{}}), {{==}})'
    if x=='S.Bytes(id)': return f'(%Lv.bare(S.Bytes(id)) : S.Link.is(u, two, {q}, _); {v_(RID)})'
    return v_(x)
  ent='Unit{}'
  for i in range(7,-1,-1): ent=f'(({lk(i,64+2*i,r(i,f))}, {lk(i,65+2*i,p(i,f))}), {ent})'
  ab=lambda q,x,val:f'Da.arg.back(cs, {RS}, two, l, fp, 4n, u, {q}n, {x}, sm, vw, {find("4n",q,val)}, {{==}}, {{==}}, {{==}}, lf)'
  a47=f'Ar.Addr({RS}, {ST}, 1n, 47)'
  epo=f'Ln.link([V.Cell{{1n, 47, Ar.Num{{e}}}}], cs, two, l, Ln.Halves(two), u, 47n, e, Ln.halves(two), sm, vw, {{==}}, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, {a47}), Me.Read(bs, 0, {a47}), Some{{e}}, kr, K.p2.fst({{Me.Read(bs, 0, {a47}) == Some{{e}} : Maybe<&2, U32>}}, {{Ar.Has({RS}, 1n, 47) == True{{}} : Bool}}, he)), {{==}}), Unit{{}}), {{==}})'
  w(f'''def done.n{f}({B}, +cs: Mm.Buffers, +sm: Sw.Small(two), +lf: Li.Le(Nat.add(Nat.double(fp), 4n), Sl.Slice.size(two)), +he: V.Holds(1n, 47, e, {RS}, {ST}, bs), +kr: {{Me.Read(cs, 0, {a47}) == Me.Read(bs, 0, {a47}) : Maybe<&2, U32>}}, +al: V.All({words(f,NEW)}, {RS}, {ST}, cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) ->
    Went(cs, two, l, fp, g, kl, kh, gh, e, {WS}):
  match s:
    case (+u, +vw):
      (u, (vw, ({epo},
        ({ent},
          ({ab(0,"kl","Ar.Num{kl}")}, ({ab(1,"kh","Ar.Num{kh}")}, ((%Lv.bare(S.Bytes(g)) : S.Control.is(u, Gr.U(Nat.add(Nat.double(fp), 2n)), _); {ab(2,"U32.add(S.Bytes(g), 0)","Ar.Ptr{5n, 0}")}), {ab(3,"gh","Ar.Num{gh}")})))))))

''')
  Z=f'R.State{{{SETS(f)}, {words(f,NEW)}}}'
  ENDS=lambda i,j:f'R.Ends({RUN}, {Z}, vs, X.Facts({ST}, fc, ready, own), bs, {RS}, {ST}, {i}, {j})'
  w(f'''def both.n{f}({B}, +cs: Mm.Buffers, +sm: Sw.Small(two), +lf: Li.Le(Nat.add(Nat.double(fp), 4n), Sl.Slice.size(two)), +he: V.Holds(1n, 47, e, {RS}, {ST}, bs), +vw: S.View.of(bs, l, two, v), +al: V.All({words(f,NEW)}, {RS}, {ST}, cs), k: Kept(bs, cs, {a47})) ->
    Went(cs, two, l, fp, g, kl, kh, gh, e, {WS}):
  match k:
    case Tuple{{+kr, +ks}}:
      done.n{f}({A}, cs, sm, lf, he, kr, al, Sw.view.move(l, two, v, bs, cs, sm, vw, ks))

def ended.n{f}({B}, +sm: Sw.Small(two), +lf: Li.Le(Nat.add(Nat.double(fp), 4n), Sl.Slice.size(two)), +he: V.Holds(1n, 47, e, {RS}, {ST}, bs), +vw: S.View.of(bs, l, two, v), +e47: {ENDS(0,a47)},
    q: Hp.Ex(Mm.Buffers, cs => Gc.And({{{RUN} == Some{{Me.St{{L.Puts(V.Un({SETS(f)}, {RS}), vs), cs}}}} : Maybe<&2, Me.St>}}, Gc.And(V.All({words(f,NEW)}, {RS}, {ST}, cs), {{Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}})))) -> {RES(WS,f)}:
  match q:
    case (+cs, (+run, (+al, +kj))):
      (cs, (run, (both.n{f}({A}, cs, sm, lf, he, vw, al, kept.of({Z}, {RUN}, vs, X.Facts({ST}, fc, ready, own), bs, {RS}, {ST}, {a47}, cs, run, e47)), kj)))

''')
  # the run
  hold=[f'(Sc.read.zero(v, bs, {ST}, Sl.Slice.size(two), 54, U32.add(S.Bytes(ba), 7680), Ln.fits(two, sm), vw, mr), {{==}})']
  nt=lambda r_,a,k,j,x,h:f'Lv.note(bs, {RS}, {ST}, {r_}n, {a}, {k}n, {j}n, {x}, {h}, {{==}}, {{==}}, {{==}})'
  hold+=[nt(2,'id',0,4,'kl','v4'),nt(2,'id',0,5,'kh','v5')]
  hold+=[f'Da.arg(bs, {RS}, two, l, fp, 4n, v, {q}n, {x}, sm, vw, {h}, {{==}}, {{==}}, {{==}})' for q,x,h in((0,'xa','fa'),(1,'xb','fb'),(2,'xc','fc0'),(3,'xd','fd'))]
  hold+=[nt(5,'g',0,0,'hd','hg')]
  for i in range(8):
    x=r(i,f);h=f'c{i}'
    if i==f: x=RID;h=f'(%Equal.sym(U32, {RID}, S.Bytes(id), Lv.bare(S.Bytes(id))) : S.Link.is(v, two, {64+2*i}, _); c{i})'
    hold+=[f'Ln.holds(bs, two, l, Ln.Halves(two), v, {64+2*i}n, {x}, Ln.halves(two), sm, vw, {h}, {{==}})',f'Ln.holds(bs, two, l, Ln.Halves(two), v, {65+2*i}n, {p(i,f)}, Ln.halves(two), sm, vw, d{i}, {{==}})']
  hold+=[nt(3,'ba',f+1,0,'U32.add(S.Bytes(g), 0)',f'(%Equal.sym(U32, U32.add(S.Bytes(g), 0), S.Bytes(g), Lv.bare(S.Bytes(g))) : S.Note.is(bs, Nat.add({f+1}n, ba), 0, _); ga)'),nt(3,'ba',f+1,1,'gh','gb')]
  PR=prem(WS,f'{f}n')
  NN=nones(f)
  sig=', '.join(('' if n_ in('va','fr','fm','es') else '+')+f'{n_}: {t}' for n_,t in PR+NN)
  epat='_'
  for i in range(7,-1,-1): epat=f'((+c{i}, +d{i}), {epat})'
  epat='Tuple{(+c0, +d0), '+epat[len('((+c0, +d0), '):-1]+'}'
  call=lambda i,j,mi:f'La.lates()(vs)(bs)({RS})({ST})(n)(Ln.Halves(two))(id)(ba)(fp)(g)({ents(f)})({f}n)(fc)(ready)(own)(Ar.Num{{gh}})(hd)(Ar.Num{{kl}})(Ar.Num{{kh}})(Ar.Num{{xa}})(Ar.Num{{xb}})(Ar.Num{{xc}})(Ar.Num{{xd}})({i})({j})({{==}})({{==}})({tup([f"n{q}" for q in range(f)]+["Unit{}"])})(hf)({{==}})(fi)(r)(ha)(al)({mi})'
  w(f'''def late.n{f}({B}, {sig}) -> {RES(WS,f)}:
  match va fr fm es:
    case Tuple{{+v4, +v5}} Tuple{{+ga, +gb}} Tuple{{+xa, (+xb, (+xc, (+xd, (+fa, (+fb, (+fc0, +fd))))))}} {epat}:
      +al = {{{tup(hold+["Unit{}"])} : V.All({words(f,OLD)}, {RS}, {ST}, bs)}}
      ended.n{f}({A}, sm, lf, Ln.holds(bs, two, l, Ln.Halves(two), v, 47n, e, Ln.halves(two), sm, vw, ep, {{==}}), vw, {call(0,a47,f"Ln.misses({words(f,OLD)}, 47, {RS}, {ST}, fi, {{==}}, {{==}}, {{==}})")},
        open({Z}, {RUN}, vs, X.Facts({ST}, fc, ready, own), bs, {RS}, {ST}, i, j, {call("i","j","mi")}))

''')
# any list
me='X.Ent{Ar.Num{S.Bytes(id)}, 2}'
ONE='Lv.One{S.Bytes(g), gh, S.Bytes(id), 2}'
for f in range(8):
  full=lst(8,None);o=f'Lv.One{{l{f}, h{f}, r{f}, p{f}}}'
  PR=prem(full,f'{f}n')
  hole=full.replace(o,'_');assert hole!=full
  pat='_'
  for i in range(f-1,-1,-1): pat=f'(+n{i}, {pat})'
  if f: pat='Tuple{+n0, '+pat[len('(+n0, '):-1]+'}'
  sig=', '.join(('' if n_ in('va','fr','fm') else '+')+f'{n_}: {t}' for n_,t in PR)
  w(f'''def list.n{f}({VB}, {EB(None)}, {sig}, +h: {{Some{{{o}}} == Some{{{ONE}}} : Maybe<&2, Lv.One>}}, hn: X.None.late(Shape({full}), {f}n, fc, ready, 0), +hf: {{X.Is.late({me}, fc, ready, {f}) == True{{}} : Bool}}) -> {RES(full,f)}:
  match hn:
    case {pat}:
      +eq = {{K.some.inj(Lv.One, {o}, {ONE}, h) : {{{o} == {ONE} : Lv.One}}}}
      %Equal.sym(Lv.One, {o}, {ONE}, eq) : {RES(hole,f)}
      late.n{f}({VA}, {EA(f)}, sm, fi, r, ha, vw, lf, ep, mr, va, hg, fr, fm, (%eq : Lv.Entries.at({hole}, v, two, 0n); es), mi, {"".join(f"n{i}, " for i in range(f))}hf)

''')
full=lst(8,None)
FP=lambda ws:', '.join(('' if n_ in('va','fr','fm','es') else '+')+f'{n_}: {t}' for n_,t in prem(ws,'f'))
names=', '.join(n_ for n_,_ in prem('','f'))
w(f'def lists(f: Nat, {VB}, {EB(None)}, '+', '.join(('' if n_ in('va','fr','fm','mi') else '+')+f'{n_}: {t}' for n_,t in prem(full,'f'))+f', +h: {{At({full}, f) == Some{{{ONE}}} : Maybe<&2, Lv.One>}}, hn: X.None.late(Shape({full}), f, fc, ready, 0), hf: {{X.Is.late({me}, fc, ready, U32.from_nat(f)) == True{{}} : Bool}}) -> {RES(full,"U32.from_nat(f)")}:\n  match f fr mi h hn hf:\n')
for f in range(8): w(f'    case {f}n fr mi h hn hf:\n      list.n{f}({VA}, {EA(None)}, {names}, h, hn, hf)\n')
w(f'    case 8n+(+q) fr mi h hn hf:\n      K.none.some(Lv.One, {RES(full,"U32.from_nat(8n+q)")}, {ONE}, h)\n\n')
w(f'def late.of(ws: Lv.Ones(), +f: Nat, {VB}, {FP("ws").replace("es: Lv","+es: Lv")}, ho: L.Yes(Nat.is_eq(List.length(&2, Lv.One, ws), 8n)), +h: {{At(ws, f) == Some{{{ONE}}} : Maybe<&2, Lv.One>}}, hn: X.None.late(Shape(ws), f, fc, ready, 0), +hf: {{X.Is.late({me}, fc, ready, U32.from_nat(f)) == True{{}} : Bool}}) -> {RES("ws","U32.from_nat(f)")}:\n  match ws es ho h hn:\n')
for n in list(range(8))+[9,8]:
  w(f'    case {lst(n,None,n==9,True)} es ho h hn:\n      '+(f'lists(f, {VA}, {EA(None)}, {names}, h, hn, hf)' if n==8 else f'K.ff({RES(lst(n,None,n==9),"U32.from_nat(f)")}, ho)')+'\n')
def curry(b): return ''.join(f'@{x} -> ' for x in b.split(', +vs')[0:1]) 
import re
binders=[x.strip() for x in re.split(r', (?=\+)',VB)]
LAW=' -> '.join('@'+b for b in binders)+' -> @+ws: Lv.Ones() -> @+f: Nat -> L.Yes(Nat.is_eq(List.length(&2, Lv.One, ws), 8n)) -> {At(ws, f) == Some{'+ONE+'} : Maybe<&2, Lv.One>} -> X.None.late(Shape(ws), f, fc, ready, 0) -> {X.Is.late('+me+', fc, ready, U32.from_nat(f)) == True{} : Bool} ->\n    '+' -> '.join(t for _,t in prem('ws','f'))+' ->\n      '+RES('ws','U32.from_nat(f)')
w('\ndef late() -> Late.law():\n  '+' => '.join('+'+x for x in VN)+' => +ws => +f => +ho => +h => +hn => +hf => '+' => '.join('+'+x for x in names.split(', '))+f' =>\n    late.of(ws, f, {VA}, {names}, ho, h, hn, hf)\n')
# none
NB='+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +fc: U32, +ready: U32, +v: Mm.Buffers'
NG='{Me.Code.run(G.Group.slice(G.Late()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(X.Start(), X.Areas.none(Ln.Halves(two))), vs), bs}} : Maybe<&2, Me.St>}'
NP=lambda ws:f'+hn: X.None.late(Shape({ws}), 8n, fc, ready, 0), +sm: Sw.Small(two), +fi: Ar.Areas.fine(X.Areas.none(Ln.Halves(two))), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts.none({ST}, fc, ready), X.Areas.none(Ln.Halves(two))), vs), +vw: S.View.of(bs, l, two, v), es: Lv.Entries.at({ws}, v, two, 0n)'
hs=[]
for i in range(8): hs+=[f'Ln.holds(bs, two, l, Ln.Halves(two), v, {64+2*i}n, r{i}, Ln.halves(two), sm, vw, c{i}, {{==}})',f'Ln.holds(bs, two, l, Ln.Halves(two), v, {65+2*i}n, p{i}, Ln.halves(two), sm, vw, d{i}, {{==}})']
w(f'\ndef none.of(ws: Lv.Ones(), {NB}, ho: L.Yes(Nat.is_eq(List.length(&2, Lv.One, ws), 8n)), {NP("ws")}) -> {NG}:\n  match ws ho hn es:\n')
for n in list(range(8))+[9,8]:
  w(f'    case {lst(n,None,n==9,True)} ho +hn {epat if n==8 else "es"}:\n      '+(f'La.nones()(vs)(bs)(Ln.Halves(two))({ST})(n)(Shape({full}))(fc)(ready)({{==}})(hn)(fi)(r)(ha)({tup(hs+["Unit{}"])})' if n==8 else f'K.ff({NG[0:0]}({NG}), ho)')+'\n')
w('\ndef late.none() -> Late.none.law():\n  +vs => +bs => +two => +l => +n => +fc => +ready => +v => +ws => +ho => +hn => +sm => +fi => +r => +ha => +vw => +es => none.of(ws, vs, bs, two, l, n, fc, ready, v, ho, hn, sm, fi, r, ha, vw, es)\n')
open(P+'lanes_late.bend','w').write(''.join(out).replace('  LAW\n','  '+LAW+'\n'))
