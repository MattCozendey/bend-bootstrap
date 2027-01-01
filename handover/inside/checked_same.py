# makes src/Compiler/Native/proofs/checked_same.bend. Run it from the root of the repo: python3 handover/inside/checked_same.py
import re
CK=open('src/Compiler/Native/proofs/checked.bend').read(); LG=open('src/Compiler/Native/proofs/leg.bend').read(); IM=open('src/Compiler/Native/impl.bend').read()
W='Maybe<&2, Nt.Wd>'; WS='Maybe<&2, List<&2, Nt.Wd>>'
wd=[(m[1],m[2].count(':')) for m in re.finditer(r'(?m)^  (Wd\.\w+)\{(.*)\}$',IM[IM.index('type Wd is'):IM.index('def Wd.is_data')])]
o=['''# A checked run that has a result is the run
# ==========================================
#
# For each rule o of ./checked.bend: a run of it is wrong, or it is the run of ../impl.bend (FACT ins). The same for the run up to its first jump, of ./leg.bend (Run, FACT leg). Made by handover/inside/checked_same.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./leg.bend as Leg
import ./checked.bend as Ck
import ./same_res.bend as Sm
import ../../Runtime/proofs/bulk_mark.bend as Bm

def Either2(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

# x is no value, or it is y
def Un(-A: Data, +x: Maybe<&2, A>, +y: Maybe<&2, A>) -> Data:
  Either2({x == None{} : Maybe<&2, A>}, {x == y : Maybe<&2, A>})

# r is wrong, or it is p
# r does not come to an end: it is wrong, or it takes more steps
def Bad(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      False{}
    case Nt.Res.trap{}:
      False{}
    case Nt.Res.wrong{}:
      True{}
    case Nt.Res.more{}:
      True{}

def Sub(+r: Nt.Res, +p: Nt.Res) -> Data:
  Either2({Bad(r) == True{} : Bool}, {r == p : Nt.Res})

def Mub(+r: Nt.Made, +p: Nt.Made) -> Data:
  Either2({r == Nt.Made.wrong{} : Nt.Made}, {r == p : Nt.Made})

def chain(-A: Data, -B: Data, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -F: Maybe<&2, A> -> Maybe<&2, B>, -G: Maybe<&2, A> -> Maybe<&2, B>, h: Un(A, x, y), z: {F(None{}) == None{} : Maybe<&2, B>}, k: Un(B, F(x), G(x))) -> Un(B, F(x), G(y)):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Maybe<&2, A>, x, None{}, e) : {F(_) == None{} : Maybe<&2, B>}; z)}
    case Inr{e}:
      %e : Un(B, F(x), G(_))
      k

def rchain(-A: Data, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -F: Maybe<&2, A> -> Nt.Res, -G: Maybe<&2, A> -> Nt.Res, h: Un(A, x, y), z: {Bad(F(None{})) == True{} : Bool}, k: Sub(F(x), G(x))) -> Sub(F(x), G(y)):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Maybe<&2, A>, x, None{}, e) : {Bad(F(_)) == True{} : Bool}; z)}
    case Inr{e}:
      %e : Sub(F(x), G(_))
      k

def pick(-A: Data, b: Bool, -x: Maybe<&2, A>) -> Un(A, Bool.pick(Maybe<&2, A>, b, x, None{}), x):
  match b:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

def both(-A: Data, -B: Data, -C: Data, -x: Maybe<&2, A>, -x2: Maybe<&2, A>, -y: Maybe<&2, B>, -y2: Maybe<&2, B>, -H: Maybe<&2, A> -> Maybe<&2, B> -> Maybe<&2, C>, hx: Un(A, x, x2), hy: Un(B, y, y2), z1: {H(None{}, y) == None{} : Maybe<&2, C>}, z2: {H(x, None{}) == None{} : Maybe<&2, C>}) -> Un(C, H(x, y), H(x2, y2)):
  chain(A, C, x, x2, a => H(a, y), a => H(a, y2), hx, z1, chain(B, C, y, y2, b => H(x, b), b => H(x, b), hy, z2, Inr{{==}}))

# Expressions
# -----------

def load(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Un(Nt.Wd, Ck.Mem.load(o, m, pages, w, i), Nt.Mem.load(m, pages, w, i)):
  pick(Nt.Wd, Ck.Ok(o, Ck.Adr(w, i)), Nt.Mem.load(m, pages, w, i))

def byte(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, p: Nt.Place) -> Un(Nt.Wd, Ck.Mem.byte(o, m, pages, p), Nt.Mem.byte(m, pages, p)):
  match p:
    case Nt.Place{+a, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Mem.load(o, m, pages, Nt.Wd.adr{a}, 0n), Nt.Mem.load(m, pages, Nt.Wd.adr{a}, 0n), w => Nt.Raw.get(w, i), w => Nt.Raw.get(w, i), load(o, m, pages, Nt.Wd.adr{a}, 0n), {==}, Inr{{==}})

def load.of(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Un(Nt.Wd, Ck.Exp.load.run(o, m, pages, w, i), Nt.Exp.load.run(m, pages, w, i)):
  match w:
    case Some{+x}:
      load(o, m, pages, x, i)
    case None{}:
      Inl{{==}}
''']
def pats(k): return '{'+', '.join(['_']*k)+'}'
o.append('def field.if(+o: Ck.Rule, ok: Bool, +m: Ck.Words(), +pages: Nat, w: Nt.Wd, +i: Nat) -> Un(Nt.Wd, Ck.Exp.field.if(o, ok, m, pages, w, i), Nt.Exp.field.if(ok, m, pages, w, i)):\n  match ok w:\n    case False{} _:\n      Inl{{==}}\n    case True{} Nt.Wd.ptr{+t, +d, +a, +u}:\n      load(o, m, pages, Nt.Wd.ptr{t, d, a, u}, i)\n'
 +''.join(f'    case True{{}} Nt.{c}{pats(k)}:\n      Inr{{{{==}}}}\n' for c,k in wd if c!='Wd.ptr'))
o.append('''def field.of(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, +k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Un(Nt.Wd, Ck.Exp.field.run(o, m, pages, k, w, i), Nt.Exp.field.run(m, pages, k, w, i)):
  match w:
    case Some{+x}:
      field.if(o, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i)
    case None{}:
      Inl{{==}}
''')
o.append('def byte.at(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, +b: Nat, y: Nt.Wd) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, Some{Nt.Wd.adr{b}}, Some{y}), Nt.Exp.byte.run(m, pages, Some{Nt.Wd.adr{b}}, Some{y})):\n  match y:\n    case Nt.Wd.num{+n}:\n      byte(o, m, pages, Nt.Place.of(n, b))\n'
 +''.join(f'    case Nt.{c}{pats(k)}:\n      Inl{{{{==}}}}\n' for c,k in wd if c!='Wd.num'))
o.append('def byte.in(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Nt.Wd, +y: Nt.Wd) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, Some{x}, Some{y}), Nt.Exp.byte.run(m, pages, Some{x}, Some{y})):\n  match x:\n    case Nt.Wd.adr{+b}:\n      byte.at(o, m, pages, b, y)\n'
 +''.join(f'    case Nt.{c}{pats(k)}:\n      Inl{{{{==}}}}\n' for c,k in wd if c!='Wd.adr'))
none2=[]
for n,H,B,C in [('op','Nt.Exp.op.run(o, X, Y)','Nt.Wd','Nt.Wd'),('test','Nt.Exp.test.run(o, X, Y)','Nt.Wd','Bool'),('cons','Nt.Wds.cons(X, Y)','List<&2, Nt.Wd>','List<&2, Nt.Wd>'),('place','Nt.Wd.place(X, Y)','Nt.Wd','Nt.Place')]:
    op={'op':'+o: Nt.Op, ','test':'+o: Nt.Test, '}.get(n,''); oa='o, ' if op else ''
    sub=lambda x,y:H.replace('X',x).replace('Y',y)
    if n=='place': 
        o.append('def place.snd.at(x: Nt.Wd) -> {Nt.Wd.place(Some{x}, None{}) == None{} : Maybe<&2, Nt.Place>}:\n  match x:\n'+''.join(f'    case Nt.{c}{pats(k)}:\n      {{==}}\n' for c,k in wd))
    o.append(f'''def {n}.snd({op}x: {W}) -> {{{sub('x','None{}')} == None{{}} : Maybe<&2, {C}>}}:
  match x:
    case Some{{{'+a' if n=='place' else '_'}}}:
      {'place.snd.at(a)' if n=='place' else '{==}'}
    case None{{}}:
      {{==}}

def {n}.fst({op}y: Maybe<&2, {B}>) -> {{{sub('None{}','y')} == None{{}} : Maybe<&2, {C}>}}:
  match y:
    case Some{{_}}:
      {{==}}
    case None{{}}:
      {{==}}

def {n}.un({op}+x: {W}, -x2: {W}, +y: Maybe<&2, {B}>, -y2: Maybe<&2, {B}>, hx: Un(Nt.Wd, x, x2), hy: Un({B}, y, y2)) -> Un({C}, {sub('x','y')}, {sub('x2','y2')}):
  both(Nt.Wd, {B}, {C}, x, x2, y, y2, a => b => {sub('a','b')}, hx, hy, {n}.fst({oa}y), {n}.snd({oa}x))
''')
o.append('''def byte.of(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>, y: Maybe<&2, Nt.Wd>) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, x, y), Nt.Exp.byte.run(m, pages, x, y)):
  match x y:
    case Some{+a} Some{+b}:
      byte.in(o, m, pages, a, b)
    case Some{+a} None{}:
      byte.snd(o, m, pages, Some{a}, Nt.Exp.byte.run(m, pages, Some{a}, None{}))
    case None{} _:
      byte.fst(o, m, pages, y, Nt.Exp.byte.run(m, pages, None{}, y))
''')
o[-1]='''def byte.none.at(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Nt.Wd) -> {Ck.Exp.byte.run(o, m, pages, Some{x}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
'''+''.join(f'    case Nt.{c}{pats(k)}:\n      {{==}}\n' for c,k in wd)+'''
def byte.none(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>) -> {Ck.Exp.byte.run(o, m, pages, x, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Some{+a}:
      byte.none.at(o, m, pages, a)
    case None{}:
      {==}

def byte.first(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, y: Maybe<&2, Nt.Wd>) -> {Ck.Exp.byte.run(o, m, pages, None{}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def byte.of(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>, y: Maybe<&2, Nt.Wd>) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, x, y), Nt.Exp.byte.run(m, pages, x, y)):
  match x y:
    case Some{+a} Some{+b}:
      byte.in(o, m, pages, a, b)
    case Some{+a} None{}:
      Inl{byte.none.at(o, m, pages, a)}
    case None{} +b:
      Inl{byte.first(o, m, pages, b)}

def byte.un(+o: Ck.Rule, +m: Ck.Words(), +pages: Nat, +x: Maybe<&2, Nt.Wd>, -x2: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, -y2: Maybe<&2, Nt.Wd>, hx: Un(Nt.Wd, x, x2), hy: Un(Nt.Wd, y, y2)) -> Un(Nt.Wd, Ck.Exp.byte.run(o, m, pages, x, y), Nt.Exp.byte.run(m, pages, x2, y2)):
  chain(Nt.Wd, Nt.Wd, x, x2, a => Ck.Exp.byte.run(o, m, pages, a, y), a => Nt.Exp.byte.run(m, pages, a, y2), hx, byte.first(o, m, pages, y),
    chain(Nt.Wd, Nt.Wd, y, y2, b => Ck.Exp.byte.run(o, m, pages, x, b), b => Nt.Exp.byte.run(m, pages, x, b), hy, byte.none(o, m, pages, x), byte.of(o, m, pages, x, y)))

def if.same(t: Maybe<&2, Bool>, -a: Maybe<&2, Nt.Wd>, -a2: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -b2: Maybe<&2, Nt.Wd>, ha: Un(Nt.Wd, a, a2), hb: Un(Nt.Wd, b, b2)) -> Un(Nt.Wd, Nt.Exp.if.run(t, a, b), Nt.Exp.if.run(t, a2, b2)):
  match t:
    case Some{True{}}:
      ha
    case Some{False{}}:
      hb
    case None{}:
      Inl{{==}}

# FACT
def exp(+o: Ck.Rule, e: Nt.Exp, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat) -> Un(Nt.Wd, Ck.Exp.run(o, e, ls, m, gs, pages), Nt.Exp.run(e, ls, m, gs, pages)):
  match e:
    case Nt.Exp.loc{_}:
      Inr{{==}}
    case Nt.Exp.imm{_}:
      Inr{{==}}
    case Nt.Exp.reg{_}:
      Inr{{==}}
    case Nt.Exp.load{+x, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), w => Ck.Exp.load.run(o, m, pages, w, i), w => Nt.Exp.load.run(m, pages, w, i), exp(o, x, ls, m, gs, pages), {==}, load.of(o, m, pages, Ck.Exp.run(o, x, ls, m, gs, pages), i))
    case Nt.Exp.field{+k, +x, +i}:
      chain(Nt.Wd, Nt.Wd, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), w => Ck.Exp.field.run(o, m, pages, k, w, i), w => Nt.Exp.field.run(m, pages, k, w, i), exp(o, x, ls, m, gs, pages), {==}, field.of(o, m, pages, k, Ck.Exp.run(o, x, ls, m, gs, pages), i))
    case Nt.Exp.byte{+x, +y}:
      byte.un(o, m, pages, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(o, x, ls, m, gs, pages), exp(o, y, ls, m, gs, pages))
    case Nt.Exp.op{+p, +x, +y}:
      op.un(p, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(o, x, ls, m, gs, pages), exp(o, y, ls, m, gs, pages))
    case Nt.Exp.if{+p, +x, +y, +a, +b}:
      +t = Nt.Exp.test.run(p, Ck.Exp.run(o, x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages))
      chain(Bool, Nt.Wd, t, Nt.Exp.test.run(p, Nt.Exp.run(x, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages)), v => Nt.Exp.if.run(v, Ck.Exp.run(o, a, ls, m, gs, pages), Ck.Exp.run(o, b, ls, m, gs, pages)), v => Nt.Exp.if.run(v, Nt.Exp.run(a, ls, m, gs, pages), Nt.Exp.run(b, ls, m, gs, pages)),
        test.un(p, Ck.Exp.run(o, x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(o, y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp(o, x, ls, m, gs, pages), exp(o, y, ls, m, gs, pages)), {==},
        if.same(t, Ck.Exp.run(o, a, ls, m, gs, pages), Nt.Exp.run(a, ls, m, gs, pages), Ck.Exp.run(o, b, ls, m, gs, pages), Nt.Exp.run(b, ls, m, gs, pages), exp(o, a, ls, m, gs, pages), exp(o, b, ls, m, gs, pages)))

def exps(+o: Ck.Rule, es: List<&2, Nt.Exp>, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat) -> Un(List<&2, Nt.Wd>, Ck.Exp.runs(o, es, ls, m, gs, pages), Nt.Exp.runs(es, ls, m, gs, pages)):
  match es:
    case Nil{}:
      Inr{{==}}
    case Con{+e, +rest}:
      cons.un(Ck.Exp.run(o, e, ls, m, gs, pages), Nt.Exp.run(e, ls, m, gs, pages), Ck.Exp.runs(o, rest, ls, m, gs, pages), Nt.Exp.runs(rest, ls, m, gs, pages), exp(o, e, ls, m, gs, pages), exps(o, rest, ls, m, gs, pages))

# FACT
def s.exp(+o: Ck.Rule, s: Nt.State, +e: Nt.Exp, +ls: Ck.Words()) -> Un(Nt.Wd, Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls)):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exp(o, e, ls, m, gs, pages)

def s.exps(+o: Ck.Rule, s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Ck.Words()) -> Un(List<&2, Nt.Wd>, Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls)):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exps(o, es, ls, m, gs, pages)

def s.test(+o: Ck.Rule, +s: Nt.State, +t: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Ck.Words()) -> Un(Bool, Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls)):
  test.un(t, Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), Ck.State.exp(o, s, y, ls), Nt.State.exp(s, y, ls), s.exp(o, s, x, ls), s.exp(o, s, y, ls))

def s.store(+o: Ck.Rule, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Un(Nt.State, Ck.State.store(o, s, a, w), Nt.State.store(s, a, w)):
  pick(Nt.State, Ck.Put.ok(o, a), Nt.State.store(s, a, w))

def s.put.of(+o: Ck.Rule, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Un(Nt.State, Ck.State.put.of(o, w, s, a), Nt.State.put.of(w, s, a)):
  match w:
    case Some{+x}:
      s.store(o, s, a, x)
    case None{}:
      Inl{{==}}

def s.put(+o: Ck.Rule, +s: Nt.State, p: Nt.Place, +b: Word(8n)) -> Un(Nt.State, Ck.State.put(o, s, p, b), Nt.State.put(s, p, b)):
  match p:
    case Nt.Place{+a, +i}:
      s.put.of(o, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

def cell.if(b: Bool, -x: Nt.Made) -> Mub(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), x):
  match b:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

def s.cell(+o: Ck.Rule, +s: Nt.State, +t: Nt.Cell, +ws: Ck.Words()) -> Mub(Ck.State.cell(o, s, t, ws), Nt.State.cell(s, t, ws)):
  cell.if(Ck.Cell.ok(o, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(s, t, ws))

def s.flat(+o: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words()) -> Un(Nt.Wd, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, a, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, a, ls))):
  chain(Nt.Wd, Nt.Wd, Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), w => Nt.Flat.get(Nt.State.flat(s), w), w => Nt.Flat.get(Nt.State.flat(s), w), s.exp(o, s, a, ls), {==}, Inr{{==}})

def s.set(+o: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words(), +v: Nt.Wd) -> Un(Nt.State, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), v), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), v), s)):
  chain(Nt.Wd, Nt.State, Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), w => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), w, v), s), w => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), w, v), s), s.exp(o, s, a, ls), {==}, Inr{{==}})

def s.adr(+o: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ck.Words(), +i: Nat) -> Un(Nat, Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i)):
  chain(Nt.Wd, Nat, Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), w => Nt.Wd.plus(w, i), w => Nt.Wd.plus(w, i), s.exp(o, s, a, ls), {==}, Inr{{==}})

# Results
# -------
'''
for n,A in [('word','Nt.Wd'),('words','List<&2, Nt.Wd>'),('state','Nt.State'),('code','Nt.Ins'),('place','Nt.Place'),('adr','Nat')]:
    o.append(f'''def r.{n}.same(x: Maybe<&2, {A}>, -f: {A} -> Nt.Res, -g: {A} -> Nt.Res, k: @+a: {A} -> Sub(f(a), g(a))) -> Sub(Nt.Res.{n}(x, f), Nt.Res.{n}(x, g)):
  match x:
    case Some{{+a}}:
      k(a)
    case None{{}}:
      Inl{{{{==}}}}

def r.{n}(+x: Maybe<&2, {A}>, -y: Maybe<&2, {A}>, h: Un({A}, x, y), -f: {A} -> Nt.Res, -g: {A} -> Nt.Res, k: @+a: {A} -> Sub(f(a), g(a))) -> Sub(Nt.Res.{n}(x, f), Nt.Res.{n}(y, g)):
  rchain({A}, x, y, a => Nt.Res.{n}(a, f), a => Nt.Res.{n}(a, g), h, {{==}}, r.{n}.same(x, f, g, k))
''')
for n,c,A in [('num','num','Nat')]:
    o.append(f'def r.{n}.at(x: Nt.Wd, -f: {A} -> Nt.Res, -g: {A} -> Nt.Res, k: @+a: {A} -> Sub(f(a), g(a))) -> Sub(Nt.Res.{n}(Some{{x}}, f), Nt.Res.{n}(Some{{x}}, g)):\n  match x:\n    case Nt.Wd.{c}{{+a}}:\n      k(a)\n'+''.join(f'    case Nt.{d}{pats(j)}:\n      Inl{{{{==}}}}\n' for d,j in wd if d!='Wd.'+c))
o.append('''def r.byte.word(n: Nat, w: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(Some{Nt.Wd.word{n, w}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, w}}, g)):
  match n w:
'''+''.join(f'    case {i}n _:\n      Inl{{{{==}}}}\n' for i in range(8))+'''    case 8n +b:
      k(b)
    case 9n+_ _:
      Inl{{==}}
''')
o.append('def r.byte.at(x: Nt.Wd, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+a: Word(8n) -> Sub(f(a), g(a))) -> Sub(Nt.Res.byte(Some{x}, f), Nt.Res.byte(Some{x}, g)):\n  match x:\n    case Nt.Wd.word{+n, +w}:\n      r.byte.word(n, w, f, g, k)\n'+''.join(f'    case Nt.{d}{pats(j)}:\n      Inl{{{{==}}}}\n' for d,j in wd if d!='Wd.word'))
for n,A in [('num','Nat'),('byte','Word(8n)')]:
    o.append(f'''def r.{n}.same(x: {W}, -f: {A} -> Nt.Res, -g: {A} -> Nt.Res, k: @+a: {A} -> Sub(f(a), g(a))) -> Sub(Nt.Res.{n}(x, f), Nt.Res.{n}(x, g)):
  match x:
    case Some{{+a}}:
      r.{n}.at(a, f, g, k)
    case None{{}}:
      Inl{{{{==}}}}

def r.{n}(+x: {W}, -y: {W}, h: Un(Nt.Wd, x, y), -f: {A} -> Nt.Res, -g: {A} -> Nt.Res, k: @+a: {A} -> Sub(f(a), g(a))) -> Sub(Nt.Res.{n}(x, f), Nt.Res.{n}(y, g)):
  rchain(Nt.Wd, x, y, a => Nt.Res.{n}(a, f), a => Nt.Res.{n}(a, g), h, {{==}}, r.{n}.same(x, f, g, k))
''')
FF='-f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Sub(f(a, b), g(a, b))'
def needs(N,L): return f'''def {L}.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, {FF}) -> Sub({N}.if(b, w, s, f), {N}.if(b, w, s, g)):
  match b:
    case Some{{True{{}}}}:
      Inr{{{{==}}}}
    case Some{{False{{}}}}:
      k(w, s)
    case None{{}}:
      Inl{{{{==}}}}

'''+res(N,L,f'{L}.if(Nt.Test.run(Nt.Test.none{{}}, w, w), w, s, f, g, k)')
def res(N,L,b): return f'''def {L}.same(r: Nt.Res, {FF}) -> Sub({N}(r, f), {N}(r, g)):
  match r:
    case Nt.Res.ret{{+w, +s}}:
      {b}
    case Nt.Res.trap{{}}:
      Inr{{{{==}}}}
    case Nt.Res.wrong{{}}:
      Inr{{{{==}}}}
    case Nt.Res.more{{}}:
      Inr{{{{==}}}}

def {L}.bad(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {{Bad(r) == True{{}} : Bool}}) -> {{Bad({N}(r, f)) == True{{}} : Bool}}:
  match r:
    case Nt.Res.ret{{+w, +s}}:
      K.ff({{Bad({N}(Nt.Res.ret{{w, s}}, f)) == True{{}} : Bool}}, e)
    case Nt.Res.trap{{}}:
      K.ff({{Bad({N}(Nt.Res.trap{{}}, f)) == True{{}} : Bool}}, e)
    case Nt.Res.wrong{{}}:
      {{==}}
    case Nt.Res.more{{}}:
      {{==}}

def {L}(+r: Nt.Res, -p: Nt.Res, h: Sub(r, p), {FF}) -> Sub({N}(r, f), {N}(p, g)):
  match h:
    case Inl{{e}}:
      Inl{{{L}.bad(r, f, e)}}
    case Inr{{e}}:
      %e : Sub({N}(r, f), {N}(_, g))
      {L}.same(r, f, g, k)
'''
o.append(res('Nt.Res.then','r.then','k(w, s)')); o.append(needs('Nt.Res.need','r.need')); o.append(needs('Leg.need','l.need'))
o.append(f'''def r.made.same(r: Nt.Made, {FF}) -> Sub(Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{{+w, +s}}:
      k(w, s)
    case Nt.Made.wrong{{}}:
      Inl{{{{==}}}}

def r.made(+r: Nt.Made, -p: Nt.Made, h: Mub(r, p), {FF}) -> Sub(Nt.Res.made(r, f), Nt.Res.made(p, g)):
  match h:
    case Inl{{e}}:
      Inl{{(%Equal.sym(Nt.Made, r, Nt.Made.wrong{{}}, e) : {{Bad(Nt.Res.made(_, f)) == True{{}} : Bool}}; {{==}})}}
    case Inr{{e}}:
      %e : Sub(Nt.Res.made(r, f), Nt.Res.made(_, g))
      r.made.same(r, f, g, k)

def r.if.same(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(f(Unit{{}}), f2(Unit{{}})), j: Sub(g(Unit{{}}), g2(Unit{{}}))) -> Sub(Nt.Res.if(b, f, g), Nt.Res.if(b, f2, g2)):
  match b:
    case Some{{True{{}}}}:
      k
    case Some{{False{{}}}}:
      j
    case None{{}}:
      Inl{{{{==}}}}

def r.if(+b: Maybe<&2, Bool>, -b2: Maybe<&2, Bool>, h: Un(Bool, b, b2), -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(f(Unit{{}}), f2(Unit{{}})), j: Sub(g(Unit{{}}), g2(Unit{{}}))) -> Sub(Nt.Res.if(b, f, g), Nt.Res.if(b2, f2, g2)):
  rchain(Bool, b, b2, a => Nt.Res.if(a, f, g), a => Nt.Res.if(a, f2, g2), h, {{==}}, r.if.same(b, f, g, f2, g2, k, j))

def r.fix.same(b: Maybe<&2, Bool>, -w: {W}, -w2: {W}, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, k: Sub(Nt.Res.word(w, f), Nt.Res.word(w2, f2)), j: Sub(g(Unit{{}}), g2(Unit{{}}))) -> Sub(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w2, f2, g2)):
  match b:
    case Some{{True{{}}}}:
      k
    case Some{{False{{}}}}:
      j
    case None{{}}:
      Inl{{{{==}}}}

def r.fix(+b: Maybe<&2, Bool>, -b2: Maybe<&2, Bool>, h: Un(Bool, b, b2), +w: {W}, -w2: {W}, hw: Un(Nt.Wd, w, w2), -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, k: @+a: Nt.Wd -> Sub(f(a), f2(a)), j: Sub(g(Unit{{}}), g2(Unit{{}}))) -> Sub(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b2, w2, f2, g2)):
  rchain(Bool, b, b2, a => Nt.Res.fix(a, w, f, g), a => Nt.Res.fix(a, w2, f2, g2), h, {{==}}, r.fix.same(b, w, w2, f, g, f2, g2, r.word(w, w2, hw, f, f2, k), j))

def r.goto.if(b: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.goto.if(b, c, f), Nt.Res.goto.if(b, c, g)):
  match b:
    case True{{}}:
      k(c)
    case False{{}}:
      Inr{{{{==}}}}

def r.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.goto(d, n, f), Nt.Res.goto(d, n, g)):
  match d:
    case Some{{Nt.Fun{{_, +m, +c}}}}:
      r.goto.if(Nat.is_eq(m, n), c, f, g, k)
    case None{{}}:
      Inl{{{{==}}}}

def r.goto.at(+d: Maybe<&2, Nt.Fun>, -d2: Maybe<&2, Nt.Fun>, h: Un(Nt.Fun, d, d2), +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Sub(f(a), g(a))) -> Sub(Nt.Res.goto(d, n, f), Nt.Res.goto(d2, n, g)):
  rchain(Nt.Fun, d, d2, a => Nt.Res.goto(a, n, f), a => Nt.Res.goto(a, n, g), h, {{==}}, r.goto(d, n, f, g, k))
''')
o.append('''# Functions
# ---------

def none.or(b: Bool, -x: Maybe<&2, Nt.Fun>) -> Un(Nt.Fun, Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, x), x):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{{==}}

def s.find(+fs: List<&2, Nt.Fun>, +f: Nt.Fn) -> Un(Nt.Fun, Ck.Plain.find(fs, f), Nt.Fun.find(fs, f)):
  none.or(Ck.Is.bulk(f), Nt.Fun.find(fs, f))

def s.named(+fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>) -> Un(Nt.Fun, Ck.Plain.named(fs, m), Nt.Fun.named(fs, m)):
  match m:
    case Some{+g}:
      s.find(fs, g)
    case None{}:
      Inl{{==}}

def s.code(+fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat) -> Un(Nt.Ins, Nt.Fun.code(Ck.Plain.find(fs, f), n), Nt.Fun.code(Nt.Fun.find(fs, f), n)):
  chain(Nt.Fun, Nt.Ins, Ck.Plain.find(fs, f), Nt.Fun.find(fs, f), a => Nt.Fun.code(a, n), a => Nt.Fun.code(a, n), s.find(fs, f), {==}, Inr{{==}})

# all is the run of the whole code from ws and s
def m.same(b: Bool, +all: Nt.Res, +r: Nt.Res, +e: {Sm.Same(all, r) == b : Bool}) -> Sub(Bool.pick(Nt.Res, b, r, Nt.Res.wrong{}), all):
  match b:
    case True{}:
      Inr{Equal.sym(Nt.Res, all, r, Sm.same.eq(all, r, e))}
    case False{}:
      Inl{{==}}

def m.meet(b: Bool, +all: Nt.Res, +r: Nt.Res) -> Sub(Bool.pick(Nt.Res, b, Nt.Res.more{}, Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{})), all):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      m.same(Sm.Same(all, r), all, r, {==})

def m.if(ok: Bool, +all: Nt.Res, +r: Nt.Res) -> Sub(Bool.pick(Nt.Res, ok, Ck.Meet(all, r), Nt.Res.wrong{}), all):
  match ok:
    case True{}:
      m.meet(Ck.Is.more(all) || Ck.Is.more(r), all, r)
    case False{}:
      Inl{{==}}

def m.run(e: Maybe<&2, Bm.Entry>, +ok: Bool, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res) -> Sub(Ck.Mark.run(e, ok, all, go), all):
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      m.if(ok, all, go(ws)(s))
    case None{}:
      Inl{{==}}

def call.if(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: Sub(go(ws)(s), all)) -> Sub(Ck.Call.if(b, o, f, ws, s, all, go), all):
  match b:
    case True{}:
      m.run(Bm.Fn.entry(f, ws, s), Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), all, go)
    case False{}:
      h

# FACT: a call is the run of the whole code
def call(+o: Ck.Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: Sub(go(ws)(s), all)) -> Sub(Ck.Call.run(o, f, ws, s, all, go), all):
  call.if(Ck.Is.bulk(f), o, f, ws, s, all, go, h)
''')
# the run up to its first jump, for a rule
t=LG[LG.index('def run('):LG.index('# The result of the whole run')]
t=t.replace('def run(','def Run(+own9: Ck.Rule, ').replace(' run(',' Run(own9, ')
t=re.sub(r'Nt\.(State\.(?:exp|exps|test|store|put|cell)|Ins\.run)\(',r'Ck.\1(own9, ',t)
t=re.sub(r'(?<![\w.])(need|jump|goto|done)\(',r'Leg.\1(',t)
from ck import arms; t=arms(t)
o.append('# The runs\n# --------\n\n# leg.bend, run\n'+t)
SE=lambda e:f'Ck.State.exp(o, s, {e}, ls), Nt.State.exp(s, {e}, ls), s.exp(o, s, {e}, ls)'
SS='Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), s.exps(o, s, es, ls)'
ST='Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), s.test(o, s, t, x, y, ls)'
def run(name,A,B,leg):
    # A, B: the calls of the two runs, as strings with n c ls s
    R=lambda n,c,ls='ls',s='s':(f'{A}(o, {n}, {c}, {ls}, {s}, fs)',f'{B}({n}, {c}, {ls}, {s}, fs)',f'{name}(o, {n}, {c}, {ls}, {s}, fs)')
    N='Nt.Wds.snoc(ls, w)'
    def lam(v,r): return f'{v} => {r[0]}, {v} => {r[1]}, '+''.join('+'+x+' => ' for x in v.split(' => '))+r[2]
    def wrap(v,F,G,K): return f'{v} => {F}, {v} => {G}, '+''.join('+'+x+' => ' for x in v.split(' => '))+K
    def arms(n):
        L=[]; made=lambda c1,c2,p,s2:( f'Nt.Res.made({c1}, w => u => {R(n,"d",N,"u")[0]})', f'Nt.Res.made({c2}, w => u => {R(n,"d",N,"u")[1]})', f'r.made({c1}, {c2}, {p}, {lam("w => u",R(n,"d",N,"u"))})')
        st=lambda x1,x2,p:( f'Nt.Res.state({x1}, u => {R(n,"d","ls","u")[0]})', f'Nt.Res.state({x2}, u => {R(n,"d","ls","u")[1]})', f'r.state({x1}, {x2}, {p}, {lam("u",R(n,"d","ls","u"))})')
        L.append(('let{+e, +d}',f'r.word({SE("e")}, {lam("w",R(n,"d",N))})'))
        h,m=R(n,'h'),R(n,'m')
        L.append(('if{+t, +x, +y, +h, +m}',f'r.if({ST}, z => {h[0]}, z => {m[0]}, z => {h[1]}, z => {m[1]}, {h[2]}, {m[2]})'))
        L.append(('cell{+t, +es, +d}',f'r.words({SS}, {wrap("ws",*made("Ck.State.cell(o, s, t, ws)","Nt.State.cell(s, t, ws)","s.cell(o, s, t, ws)",0))})'))
        q=st('Ck.State.store(o, s, b, w)','Nt.State.store(s, b, w)','s.store(o, s, b, w)')
        q=[f'Nt.Res.word(Ck.State.exp(o, s, e, ls), w => {q[0]})',f'Nt.Res.word(Nt.State.exp(s, e, ls), w => {q[1]})',f'r.word({SE("e")}, {wrap("w",*q)})']
        L.append(('store{+a, +i, +e, +d}',f'r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), s.adr(o, s, a, ls, i), {wrap("b",*q)})'))
        L.append(('set{+i, +e, +d}',f'r.word({SE("e")}, {lam("w",R(n,"d","ls","Nt.State.set(s, i, w)"))})'))
        q=st('Ck.State.put(o, s, p9, b)','Nt.State.put(s, p9, b)','s.put(o, s, p9, b)')
        q=[f'Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => {q[0]})',f'Nt.Res.byte(Nt.State.exp(s, e, ls), b => {q[1]})',f'r.byte({SE("e")}, {wrap("b",*q)})']
        L.append(('put{+a, +x, +e, +d}',f'r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.un(Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), s.exp(o, s, a, ls), s.exp(o, s, x, ls)), {wrap("p9",*q)})'))
        for c,g in(('grow','Nt.State.grow(s, k)'),('flat_grow','Nt.State.flat.grow(s, k)')):
            L.append((c+'{+e, +d}',f'r.num({SE("e")}, {wrap("k",*made(g,g,"Inr{{==}}",0))})'))
        L.append(('flat_get{+e, +d}',f'r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), s.flat(o, s, e, ls), {lam("w",R(n,"d",N))})'))
        q=st('Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s)','Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s)','s.set(o, s, a, ls, w)')
        L.append(('flat_set{+a, +e, +d}',f'r.word({SE("e")}, {wrap("w",*q)})'))
        FC='Nt.Fun.code(Nt.Fun.find(fs, F), List.length(&2, Nt.Wd, ws))'
        # own: the function may have a mark
        def code(F,q,own=0):
            c=FC.replace('F)',F+')',1); c0=c if own else c.replace('Nt.Fun.find(','Ck.Plain.find('); h='Inr{{==}}' if own else f's.code(fs, {F}, List.length(&2, Nt.Wd, ws))'
            return [f'Nt.Res.code({c0}, b => {q[0]})',f'Nt.Res.code({c}, b => {q[1]})',f'r.code({c0}, {c}, {h}, {wrap("b",*q)})']
        def after(T,l,own=0):
            r=R(n,'d',N,'u'); x='Ck.Ins.run(o, p, b, ws, s, fs)'; h='ins(o, p, b, ws, s, fs)'
            if own: g='Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)'; x=f'Ck.Call.run(o, {g})'; h=f'call(o, {g}, {h})'
            return [f'{T}({x}, w => u => {r[0]})',f'{T}(Nt.Ins.run(p, b, ws, s, fs), w => u => {r[1]})',f'{l}({x}, Nt.Ins.run(p, b, ws, s, fs), {h}, {lam("w => u",r)})']
        if n=='0n':
            L.append(('call{_, _, _}','Inr{{==}}'))
            L.append(('fix{+t, +x, +y, +a, _, _, +d}',f'r.fix({ST}, {SE("a")}, w => {R(n,"d",N)[0]}, z => Nt.Res.more{{}}, w => {R(n,"d",N)[1]}, z => Nt.Res.more{{}}, +w => {R(n,"d",N)[2]}, Inr{{{{==}}}})'))
            L.append(('jump{_, _}','Inr{{==}}')); L.append(('goto{_, _}','Inr{{==}}'))
        else:
            L.append(('call{+f, +es, +d}',f'r.words({SS}, {wrap("ws",*code("Nt.Fn.rt{f}",after("Nt.Res.then","r.then",1),1))})'))
            q=code('Nt.Fn.rt{f}',after(*(('Leg.need','l.need') if leg else ('Nt.Res.need','r.need'))))
            q=[f'Nt.Res.words(Ck.State.exps(o, s, es, ls), ws => {q[0]})',f'Nt.Res.words(Nt.State.exps(s, es, ls), ws => {q[1]})',f'r.words({SS}, {wrap("ws",*q)})']
            L.append(('fix{+t, +x, +y, +a, +f, +es, +d}',f'r.fix({ST}, {SE("a")}, w => {R(n,"d",N)[0]}, z => {q[0]}, w => {R(n,"d",N)[1]}, z => {q[1]}, +w => {R(n,"d",N)[2]}, {q[2]})'))
            if leg:
                L.append(('jump{+f, +es}',f'r.words({SS}, ws => Leg.jump(p, f, ws, s), ws => Leg.jump(p, f, ws, s), +ws => Inr{{{{==}}}})'))
                q=['Nt.Res.word(Ck.State.exp(o, s, i, ls), x => Leg.goto(p, x, ws, s))','Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s))',f'r.word({SE("i")}, x => Leg.goto(p, x, ws, s), x => Leg.goto(p, x, ws, s), +x => Inr{{{{==}}}})']
            else:
                r=['Ck.Ins.run(o, p, b, ws, s, fs)','Nt.Ins.run(p, b, ws, s, fs)','ins(o, p, b, ws, s, fs)']
                L.append(('jump{+f, +es}',f'r.words({SS}, {wrap("ws",*code("f",r))})'))
                g='Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws)'; g0=g.replace('Nt.Fun.named','Ck.Plain.named')
                q=[f'Nt.Res.goto({g0}, b => {r[0]})',f'Nt.Res.goto({g}, b => {r[1]})',f'r.goto.at({g0.replace("), List","), Nt.Fun.named(fs, Nt.Wd.fn(x)), s.named(fs, Nt.Wd.fn(x)), List")}, {wrap("b",*r)})']
                q=[f'Nt.Res.word(Ck.State.exp(o, s, i, ls), x => {q[0]})',f'Nt.Res.word(Nt.State.exp(s, i, ls), x => {q[1]})',f'r.word({SE("i")}, {wrap("x",*q)})']
            L.append(('goto{+i, +es}',f'r.words({SS}, {wrap("ws",*q)})'))
        e='Leg.done(w, s)' if leg else 'Nt.Res.ret{w, s}'
        L.append(('ret{+e}',f'r.word({SE("e")}, w => {e}, w => {e}, +w => Inr{{{{==}}}})')); L.append(('trap{}','Inr{{==}}'))
        return L
    s=f'# FACT\ndef {name}(+o: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Sub({A}(o, n, c, ls, s, fs), {B}(n, c, ls, s, fs)):\n  match n c:\n'
    for a,b in zip(arms('0n'),arms('1n+p')):
        s+=f'    case 0n Nt.Ins.{a[0]}:\n      {a[1]}\n    case 1n+(+p) Nt.Ins.{b[0]}:\n      {b[1]}\n'
    return s
o.append(run('ins','Ck.Ins.run','Nt.Ins.run',0)); o.append(run('leg','Run','Leg.run',1))
open('src/Compiler/Native/proofs/checked_same.bend','w').write('\n'.join(o))
