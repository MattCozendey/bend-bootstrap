# Which words the first lane writes when it decides at its place
# ==============================================================
#
# By ../../Machine/proofs/known_writes.bend, for each part of the pass (Owner.start, the marks on the entries that it gives away, the last entry), and for Save.code after it. Three symbols: where its links start, the end of its
# space in bytes, and in words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_law.bend as Kl
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/top_text.bend as To
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_lane.bend as L

def Us() -> Data:
  List<&2, U32>

def Num(+ds: Us()) -> Kn.Fact:
  Kn.Fact.one{Nil{}, ds}

# the symbol k
def Sym(+k: U32) -> Kn.Fact:
  Kn.Fact.one{[k], [0]}

# rel: where the links start. a: the end of the space
def Symbols(+rel: U32, +a: U32) -> Us():
  [rel, a, O.Right(a, 2n)]

def Side() -> Kn.Side:
  Kn.Side{Nil{}, [Kn.Rule{9, [1], 0, Nil{}, 2, [2], 0}], Nil{}}

# The places
# ----------

def Start.places() -> Kw.Places():
  [Kw.Place{0, Nil{}, [0, 3, 4, 30, 34, 38]}, Kw.Place{0, [0], [49, 55, 57, 80, 81, 84, 87, 89, 100, 101, 106, 123]}]

# the phases of the entries
def Marks.places() -> Kw.Places():
  [Kw.Place{0, [0], [65, 67, 69, 71, 73, 75, 77, 79]}]

# two of the watched words
def Last.places() -> Kw.Places():
  [Kw.Place{1, [2], [U32.sub(0, 1920), U32.sub(0, 2)]}]

def Save.places() -> Kw.Places():
  [Kw.Place{0, Nil{}, [6, 7, 8, 9, 10]}, Kw.Place{0, [0], [20, 21, 22, 44, 45, 103]}]

def Places() -> Kw.Places():
  List.append(&2, Kw.Place, Start.places(), List.append(&2, Kw.Place, Marks.places(), List.append(&2, Kw.Place, Last.places(), Save.places())))

# What is known before each part
# ------------------------------

def Lane.vars() -> List<&2, Kn.Var>:
  [Kn.Var{G.Me(), Num([0])}, Kn.Var{G.Rel(), Sym(0)}, Kn.Var{G.Base(), Num([0])}]

def Start.env() -> Kn.Env:
  Kn.Env{Lane.vars(), [Kn.Cell{[0], G.At.asks(), Num([0, 1, 2])}]}

def Last.env() -> Kn.Env:
  Kn.Env{Lane.vars(), [Kn.Cell{Nil{}, G.Reg.base(), Sym(1)}]}

def Save.env() -> Kn.Env:
  Kn.Env{[Kn.Var{G.Aside(), Num([0])}, Kn.Var{G.Me(), Num([0])}, Kn.Var{G.Rel(), Sym(0)}, Kn.Var{G.Base(), Num([0])}], Nil{}}

# The law, for a code
# -------------------

def Runs(m: Maybe<&2, Kn.Env>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def wrote.of(m: Maybe<&2, Kn.Env>, +c: Sh.Code, +v: Kl.Vars(), +w: Kl.Cells(), +zs: Kw.Places(), +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +ss: Us(), +e: {Kw.Code.known(G.Group.slice(c), Kn.Env{v, w}, Nil{}, Side(), zs) == m : Maybe<&2, Kn.Env>}, h: {Runs(m) == True{} : Bool},
  +run: {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, bs, ss), +z: Kn.Side.holds(Side(), bs, ss)) -> Kw.Wrote(zs, ss, bs, cs):
  match m:
    case None{}:
      K.ff(Kw.Wrote(zs, ss, bs, cs), h)
    case Some{+env}:
      K.p2.snd(Kl.Ends(env, bs, Me.St{ws, cs}, ss), Kw.Wrote(zs, ss, bs, cs), Kw.code(G.Group.slice(c), v, w, Nil{}, Side(), zs, n, 0, 0, vs, bs, ss, Me.St{ws, cs}, env, run, e, hv, hw, Unit{}, z))

# the rule
def shift(+rel: U32, +a: U32, +bs: Mm.Buffers) -> Kn.Side.holds(Side(), bs, Symbols(rel, a)):
  +e = {Gr.zero(a) : {U32.add(a, 0) == a : U32}}
  +g = {Gr.zero(O.Right(a, 2n)) : {U32.add(O.Right(a, 2n), 0) == O.Right(a, 2n) : U32}}
  (Unit{}, (((%Equal.sym(U32, U32.add(a, 0), a, e) : {Me.Bin.eval(Sh.Bin.shr{}, U32.add(_, 0), 2) == Some{U32.add(U32.add(O.Right(a, 2n), 0), 0)} : Maybe<&2, U32>};
    %Equal.sym(U32, U32.add(a, 0), a, e) : {Me.Bin.eval(Sh.Bin.shr{}, _, 2) == Some{U32.add(U32.add(O.Right(a, 2n), 0), 0)} : Maybe<&2, U32>};
      %Equal.sym(U32, U32.add(O.Right(a, 2n), 0), O.Right(a, 2n), g) : {Me.Bin.eval(Sh.Bin.shr{}, a, 2) == Some{U32.add(_, 0)} : Maybe<&2, U32>};
        %Equal.sym(U32, U32.add(O.Right(a, 2n), 0), O.Right(a, 2n), g) : {Me.Bin.eval(Sh.Bin.shr{}, a, 2) == Some{_} : Maybe<&2, U32>}; {==}), Unit{}), Unit{}))

def sym.at(+x: U32, +s: U32, +e: {s == U32.add(x, 0) : U32}) -> {x == U32.add(s, 0) : U32}:
  %Equal.sym(U32, s, U32.add(x, 0), e) : {x == U32.add(_, 0) : U32}
  %Equal.sym(U32, U32.add(x, 0), x, Gr.zero(x)) : {x == U32.add(_, 0) : U32}
  Equal.sym(U32, U32.add(x, 0), x, Gr.zero(x))

def lane(+rel: U32, +a: U32, +vs: Us(), +h0: Bt.Vars.has(vs, G.Me(), 0), +h1: Bt.Vars.has(vs, G.Rel(), rel), +h2: Bt.Vars.has(vs, G.Base(), 0)) -> Kn.Vars.hold(Lane.vars(), vs, Symbols(rel, a)):
  ((0, (h0, Inl{{==}})), ((rel, (h1, Inl{sym.at(rel, U32.add(rel, 0), {==})})), ((0, (h2, Inl{{==}})), Unit{})))

# Owner.start
# -----------

def three.no(p: Nat) -> {Nat.is_lt(3n+p, 3n) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def asks.nat(n: Nat, h: {Nat.is_lt(n, 3n) == True{} : Bool}) -> Kn.Has([0, 1, 2], U32.from_nat(n), 0):
  match n:
    case 0n:
      Inl{{==}}
    case 1n:
      Inr{Inl{{==}}}
    case 2n:
      Inr{Inr{Inl{{==}}}}
    case 3n+p:
      K.ff(Kn.Has([0, 1, 2], U32.from_nat(3n+p), 0), (%three.no(p) : {_ == True{} : Bool}; h))

def asks(+c: U32, h: {U32.is_lt(c, 3) == True{} : Bool}) -> Kn.Has([0, 1, 2], c, 0):
  %Na.from.to(c) : Kn.Has([0, 1, 2], _, 0)
  asks.nat(U32.to_nat(c), (%Na.lt.to(c, 3) : {_ == True{} : Bool}; h))

def Rel(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

def link.cell(+two: Nat, +a: U32, +bs: Mm.Buffers, +i: U32, +ds: Us(), +x: U32, h: S.Link.is(bs, two, i, x), g: Kn.Has(ds, x, 0)) -> Kl.Word.at([0], i, Num(ds), bs, Symbols(Rel(two), a)):
  (x, ((%Equal.sym(U32, U32.add(Rel(two), 0), Rel(two), Gr.zero(Rel(two))) : {Me.Read(bs, 0, U32.add(_, i)) == Some{x} : Maybe<&2, U32>}; h), g))

def start.of(+two: Nat, +a: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +h0: Bt.Vars.has(vs, G.Me(), 0), +h1: Bt.Vars.has(vs, G.Rel(), Rel(two)), +h2: Bt.Vars.has(vs, G.Base(), 0), k: N.Asks.now(bs, two), +run: {T.Code(G.Owner.start(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) ->
  Kw.Wrote(Start.places(), Symbols(Rel(two), a), bs, cs):
  match k:
    case (+x, (+g, l)):
      wrote.of(Kw.Code.known(G.Group.slice(G.Owner.start()), Start.env(), Nil{}, Side(), Start.places()), G.Owner.start(), Lane.vars(), [Kn.Cell{[0], G.At.asks(), Num([0, 1, 2])}], Start.places(), n, vs, bs, ws, cs, Symbols(Rel(two), a), {==}, {==}, run,
        lane(Rel(two), a, vs, h0, h1, h2), (link.cell(two, a, bs, G.At.asks(), [0, 1, 2], x, g, asks(x, l)), Unit{}), shift(Rel(two), a, bs))

# The last entry
# --------------

def base.cell(+rel: U32, +a: U32, +bs: Mm.Buffers, h: S.Control.is(bs, G.Reg.base(), a)) -> Kl.Word.at(Nil{}, G.Reg.base(), Sym(1), bs, Symbols(rel, a)):
  (a, (h, Inl{sym.at(a, U32.add(a, 0), {==})}))

# LEMMA. a: the end of its space
def last(+two: Nat, +a: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +h0: Bt.Vars.has(vs, G.Me(), 0), +h1: Bt.Vars.has(vs, G.Rel(), Rel(two)), +h2: Bt.Vars.has(vs, G.Base(), 0), +h3: S.Control.is(bs, G.Reg.base(), a), +run: {T.Code(De.Last(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) ->
  Kw.Wrote(Last.places(), Symbols(Rel(two), a), bs, cs):
  wrote.of(Kw.Code.known(G.Group.slice(De.Last()), Last.env(), Nil{}, Side(), Last.places()), De.Last(), Lane.vars(), [Kn.Cell{Nil{}, G.Reg.base(), Sym(1)}], Last.places(), n, vs, bs, ws, cs, Symbols(Rel(two), a), {==}, {==}, run,
    lane(Rel(two), a, vs, h0, h1, h2), (base.cell(Rel(two), a, bs, h3), Unit{}), shift(Rel(two), a, bs))

# What the lane saves
# -------------------

# LEMMA
def save(+two: Nat, +a: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +h: Bt.Vars.has(vs, G.Aside(), 0), +h0: Bt.Vars.has(vs, G.Me(), 0), +h1: Bt.Vars.has(vs, G.Rel(), Rel(two)), +h2: Bt.Vars.has(vs, G.Base(), 0), +run: {T.Code(L.Save.code(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) ->
  Kw.Wrote(Save.places(), Symbols(Rel(two), a), bs, cs):
  wrote.of(Kw.Code.known(G.Group.slice(L.Save.code()), Save.env(), Nil{}, Side(), Save.places()), L.Save.code(), Con{Kn.Var{G.Aside(), Num([0])}, Lane.vars()}, Nil{}, Save.places(), n, vs, bs, ws, cs, Symbols(Rel(two), a), {==}, {==}, run,
    ((0, (h, Inl{{==}})), lane(Rel(two), a, vs, h0, h1, h2)), Unit{}, shift(Rel(two), a, bs))

# The marks
# ---------

def spot(+two: Nat, +i: Nat) -> {Gr.U(Nat.add(Nat.mul(0n, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))) == U32.add(U32.add(Rel(two), 0), Gr.U(i)) : U32}:
  %Equal.sym(U32, U32.add(Rel(two), 0), Rel(two), Gr.zero(Rel(two))) : {Gr.U(Nat.add(Sl.Slice.links(two), i)) == U32.add(_, Gr.U(i)) : U32}
  Gr.nat(Sl.Slice.links(two), i)

# the phase of the entry f is one of the places
def phase.at(f: Nat, +s: U32, h: Gc.Le(1n+f, 8n)) -> Kn.Has([65, 67, 69, 71, 73, 75, 77, 79], U32.add(s, Gr.U(Nat.add(65n, Nat.double(f)))), s):
  match f:
    case 0n:
      Inl{{==}}
    case 1n:
      Inr{Inl{{==}}}
    case 2n:
      Inr{Inr{Inl{{==}}}}
    case 3n:
      Inr{Inr{Inr{Inl{{==}}}}}
    case 4n:
      Inr{Inr{Inr{Inr{Inl{{==}}}}}}
    case 5n:
      Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}
    case 6n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}
    case 7n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}
    case 8n+p:
      K.ff(Kn.Has([65, 67, 69, 71, 73, 75, 77, 79], U32.add(s, Gr.U(Nat.add(65n, Nat.double(8n+p)))), s), h)

def phase(+f: Nat, +s: U32, +j: U32, h: Gc.Le(1n+f, 8n), +e: {j == U32.add(s, Gr.U(Nat.add(65n, Nat.double(f)))) : U32}) -> Kn.Has([65, 67, 69, 71, 73, 75, 77, 79], j, s):
  %Equal.sym(U32, j, U32.add(s, Gr.U(Nat.add(65n, Nat.double(f)))), e) : Kn.Has([65, 67, 69, 71, 73, 75, 77, 79], _, s)
  phase.at(f, s, h)

def mark(m: Maybe<&2, Mm.Buffers>, +g: Nat, +f: Nat, +two: Nat, +a: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +hf: Gc.Le(1n+f, 8n), +e: {Bt.Hold.go(bs, two, 0n, Nat.add(65n, Nat.double(f)), 1) == m : Maybe<&2, Mm.Buffers>}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, ds => Bt.Marked(g, 1n+f, ds, two, 0n)) == Some{cs} : Maybe<&2, Mm.Buffers>},
  next: @+ds: Mm.Buffers -> {Bt.Marked(g, 1n+f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>} -> Kw.Wrote(Marks.places(), Symbols(Rel(two), a), ds, cs)) -> Kw.Wrote(Marks.places(), Symbols(Rel(two), a), bs, cs):
  match m:
    case None{}:
      K.none.some(Mm.Buffers, Kw.Wrote(Marks.places(), Symbols(Rel(two), a), bs, cs), cs, h)
    case Some{+ds}:
      +i = Nat.add(65n, Nat.double(f))
      Kw.wrote.put(Marks.places(), Symbols(Rel(two), a), bs, 0, Gr.U(Nat.add(Nat.mul(0n, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), 1, ds, cs, e, Inl{({==}, phase(f, U32.add(Rel(two), 0), Gr.U(Nat.add(Nat.mul(0n, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), hf, spot(two, i)))}, next(ds)(h))

def le.first(+g: Nat, +f: Nat, h: Gc.Le(Nat.add(1n+g, f), 8n)) -> Gc.Le(1n+f, 8n):
  K.le.trans(1n+f, Nat.add(1n+g, f), 8n, K.le.right(g, f), h)

def le.next(+g: Nat, +f: Nat, h: Gc.Le(Nat.add(1n+g, f), 8n)) -> Gc.Le(Nat.add(g, 1n+f), 8n):
  Li.lin([g, f], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{8n}, {==}, (h, {==}))

# LEMMA. g entries from the number f on
def marks(g: Nat, +f: Nat, +two: Nat, +a: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +hf: Gc.Le(Nat.add(g, f), 8n), h: {Bt.Marked(g, f, bs, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Kw.Wrote(Marks.places(), Symbols(Rel(two), a), bs, cs):
  match g:
    case 0n:
      %K.some.inj(Mm.Buffers, bs, cs, h) : Kw.Wrote(Marks.places(), Symbols(Rel(two), a), bs, _)
      Kw.wrote.none(Marks.places(), Symbols(Rel(two), a), bs)
    case 1n+(+p):
      mark(Bt.Hold.go(bs, two, 0n, Nat.add(65n, Nat.double(f)), 1), p, f, two, a, bs, cs, le.first(p, f, hf), {==}, h, +ds => q => marks(p, 1n+f, two, a, ds, cs, le.next(p, f, hf), q))

# As the laws on the pass have it
# -------------------------------

# the word of control that says where the space of the first lane ends, when its watched frames start at the word a
def Space.end(+two: Nat, +a: Nat) -> U32:
  Ar.Real(Ar.Ptr{2n, 1920}, To.Areas(Ln.Halves(two), a))

def Wrote(+zs: Kw.Places(), +two: Nat, +a: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Kw.Wrote(zs, Symbols(Rel(two), Space.end(two, a)), bs, cs)

def Two() -> Kw.Places():
  List.append(&2, Kw.Place, Last.places(), Save.places())

def Three() -> Kw.Places():
  List.append(&2, Kw.Place, Marks.places(), Two())

# from the marks on
def marked(+two: Nat, +a: Nat, +f: Nat, +g: Nat, +ds: Mm.Buffers, +cs: Mm.Buffers, +es: Mm.Buffers, +hf: Gc.Le(Nat.add(g, f), 8n), h2: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, h3: Wrote(Last.places(), two, a, cs, es)) -> Wrote(Three(), two, a, ds, es):
  +ss = Symbols(Rel(two), Space.end(two, a))
  Kw.wrote.then(Three(), ss, ds, cs, es, Kw.wrote.left(Marks.places(), Two(), ss, ds, cs, marks(g, f, two, Space.end(two, a), ds, cs, hf, h2)), Kw.wrote.right(Marks.places(), Two(), ss, cs, es, Kw.wrote.left(Last.places(), Save.places(), ss, cs, es, h3)))

# LAW. From the decision to the saved words. bs to ds: Owner.start; to cs: the marks; to es: the last entry; to y: Save.code
def all(+two: Nat, +a: Nat, +f: Nat, +g: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +es: Mm.Buffers, +y: Mm.Buffers, +hf: Gc.Le(Nat.add(g, f), 8n), h1: Wrote(Start.places(), two, a, bs, ds), h2: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, h3: Wrote(Last.places(), two, a, cs, es), h4: Wrote(Save.places(), two, a, es, y)) ->
  Wrote(Places(), two, a, bs, y):
  +ss = Symbols(Rel(two), Space.end(two, a))
  +w3 = {Kw.wrote.right(Marks.places(), Two(), ss, cs, y, Kw.wrote.then(Two(), ss, cs, es, y, Kw.wrote.left(Last.places(), Save.places(), ss, cs, es, h3), Kw.wrote.right(Last.places(), Save.places(), ss, es, y, h4))) : Kw.Wrote(Three(), ss, cs, y)}
  +w2 = {Kw.wrote.then(Three(), ss, ds, cs, y, Kw.wrote.left(Marks.places(), Two(), ss, ds, cs, marks(g, f, two, Space.end(two, a), ds, cs, hf, h2)), w3) : Kw.Wrote(Three(), ss, ds, y)}
  Kw.wrote.then(Places(), ss, bs, ds, y, Kw.wrote.left(Start.places(), Three(), ss, bs, ds, h1), Kw.wrote.right(Start.places(), Three(), ss, ds, y, w2))
