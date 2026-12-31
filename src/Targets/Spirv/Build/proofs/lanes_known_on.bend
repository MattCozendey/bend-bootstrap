# What a lane has in its variables stays over a turn
# ==================================================
#
# L.Known of ./lanes_lane.bend says it by codes that change nothing. LEMMA known: when a pass sets none of these variables, and writes none of the few words of its slice that they come from, all of it is so after the pass. For any kind
# of turn. l: the lane; its slice begins at l times the length of a slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_on_view.bend as V
import ./lanes_stays.bend as Ls

def Mu() -> Data:
  Maybe<&2, U32>

def Size(+two: Nat) -> Nat:
  Sl.Slice.size(two)

def Start(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Size(two)))

# Words of other slices
# ---------------------

def no.succ(p: Nat, h: Gc.Le(1n+p, p)) -> {False{} == True{} : Bool}:
  match p:
    case 0n:
      h
    case 1n+q:
      no.succ(q, h)

# a word before the slice
def out.if(b: Bool, +a: Nat, +size: Nat, +p: Nat, +f: Fn.Fits(Nat.add(a, size)), +fp: Fn.Fits(p), +lt: Gc.Le(1n+p, a), +e: {Sc.Slice.has(Gr.U(a), size, Gr.U(p)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +j = {U32.sub(Gr.U(p), Gr.U(a)) : U32}
      +n = {U32.to_nat(j) : Nat}
      +fs = {N.fits.le(Nu.n32(), size, Nat.add(a, size), K.le.right(a, size), f) : Fn.Fits(size)}
      +el = {Equal.trans(Bool, Nat.is_lt(n, size), U32.is_lt(Gr.U(n), Gr.U(size)), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(n), Gr.U(size)), Nat.is_lt(n, size), Fn.lt(n, size, Fn.to.fits(j), fs)), (%Fn.of(j) : {U32.is_lt(_, Gr.U(size)) == True{} : Bool}; e)) : {Nat.is_lt(n, size) == True{} : Bool}}
      +sum = {Nat.add(a, n) : Nat}
      +fsum = {N.fits.le(Nu.n32(), sum, Nat.add(a, size), K.le.mono(a, n, size, K.lt.weak(n, size, el)), f) : Fn.Fits(sum)}
      +eq = {Equal.trans(U32, Gr.U(p), U32.add(j, Gr.U(a)), Gr.U(sum), Equal.sym(U32, U32.add(j, Gr.U(a)), Gr.U(p), Gr.back(Gr.U(p), Gr.U(a))), Equal.trans(U32, U32.add(j, Gr.U(a)), U32.add(Gr.U(a), j), Gr.U(sum), Gr.comm(j, Gr.U(a)),
        Equal.trans(U32, U32.add(Gr.U(a), j), U32.add(Gr.U(a), Gr.U(n)), Gr.U(sum), Equal.cong(U32, U32, x => U32.add(Gr.U(a), x), j, Gr.U(n), Fn.of(j)), Equal.sym(U32, Gr.U(sum), U32.add(Gr.U(a), Gr.U(n)), Gr.nat(a, n))))) : {Gr.U(p) == Gr.U(sum) : U32}}
      +ep = {Equal.trans(Nat, sum, U32.to_nat(Gr.U(sum)), p, Equal.sym(Nat, U32.to_nat(Gr.U(sum)), sum, Fn.to(sum, fsum)), Equal.trans(Nat, U32.to_nat(Gr.U(sum)), U32.to_nat(Gr.U(p)), p, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(sum), Gr.U(p), Equal.sym(U32, Gr.U(p), Gr.U(sum), eq)), Fn.to(p, fp))) : {sum == p : Nat}}
      K.ff({True{} == False{} : Bool}, no.succ(p, K.le.trans(1n+p, a, p, lt, (%ep : Gc.Le(a, _); K.le.add(a, n)))))

def out(+a: Nat, +size: Nat, +p: Nat, +f: Fn.Fits(Nat.add(a, size)), +fp: Fn.Fits(p), +lt: Gc.Le(1n+p, a)) -> {Sc.Slice.has(Gr.U(a), size, Gr.U(p)) == False{} : Bool}:
  out.if(Sc.Slice.has(Gr.U(a), size, Gr.U(p)), a, size, p, f, fp, lt, {==})

# The words after a pass
# ----------------------

# the pass on the view of the lane, and its end on the slice
def Passed(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(V.Sees(vs, v, bs, Start(l, two), Size(two)), V.Sees(ws, w, cs, Start(l, two), Size(two))), Gc.And(J.Runs(G.Group.pass(), vs, v, ws, w), {L.Does(G.Group.pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}))

def Reads(+cs: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +q: U32) -> Data:
  {Me.Read(cs, b, q) == Me.Read(bs, b, q) : Mu()}

def kept.of(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +w: Mm.Buffers, +q: U32, +e: {L.Does(G.Group.pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Sc.Ends(L.Does(G.Group.pass(), Gr.U(l), Me.St{vs, bs}), Start(l, two), Size(two), bs, ws, w, q)) -> Sc.Kept(Start(l, two), Size(two), bs, cs, q):
  match h:
    case Tuple{+ds, Tuple{+a, Tuple{_, Tuple{_, +k}}}}:
      +eq = {K.some.inj(Me.St, Me.St{ws, ds}, Me.St{ws, cs}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, L.Does(G.Group.pass(), Gr.U(l), Me.St{vs, bs}), Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, L.Does(G.Group.pass(), Gr.U(l), Me.St{vs, bs}), Some{Me.St{ws, ds}}, a), e)) : {Me.St{ws, ds} == Me.St{ws, cs} : Me.St}}
      %Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{ws, ds}, Me.St{ws, cs}, eq) : Sc.Kept(Start(l, two), Size(two), bs, _, q)
      k

def beside.if(b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32, e: {b == False{} : Bool}, h: Sc.Kept.if(b, bs, cs, q)) -> Reads(cs, bs, 0, q):
  match b:
    case True{}:
      K.ft(Reads(cs, bs, 0, q), e)
    case False{}:
      h

# LEMMA: a word of a slice before that of the lane
def beside(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +f: Fn.Fits(Nat.add(Nat.mul(l, Size(two)), Size(two))), +lt: Gc.Le(1n+p, Nat.mul(l, Size(two))), h: Passed(l, two, vs, bs, ws, cs, v, w)) -> Reads(cs, bs, 0, Gr.U(p)):
  match h:
    case Tuple{Tuple{Tuple{+fz, Tuple{+ba, +vw}}, _}, Tuple{+run, +e}}:
      +a = {Nat.mul(l, Size(two)) : Nat}
      +fp = {N.fits.le(Nu.n32(), p, Nat.add(a, Size(two)), K.le.trans(p, a, Nat.add(a, Size(two)), K.le.trans(p, 1n+p, a, K.le.succ(p, p, K.le.refl(p)), lt), K.le.add(a, Size(two))), f) : Fn.Fits(p)}
      beside.if(Sc.Slice.has(Gr.U(a), Size(two), Gr.U(p)), bs, cs, Gr.U(p), out(a, Size(two), p, f, fp, lt), kept.of(l, two, vs, bs, ws, cs, w, Gr.U(p), e, Sc.slice(G.Group.pass(), Gr.U(l), 0, 0, 0, vs, v, bs, Gr.U(a), Size(two), ws, w, Gr.U(p), fz, Gt.pass.local(), ba, vw, run)))

# LEMMA: a word of its own slice, which the pass on the view leaves
def own(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +j: U32, +lt: {U32.is_lt(j, Gr.U(Size(two))) == True{} : Bool}, +e: {Me.Read(w, 0, j) == Me.Read(v, 0, j) : Mu()}, h: Passed(l, two, vs, bs, ws, cs, v, w)) -> Reads(cs, bs, 0, U32.add(Start(l, two), j)):
  match h:
    case Tuple{Tuple{Tuple{+fz, Tuple{_, Tuple{+a, _}}}, Tuple{_, Tuple{_, Tuple{+b, _}}}}, _}:
      +q = {U32.add(Start(l, two), j) : U32}
      Equal.trans(Mu(), Me.Read(cs, 0, q), Me.Read(w, 0, j), Me.Read(bs, 0, q), Equal.sym(Mu(), Me.Read(w, 0, j), Me.Read(cs, 0, q), Sc.word.at(w, cs, Start(l, two), Size(two), j, fz, lt, b)), Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(v, 0, j), Me.Read(bs, 0, q), e, Sc.word.at(v, bs, Start(l, two), Size(two), j, fz, lt, a)))

# LEMMA: a word of the program
def program(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +q: U32, +e: Sc.Buffer.same(w, v, 3), h: Passed(l, two, vs, bs, ws, cs, v, w)) -> Reads(cs, bs, 3, q):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +a}}}}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +b}}}}}}}, _}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, q)), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 3), Mm.Buffers.at(w, 3), Mm.Buffers.at(bs, 3), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(cs, 3), b), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(bs, 3), e, a)))

# What the codes read
# -------------------

def Vs() -> Data:
  List<&2, U32>

def Rel(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

# the word i of the links of its own slice
def Link(+l: Nat, +two: Nat, +i: U32) -> U32:
  U32.add(Start(l, two), U32.add(Rel(two), i))

def Link.exp(+i: U32) -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(i)))

# what is asked of a word that e says
def Asked(+e: Sh.Exp, +b: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  {Maybe.bind(&2, U32, U32, Me.Exp.eval(e, n, vs, bs), j => Me.Read(cs, b, j)) == Maybe.bind(&2, U32, U32, Me.Exp.eval(e, n, vs, bs), j => Me.Read(bs, b, j)) : Mu()}

def asked(+e: Sh.Exp, +b: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +h: {Me.Exp.eval(e, n, vs, bs) == Some{q} : Mu()}, r: Reads(cs, bs, b, q)) -> Asked(e, b, n, vs, bs, cs):
  %Equal.sym(Mu(), Me.Exp.eval(e, n, vs, bs), Some{q}, h) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(cs, b, j)) == Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, b, j)) : Mu()}
  r

def two(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +y: U32, +z: U32, ha: {Me.Exp.eval(a, n, vs, bs) == Some{x} : Mu()}, hb: {Me.Exp.eval(b, n, vs, bs) == Some{y} : Mu()}, r: {Me.Bin.eval(o, x, y) == Some{z} : Mu()}) -> {Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, bs) == Some{z} : Mu()}:
  %Equal.sym(Mu(), Me.Exp.eval(a, n, vs, bs), Some{x}, ha) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, bs), d => Me.Bin.eval(o, c, d))) == Some{z} : Mu()}
  %Equal.sym(Mu(), Me.Exp.eval(b, n, vs, bs), Some{y}, hb) : {Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, x, d)) == Some{z} : Mu()}
  r

def link(+l: Nat, +tw: Nat, +i: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +hb: S.Vars.has(vs, G.Base(), Start(l, tw)), +hr: S.Vars.has(vs, G.Rel(), Rel(tw)), r: Reads(cs, bs, 0, Link(l, tw, i))) -> Asked(Link.exp(i), 0, n, vs, bs, cs):
  asked(Link.exp(i), 0, n, vs, bs, cs, Link(l, tw, i), two(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(i)), n, vs, bs, Start(l, tw), U32.add(Rel(tw), i), Link(l, tw, i), hb, two(Sh.Bin.add{}, G.V(G.Rel()), G.K(i), n, vs, bs, Rel(tw), i, U32.add(Rel(tw), i), hr, {==}, {==}), {==}), r)

# the word of the pieces, which is in the slice of the first lane
def First.exp() -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank())), G.V(G.Base()))))

def First.at(+tw: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.add(U32.to_nat(G.At.pieces()), b), Sl.Slice.links(tw))

def ring(+k: Nat, +b: Nat, +s: U32) -> {U32.add(s, U32.add(Gr.U(k), U32.sub(U32.add(G.At.pieces(), Gr.U(b)), s))) == Gr.U(Nat.add(Nat.add(U32.to_nat(G.At.pieces()), b), k)) : U32}:
  Gr.eq([k, b], [s], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.s{Gr.G.a{Gr.G.k{G.At.pieces()}, Gr.G.n{Li.E.v{1n}}}, Gr.G.v{0n}}}}, Gr.G.n{Li.E.a{Li.E.a{Li.E.k{U32.to_nat(G.At.pieces())}, Li.E.v{1n}}, Li.E.v{0n}}}, {==})

def first(+l: Nat, +tw: Nat, +b: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +hb: S.Vars.has(vs, G.Base(), Start(l, tw)), +hr: S.Vars.has(vs, G.Rel(), Rel(tw)), +hk: S.Vars.has(vs, G.Bank(), Gr.U(b)), r: Reads(cs, bs, 0, Gr.U(First.at(tw, b)))) -> Asked(First.exp(), 0, n, vs, bs, cs):
  +s = {Start(l, tw) : U32}
  +p = {U32.add(G.At.pieces(), Gr.U(b)) : U32}
  asked(First.exp(), 0, n, vs, bs, cs, U32.add(s, U32.add(Rel(tw), U32.sub(p, s))), two(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank())), G.V(G.Base()))), n, vs, bs, s, U32.add(Rel(tw), U32.sub(p, s)), U32.add(s, U32.add(Rel(tw), U32.sub(p, s))), hb,
      two(Sh.Bin.add{}, G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank())), G.V(G.Base())), n, vs, bs, Rel(tw), U32.sub(p, s), U32.add(Rel(tw), U32.sub(p, s)), hr, two(Sh.Bin.sub{}, Ma.Add(G.K(G.At.pieces()), G.V(G.Bank())), G.V(G.Base()), n, vs, bs, p, s, U32.sub(p, s), two(Sh.Bin.add{}, G.K(G.At.pieces()), G.V(G.Bank()), n, vs, bs, G.At.pieces(), Gr.U(b), p, {==}, hk, {==}), hb, {==}), {==}), {==}),
    (%Equal.sym(U32, U32.add(s, U32.add(Rel(tw), U32.sub(p, s))), Gr.U(First.at(tw, b)), ring(Sl.Slice.links(tw), b, s)) : Reads(cs, bs, 0, _); r))

# What the pass leaves, on the view
# ---------------------------------

def Same.link(+v: Mm.Buffers, +w: Mm.Buffers, +tw: Nat, +i: U32) -> Data:
  Reads(w, v, 0, U32.add(Rel(tw), i))

# the words of its slice from which the first lane has its variables, and the program. l: the lane
def Left(l: Nat, +tw: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(w, v, 3), L.Either.lane(l, Gc.And(Reads(w, v, 0, 2), Gc.And(Same.link(v, w, tw, G.At.parity()), Gc.And(Same.link(v, w, tw, G.At.mode()), Gc.And(Same.link(v, w, tw, G.At.park()), Same.link(v, w, tw, G.At.class()))))), Unit))

# the bank is 0 or 1
def Banked(+vs: Vs()) -> Data:
  Hp.Ex(Nat, b => Gc.And(Gc.Le(b, 1n), S.Vars.has(vs, G.Bank(), Gr.U(b))))

# js: what the pass sets. It is none of the variables that stay
def Codes() -> List<&2, Sh.Code>:
  [L.Fixed.code(), G.Group.slice(L.Words.code(0n)), G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))]

def Free(cs: List<&2, Sh.Code>, +js: Vs()) -> Bool:
  match cs:
    case Nil{}:
      Bool.not(Bt.Numbers.has(js, G.Bank())) && Bool.not(Bt.Numbers.has(js, G.Vars()))
    case Con{c, rest}:
      Ls.Clear(c, js) && Free(rest, js)

def link.lt(+tw: Nat, +i: Nat, +f: Fn.Fits(Size(tw)), +le: Gc.Le(1n+i, 128n)) -> {U32.is_lt(U32.add(Rel(tw), Gr.U(i)), Gr.U(Size(tw))) == True{} : Bool}:
  +k = Sl.Slice.links(tw)
  +lt = {(%K.add.succ(k, i) : Gc.Le(_, Size(tw)); (%K.add.comm(k, 128n) : Gc.Le(Nat.add(k, 1n+i), _); K.le.mono(k, 1n+i, 128n, le))) : Gc.Le(1n+Nat.add(k, i), Size(tw))}
  %Gr.nat(k, i) : {U32.is_lt(_, Gr.U(Size(tw))) == True{} : Bool}
  Fn.lt.yes(Nat.add(k, i), Size(tw), N.fits.le(Nu.n32(), Nat.add(k, i), Size(tw), K.le.trans(Nat.add(k, i), 1n+Nat.add(k, i), Size(tw), K.le.succ(Nat.add(k, i), Nat.add(k, i), K.le.refl(Nat.add(k, i))), lt), f), f, lt)

def fits.of(+l: Nat, +tw: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: Passed(l, tw, vs, bs, ws, cs, v, w)) -> Fn.Fits(Size(tw)):
  (((f, _), _), _) = h
  f

def based(+l: Nat, +tw: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: Passed(l, tw, vs, bs, ws, cs, v, w)) -> S.Vars.has(vs, G.Base(), Start(l, tw)):
  (((_, (b, _)), _), _) = h
  b

# a link of the first lane, for itself
def mine(+l: Nat, +tw: Nat, +i: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +le: Gc.Le(1n+i, 128n), +hr: S.Vars.has(vs, G.Rel(), Rel(tw)), +h: Passed(l, tw, vs, bs, ws, cs, v, w), e: Same.link(v, w, tw, Gr.U(i))) -> Asked(Link.exp(Gr.U(i)), 0, Gr.U(l), vs, bs, cs):
  link(l, tw, Gr.U(i), Gr.U(l), vs, bs, cs, based(l, tw, vs, bs, ws, cs, v, w, h), hr, own(l, tw, vs, bs, ws, cs, v, w, U32.add(Rel(tw), Gr.U(i)), link.lt(tw, i, fits.of(l, tw, vs, bs, ws, cs, v, w, h), le), e, h))

def more(+k: Nat, +tw: Nat) -> Gc.Le(Size(tw), Nat.mul(1n+k, Size(tw))):
  K.le.add(Size(tw), Nat.mul(k, Size(tw)))

# the word 2 of control: how many turns a dispatch has
def turns(l: Nat, +tw: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +f: Fn.Fits(Nat.add(Nat.mul(l, Size(tw)), Size(tw))), e: Left(l, tw, v, w), h: Passed(l, tw, vs, bs, ws, cs, v, w)) -> Reads(cs, bs, 0, 2):
  match l e:
    case 0n Tuple{_, Tuple{a, _}}:
      own(0n, tw, vs, bs, ws, cs, v, w, 2, Fn.lt.yes(2n, Size(tw), {==}, f, {==}), a, h)
    case 1n+(+k) _:
      beside(1n+k, tw, vs, bs, ws, cs, v, w, 2n, f, K.le.trans(3n, Size(tw), Nat.mul(1n+k, Size(tw)), {==}, more(k, tw)), h)

def codes.fixed(+js: Vs(), +f: Le.Yes(Free(Codes(), js))) -> Le.Yes(Ls.Clear(L.Fixed.code(), js)):
  K.and.l(Ls.Clear(L.Fixed.code(), js), Free([G.Group.slice(L.Words.code(0n)), G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))], js), f)

def codes.rest(+js: Vs(), +f: Le.Yes(Free(Codes(), js))) -> Le.Yes(Free([G.Group.slice(L.Words.code(0n)), G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))], js)):
  K.and.r(Ls.Clear(L.Fixed.code(), js), Free([G.Group.slice(L.Words.code(0n)), G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))], js), f)

def codes.last(+js: Vs(), +f: Le.Yes(Free(Codes(), js))) -> Le.Yes(Free([G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))], js)):
  K.and.r(Ls.Clear(G.Group.slice(L.Words.code(0n)), js), Free([G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))], js), codes.rest(js, f))

# LEMMA: the variables of all lanes
def fixed(+l: Nat, +tw: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Fn.Fits(Nat.add(Nat.mul(l, Size(tw)), Size(tw))), +fr: Le.Yes(Free(Codes(), js)), +e: Left(l, tw, v, w), +h: Passed(l, tw, vs, bs, ws, cs, v, w), k: L.Holds(L.Fixed.code(), Gr.U(l), Me.St{vs, bs})) -> L.Holds(L.Fixed.code(), Gr.U(l), Me.St{ws, cs}):
  +p = {program(l, tw, vs, bs, ws, cs, v, w, 4, K.p2.fst(Sc.Buffer.same(w, v, 3), L.Either.lane(l, Gc.And(Reads(w, v, 0, 2), Gc.And(Same.link(v, w, tw, G.At.parity()), Gc.And(Same.link(v, w, tw, G.At.mode()), Gc.And(Same.link(v, w, tw, G.At.park()), Same.link(v, w, tw, G.At.class()))))), Unit), e), h) : Reads(cs, bs, 3, 4)}
  Ls.stays(L.Fixed.code(), Gr.U(l), vs, bs, ws, cs, js, r, r2, j, {==}, codes.fixed(js, fr), (Unit{}, ((Unit{}, (Unit{}, ((Unit{}, p), Unit{}))), ((Unit{}, turns(l, tw, vs, bs, ws, cs, v, w, f, e, h)), ((Unit{}, p), ((Unit{}, (Unit{}, Unit{})), (Unit{}, Unit{})))))), k)

# the word of the pieces, for a lane that is not the first one
def ahead(+q: Nat, +tw: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +f: Fn.Fits(Nat.add(Nat.mul(1n+q, Size(tw)), Size(tw))), +lb: Gc.Le(b, 1n), +hr: S.Vars.has(vs, G.Rel(), Rel(tw)), +hk: S.Vars.has(vs, G.Bank(), Gr.U(b)), +h: Passed(1n+q, tw, vs, bs, ws, cs, v, w)) -> Asked(First.exp(), 0, Gr.U(1n+q), vs, bs, cs):
  +k = Sl.Slice.links(tw)
  +lt = {K.le.trans(1n+First.at(tw, b), Size(tw), Nat.mul(1n+q, Size(tw)), Li.le([b, k], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.k{52n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (lb, Unit{}), {==}), more(q, tw)) : Gc.Le(1n+First.at(tw, b), Nat.mul(1n+q, Size(tw)))}
  first(1n+q, tw, b, Gr.U(1n+q), vs, bs, cs, based(1n+q, tw, vs, bs, ws, cs, v, w, h), hr, hk, beside(1n+q, tw, vs, bs, ws, cs, v, w, First.at(tw, b), f, lt, h))

def quiet() -> Gc.And(Unit, Gc.And(Unit, Unit)):
  (Unit{}, (Unit{}, Unit{}))

# LEMMA: those that are words of its slice, or of the first lane
def words(l: Nat, +tw: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Fn.Fits(Nat.add(Nat.mul(l, Size(tw)), Size(tw))), +fr: Le.Yes(Free(Codes(), js)), +hr: S.Vars.has(vs, G.Rel(), Rel(tw)), hb: Banked(vs), e: Left(l, tw, v, w), +h: Passed(l, tw, vs, bs, ws, cs, v, w), k: L.Stays(L.Words.code(l), Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Words.code(l), Gr.U(l), Me.St{ws, cs}):
  match l hb e:
    case 0n _ Tuple{_, Tuple{_, Tuple{a, Tuple{b, Tuple{c, d}}}}}:
      +c0 = G.Group.slice(L.Words.code(0n))
      Ls.stays(c0, Gr.U(0n), vs, bs, ws, cs, js, r, r2, j, {==}, K.and.l(Ls.Clear(c0, js), Free([G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))], js), codes.rest(js, fr)),
        ((quiet(), mine(0n, tw, 48n, vs, bs, ws, cs, v, w, {==}, hr, h, a)), ((quiet(), mine(0n, tw, 49n, vs, bs, ws, cs, v, w, {==}, hr, h, b)), ((quiet(), mine(0n, tw, 119n, vs, bs, ws, cs, v, w, {==}, hr, h, c)), ((Unit{}, ((quiet(), mine(0n, tw, 100n, vs, bs, ws, cs, v, w, {==}, hr, h, d)), Unit{})), Unit{})))), k)
    case 1n+(+q) Tuple{+b, Tuple{+lb, +hk}} _:
      +c1 = G.Group.slice(L.Words.code(1n))
      Ls.stays(c1, Gr.U(1n+q), vs, bs, ws, cs, js, r, r2, j, {==}, K.and.l(Ls.Clear(c1, js), Free([G.Group.slice(L.Lo.code(1n))], js), codes.last(js, fr)), (Unit{}, (Unit{}, ((Unit{}, ((((Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))), ahead(q, tw, b, vs, bs, ws, cs, v, w, f, lb, hr, hk, h)), Unit{}), Unit{})), Unit{}))), k)

def loose(l: Nat, +js: Vs(), +f: Le.Yes(Free(Codes(), js))) -> Le.Yes(Ls.Clear(G.Group.slice(L.Lo.code(l)), js)):
  match l:
    case 0n:
      {==}
    case 1n+(+q):
      K.and.l(Ls.Clear(G.Group.slice(L.Lo.code(1n)), js), Free(Nil{}, js), K.and.r(Ls.Clear(G.Group.slice(L.Words.code(1n)), js), Free([G.Group.slice(L.Lo.code(1n))], js), codes.last(js, f)))

# LEMMA: where the cells of a lane start
def lo(l: Nat, +tw: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Fn.Fits(Nat.add(Nat.mul(l, Size(tw)), Size(tw))), +fr: Le.Yes(Free(Codes(), js)), +hr: S.Vars.has(vs, G.Rel(), Rel(tw)), hb: Banked(vs), +h: Passed(l, tw, vs, bs, ws, cs, v, w), k: L.Stays(L.Lo.code(l), Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Lo.code(l), Gr.U(l), Me.St{ws, cs}):
  match l hb:
    case 0n _:
      {==}
    case 1n+(+q) Tuple{+b, Tuple{+lb, +hk}}:
      +c1 = G.Group.slice(L.Lo.code(1n))
      Ls.stays(c1, Gr.U(1n+q), vs, bs, ws, cs, js, r, r2, j, {==}, loose(1n, js, fr), ((((((Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))), ahead(q, tw, b, vs, bs, ws, cs, v, w, f, lb, hr, hk, h)), Unit{}), ((Unit{}, Unit{}), Unit{})), Unit{}), Unit{}), k)

def not.bank(+js: Vs(), +f: Le.Yes(Free(Codes(), js))) -> Le.Yes(Free(Nil{}, js)):
  K.and.r(Ls.Clear(G.Group.slice(L.Lo.code(1n)), js), Free(Nil{}, js), K.and.r(Ls.Clear(G.Group.slice(L.Words.code(1n)), js), Free([G.Group.slice(L.Lo.code(1n))], js), codes.last(js, f)))

def long(+vs: Vs(), +ws: Vs(), +js: Vs(), j: J.Sets(vs, ws, js)) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  (+us, (+e, _)) = j
  %Equal.sym(Vs(), ws, Le.Puts(us, vs), e) : {List.length(&2, U32, _) == List.length(&2, U32, vs) : Nat}
  T.puts.len(us, vs)

# LEMMA. h: the lane. js: what the pass sets
def known(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Fn.Fits(Nat.add(Nat.mul(L.Here.l(h), Size(L.Here.two(h))), Size(L.Here.two(h)))), +fr: Le.Yes(Free(Codes(), js)), +hr: S.Vars.has(vs, G.Rel(), Rel(L.Here.two(h))), +hb: Banked(vs),
  +e: Left(L.Here.l(h), L.Here.two(h), v, w), +p: Passed(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w), k: L.Known(h, Me.St{vs, bs}), kl: L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{vs, bs})) -> Gc.And(L.Known(h, Me.St{ws, cs}), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{ws, cs})):
  match k:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, g}}}}:
      +l = L.Here.l(h)
      +tw = L.Here.two(h)
      +nb = {not.bank(js, fr) : Le.Yes(Bool.not(Bt.Numbers.has(js, G.Bank())) && Bool.not(Bt.Numbers.has(js, G.Vars())))}
      ((fixed(l, tw, vs, bs, ws, cs, v, w, js, r, r2, j, f, fr, e, p, a), (words(l, tw, vs, bs, ws, cs, v, w, js, r, r2, j, f, fr, hr, hb, e, p, b),
          (T.sets.stay(vs, ws, js, G.Bank(), Nw.Other(L.Turn.r(L.Here.t(h))), r, K.not.t(Bt.Numbers.has(js, G.Bank()), K.and.l(Bool.not(Bt.Numbers.has(js, G.Bank())), Bool.not(Bt.Numbers.has(js, G.Vars())), nb)), j, c),
            (T.sets.stay(vs, ws, js, G.Vars(), Gr.U(M.Turn.w(L.Here.t(h))), r, K.not.t(Bt.Numbers.has(js, G.Vars()), K.and.r(Bool.not(Bt.Numbers.has(js, G.Bank())), Bool.not(Bt.Numbers.has(js, G.Vars())), nb)), j, d), Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), long(vs, ws, js, j), g))))),
        lo(l, tw, vs, bs, ws, cs, v, w, js, r, r2, j, f, fr, hr, hb, p, kl))
