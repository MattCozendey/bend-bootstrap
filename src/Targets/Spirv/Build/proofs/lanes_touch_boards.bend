# The passes before a lane decides touch only what the deal gives it
# ==================================================================
#
# From the first code to the stage 9 each pass reads the boards (Group.pass of ../../Machine/group.bend): with another stage the lane never comes to 9 (out), as ./lanes_stage_once.bend says of the stages behind it. Such a pass writes no buffer
# and leaves the variables that say where the slice is (on), so what the lane has at the stage 9 it had in all these passes. LEMMA before: so each of them stays in the zones, by ../../Machine/proofs/board_zoned.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sz
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/board_zoned.bend as Bz
import ../../Machine/proofs/control_sites.bend as Ct
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_facts.bend as Kf
import ../../Machine/proofs/constants_set.bend as Cs
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as Ls
import ../../Machine/proofs/width_touched.bend as Wi
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_lane.bend as L
import ./lanes_steps.bend as Rm
import ./lanes_owner_pass.bend as Po
import ./lanes_stage_once.bend as SO
import ./lanes_stay_lane.bend as Sl

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mst() -> Data:
  Maybe<&2, Me.St>

# A code without a write
# ----------------------

def Calm(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Calm(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, a, b, d}:
      Calm(a) && (Calm(b) && Calm(d))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Same(+m: Mm.Buffers, +s: Me.St) -> Data:
  {C.St.bs(s) == m : Mm.Buffers}

def same.on(+m: Mm.Buffers, +cs: Mm.Buffers, +s: Me.St, +e: {cs == m : Mm.Buffers}, h: Same(cs, s)) -> Same(m, s):
  %e : Same(_, s)
  h

def calm(c: Sh.Code, +n: U32, +k: U32, +i: U32, +ws: Vs(), +m: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, ws, m) == Some{s} : Mst()}, +o: Yes(Calm(c))) -> Same(m, s):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{ws, m}, s, h) : Same(m, _)
      {==}
    case Sh.Code.set{+u, +e, +d}:
      X.given(U32, Me.St, Same(m, s), Me.Exp.eval(e, n, ws, m), x => Me.Code.run(d, n, k, i, Me.With(U32, ws, u, 0, x), m), s, h,
        x => p => q => calm(d, n, k, i, Me.With(U32, ws, u, 0, x), m, s, q, o))
    case Sh.Code.put{_, _, _, _}:
      K.ff(Same(m, s), o)
    case Sh.Code.if{+e, +a, +b, +d}:
      +o2 = K.and.r(Calm(a), Calm(b) && Calm(d), o)
      X.given(U32, Me.St, Same(m, s), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => q => C.ran(Same(m, s), Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          +us => +cs => p2 => q2 => same.on(m, cs, s,
            To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m), {cs == m : Mm.Buffers}, Me.St{us, cs}, p2,
              p3 => calm(a, n, k, i, ws, m, Me.St{us, cs}, p3, K.and.l(Calm(a), Calm(b) && Calm(d), o)),
              p3 => calm(b, n, k, i, ws, m, Me.St{us, cs}, p3, K.and.l(Calm(b), Calm(d), o2))),
            calm(d, n, k, i, us, cs, s, q2, K.and.r(Calm(b), Calm(d), o2)))))
    case Sh.Code.switch{_, _, _}:
      K.ff(Same(m, s), o)
    case Sh.Code.case{_, _}:
      K.ff(Same(m, s), o)

# A stage from which the lane does not come to 9
# ----------------------------------------------

# s: a stage from 10 on
def Off(+s: U32) -> Vs():
  [0, 10, 11, 12, s]

def Far(+s: U32) -> Data:
  Gc.And({U32.is_eq(s, 9) == False{} : Bool}, Gc.And({U32.is_eq(s, 0) == False{} : Bool}, {U32.is_lt(s, 9) == False{} : Bool}))

def Is.off(+s: U32, +x: Me.St) -> Data:
  Cs.One(C.St.vs(x), G.Stage(), Off(s))

def turn.sets(+s: U32) -> Yes(Cs.Sets(G.Group.slice(G.Group.turn()), G.Stage(), Off(s))):
  {==}

def decide.sets(+s: U32) -> Yes(Cs.Sets(G.Group.slice(Po.Decides()), G.Stage(), Off(s))):
  {==}

def zero(+s: U32, +n: U32, +x: Me.St, +y: Me.St, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), 0), +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Mst()}, +o: Is.off(s, x)) -> Is.off(s, y):
  +vs = C.St.vs(x)
  +bs = C.St.bs(x)
  Cs.sets(G.Group.slice(G.Group.turn()), G.Stage(), Off(s), n, 0, 0, vs, bs, y, turn.sets(s), Equal.trans(Mst(), T.Code(G.Group.turn(), n, vs, bs), T.Code(G.Group.pass(), n, vs, bs), Some{y},
    Equal.sym(Mst(), T.Code(G.Group.pass(), n, vs, bs), T.Code(G.Group.turn(), n, vs, bs), Po.choose(0, G.V(G.Stage()), Po.Stages(), G.Group.turn(), n, vs, bs, False{}, h, {==})), run), o)

def no.bit(b: Bool, h: {b == False{} : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def not.of(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, True{}, False{}, h)
    case False{}:
      {==}

def far(+s: U32, +r: U32, +n: U32, +x: Me.St, +y: Me.St, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), r), +a: {U32.is_eq(r, 0) == False{} : Bool}, +b: {U32.is_lt(r, 9) == False{} : Bool}, +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Mst()}, +o: Is.off(s, x)) -> Is.off(s, y):
  +vs = C.St.vs(x)
  +bs = C.St.bs(x)
  +e1 = {Po.choose(r, G.V(G.Stage()), Po.Stages(), G.Group.turn(), n, vs, bs, True{}, h, not.of(U32.is_eq(r, 0), a)) : {T.Code(G.Group.pass(), n, vs, bs) == T.Code(Po.Stages(), n, vs, bs) : Mst()}}
  +e2 = {Po.choose(Me.Bit(U32.is_lt(r, 9)), Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Po.Decides(), n, vs, bs, False{}, SO.stage.at(r, vs, n, bs, h), no.bit(U32.is_lt(r, 9), b)) : {T.Code(Po.Stages(), n, vs, bs) == T.Code(Po.Decides(), n, vs, bs) : Mst()}}
  Cs.sets(G.Group.slice(Po.Decides()), G.Stage(), Off(s), n, 0, 0, vs, bs, y, decide.sets(s), Equal.trans(Mst(), T.Code(Po.Decides(), n, vs, bs), T.Code(G.Group.pass(), n, vs, bs), Some{y},
    Equal.sym(Mst(), T.Code(G.Group.pass(), n, vs, bs), T.Code(Po.Decides(), n, vs, bs), Equal.trans(Mst(), T.Code(G.Group.pass(), n, vs, bs), T.Code(Po.Stages(), n, vs, bs), T.Code(Po.Decides(), n, vs, bs), e1, e2)), run), o)

def by.stage(+s: U32, f: Far(s), +r: U32, +n: U32, +x: Me.St, +y: Me.St, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), r), g: Kn.Has(Off(s), r, 0), +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Mst()}, +o: Is.off(s, x)) -> Is.off(s, y):
  match f g:
    case _ Inl{+e}:
      zero(s, n, x, y, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), run, o)
    case _ Inr{Inl{+e}}:
      far(s, 10, n, x, y, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), {==}, {==}, run, o)
    case _ Inr{Inr{Inl{+e}}}:
      far(s, 11, n, x, y, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), {==}, {==}, run, o)
    case _ Inr{Inr{Inr{Inl{+e}}}}:
      far(s, 12, n, x, y, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), {==}, {==}, run, o)
    case Tuple{_, Tuple{+a, +b}} Inr{Inr{Inr{Inr{Inl{+e}}}}}:
      far(s, s, n, x, y, (%Gr.zero.l(s) : Bt.Vars.has(C.St.vs(x), G.Stage(), _); (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h)), a, b, run, o)
    case _ Inr{Inr{Inr{Inr{Inr{z}}}}}:
      Empty.absurd(Is.off(s, y), z)

def off.of(+s: U32, +f: Far(s), +n: U32, +x: Me.St, +y: Me.St, +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Mst()}, +o: Is.off(s, x), h: Is.off(s, x)) -> Is.off(s, y):
  match h:
    case (+r, (+e, +a)):
      by.stage(s, f, r, n, x, y, e, Kf.among(Off(s), r, r, 0, a, Equal.sym(U32, U32.add(0, r), r, Gr.zero.l(r))), run, o)

def offs(j: Nat, +s: U32, +f: Far(s), +n: U32, +x: Me.St, +y: Me.St, +o: Is.off(s, x), h: L.Passes(j, n, x, y)) -> Is.off(s, y):
  match j h:
    case 0n +e:
      %e : Is.off(s, _)
      o
    case 1n+(+i) Tuple{+z, Tuple{Tuple{_, +run}, ps}}:
      offs(i, s, f, n, z, y, off.of(s, f, n, x, z, run, o, o), ps)

def nine.is(+s: U32, +a: Yes(Kn.Among(Off(s), 9))) -> Yes(U32.is_eq(9, s)):
  %K.or.f(U32.is_eq(9, s)) : Yes(_)
  a

def nine.no(-G: Type, +s: U32, f: Far(s), +a: Yes(Kn.Among(Off(s), 9))) -> G:
  match f:
    case Tuple{+n, _}:
      K.ft(G, (%Equal.sym(U32, 9, s, Q.eq.of(9, s, nine.is(s, a))) : {U32.is_eq(_, 9) == False{} : Bool}; n))

def same.word(+m: Maybe<&2, U32>, +a: U32, +b: U32, +e: {m == Some{a} : Maybe<&2, U32>}, +f: {m == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, m, Some{b}, Equal.sym(Maybe<&2, U32>, m, Some{a}, e), f))

def out.of(-G: Type, +s: U32, +f: Far(s), +y: Me.St, +hy: Bt.Vars.has(C.St.vs(y), G.Stage(), 9), o: Is.off(s, y)) -> G:
  match o:
    case (+r, (+e, +a)):
      nine.no(G, s, f, (%same.word(Me.At(U32, C.St.vs(y), G.Stage(), 0), r, 9, e, hy) : Yes(Kn.Among(Off(s), _)); a))

# LEMMA. From such a stage the lane does not come to 9
def out(-G: Type, +j: Nat, +s: U32, +f: Far(s), +n: U32, +x: Me.St, +y: Me.St, +hy: Bt.Vars.has(C.St.vs(y), G.Stage(), 9), +o: Is.off(s, x), +h: L.Passes(j, n, x, y)) -> G:
  out.of(G, s, f, y, hy, offs(j, s, f, n, x, y, o, h))

# The stages on the way to 9
# --------------------------

def Nine(+y: Me.St) -> Data:
  Bt.Vars.has(C.St.vs(y), G.Stage(), 9)

# a pass from x has a stage
def stage.some(m: Maybe<&2, U32>, +n: U32, +x: Me.St, +y: Me.St, +e: {Me.At(U32, C.St.vs(x), G.Stage(), 0) == m : Maybe<&2, U32>}, +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Mst()}) -> Hp.Ex(U32, s => Bt.Vars.has(C.St.vs(x), G.Stage(), s)):
  match m:
    case Some{+s}:
      (s, e)
    case None{}:
      K.none.some(Me.St, Hp.Ex(U32, s => Bt.Vars.has(C.St.vs(x), G.Stage(), s)), y,
        (%e : {Maybe.bind(&2, U32, Me.St, _, v => Me.St.then(Bool.pick(Mst(), U32.is_ne(v, 0), T.Code(Po.Stages(), n, C.St.vs(x), C.St.bs(x)), T.Code(G.Group.turn(), n, C.St.vs(x), C.St.bs(x))), ws => cs => Some{Me.St{ws, cs}})) == Some{y} : Mst()}; run))

def off.one(+s: U32, +x: Me.St, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), s), +a: Yes(Kn.Among(Off(s), s))) -> Is.off(s, x):
  (s, (h, a))

def Goes(+s: U32) -> Data:
  Hp.Ex(Nat, k => Gc.And(Yes(Nat.is_lt(k, 8n)), {s == U32.add(Gr.U(k), 1) : U32}))

def zero.is(+s: U32, +h: {U32.to_nat(s) == 0n : Nat}) -> {s == 0 : U32}:
  %Ct.is.u(s) : {_ == 0 : U32}
  %Equal.sym(Nat, U32.to_nat(s), 0n, h) : {Gr.U(_) == 0 : U32}
  {==}

def up.is(+s: U32, +k: Nat, +h: {U32.to_nat(s) == 1n+k : Nat}) -> {s == U32.add(Gr.U(k), 1) : U32}:
  %Equal.sym(U32, U32.add(Gr.U(k), 1), Gr.U(1n+k), Re.one.more(k)) : {s == _ : U32}
  %h : {s == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(U32.to_nat(s)), s, Ct.is.u(s))

# a stage from 1 to 8
def goes.of(m: Nat, +s: U32, +e: {U32.to_nat(s) == m : Nat}, +nz: {U32.is_eq(s, 0) == False{} : Bool}, +lt: Yes(Nat.is_lt(m, 9n))) -> Goes(s):
  match m:
    case 0n:
      K.ft(Goes(s), (%zero.is(s, e) : {U32.is_eq(_, 0) == False{} : Bool}; nz))
    case 1n+(+k):
      (k, (lt, up.is(s, k, e)))

def goes(+s: U32, +nz: {U32.is_eq(s, 0) == False{} : Bool}, +lt: Yes(U32.is_lt(s, 9))) -> Goes(s):
  goes.of(U32.to_nat(s), s, {==}, nz, Q.lt.nat(s, 9, lt))

def among.self(+s: U32) -> Yes(Kn.Among(Off(s), s)):
  Bo.or.r(U32.is_eq(s, 0), Kn.Among([10, 11, 12, s], s), Bo.or.r(U32.is_eq(s, 10), Kn.Among([11, 12, s], s), Bo.or.r(U32.is_eq(s, 11), Kn.Among([12, s], s), Bo.or.r(U32.is_eq(s, 12), Kn.Among([s], s), Bo.or.l(U32.is_eq(s, s), False{}, Q.eq.same(s))))))

# LEMMA. Which stage it has when it has passes to go until 9
def way(z: Bool, l: Bool, q: Bool, +s: U32, +i: Nat, +n: U32, +x: Me.St, +w: Me.St, +y: Me.St, +hs: Bt.Vars.has(C.St.vs(x), G.Stage(), s), +hy: Nine(y), +ez: {U32.is_eq(s, 0) == z : Bool}, +el: {U32.is_lt(s, 9) == l : Bool}, +eq: {U32.is_eq(s, 9) == q : Bool}, +run: {L.Run(Pa.Pass(), n, x) == Some{w} : Mst()}, +ps: L.Passes(i, n, w, y)) -> Goes(s):
  match z l q:
    case True{} _ _:
      +h0 = {(%Q.eq.of(s, 0, ez) : Bt.Vars.has(C.St.vs(x), G.Stage(), _); hs) : Bt.Vars.has(C.St.vs(x), G.Stage(), 0)}
      out(Goes(s), i, 10, ({==}, ({==}, {==})), n, w, y, hy, zero(10, n, x, w, h0, run, (0, (h0, {==}))), ps)
    case False{} True{} _:
      goes(s, ez, el)
    case False{} False{} True{}:
      +h9 = {(%Q.eq.of(s, 9, eq) : Bt.Vars.has(C.St.vs(x), G.Stage(), _); hs) : Bt.Vars.has(C.St.vs(x), G.Stage(), 9)}
      SO.no.nine(Goes(s), y, hy, SO.lates(i, n, w, y, SO.decided(n, x, w, h9, run), ps))
    case False{} False{} False{}:
      out(Goes(s), i, s, (eq, (ez, el)), n, w, y, hy, far(s, s, n, x, w, hs, ez, el, run, off.one(s, x, hs, among.self(s))), ps)

# One pass over the boards
# ------------------------

# where the slice is
def Slots() -> Vs():
  [G.Base(), G.Rel(), Ma.Two(), G.Bank()]

# y has the variables of x that no such pass sets, as many, and its buffers
def Near(+x: Me.St, +y: Me.St) -> Data:
  Gc.And(To.Kept(Slots(), C.St.vs(x), C.St.vs(y)), Gc.And({List.length(&2, U32, C.St.vs(y)) == List.length(&2, U32, C.St.vs(x)) : Nat}, {C.St.bs(y) == C.St.bs(x) : Mm.Buffers}))

def kept.trans(fs: Vs(), +a: Vs(), +b: Vs(), +c: Vs(), h: To.Kept(fs, a, b), g: To.Kept(fs, b, c)) -> To.Kept(fs, a, c):
  match fs h g:
    case Nil{} _ _:
      Unit{}
    case Con{+v, +rest} Tuple{h0, h1} Tuple{g0, g1}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, a, v, 0), Me.At(U32, b, v, 0), Me.At(U32, c, v, 0), h0, g0), kept.trans(rest, a, b, c, h1, g1))

def near.trans(+x: Me.St, +y: Me.St, +z: Me.St, h: Near(x, y), g: Near(y, z)) -> Near(x, z):
  match h g:
    case Tuple{+a, Tuple{+b, +c}} Tuple{+d, Tuple{+e, +f}}:
      (kept.trans(Slots(), C.St.vs(x), C.St.vs(y), C.St.vs(z), a, d), (Equal.trans(Nat, List.length(&2, U32, C.St.vs(z)), List.length(&2, U32, C.St.vs(y)), List.length(&2, U32, C.St.vs(x)), e, b), Equal.trans(Mm.Buffers, C.St.bs(z), C.St.bs(y), C.St.bs(x), f, c)))

def near.self(+x: Me.St) -> Near(x, x):
  (To.kept.all(Slots(), C.St.vs(x)), ({==}, {==}))

def nz.of(k: Nat, +h: Yes(Nat.is_lt(k, 8n))) -> Gc.And({U32.is_ne(U32.add(Gr.U(k), 1), 0) == True{} : Bool}, {U32.is_ne(Me.Bit(U32.is_lt(U32.add(Gr.U(k), 1), 9)), 0) == True{} : Bool}):
  match k:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n:
      ({==}, {==})
    case 8n++p:
      K.lt.zero(Gc.And({U32.is_ne(U32.add(Gr.U(8n+p), 1), 0) == True{} : Bool}, {U32.is_ne(Me.Bit(U32.is_lt(U32.add(Gr.U(8n+p), 1), 9)), 0) == True{} : Bool}), p, h)

def board.run(+k: Nat, +n: U32, +x: Me.St, nz: Gc.And({U32.is_ne(U32.add(Gr.U(k), 1), 0) == True{} : Bool}, {U32.is_ne(Me.Bit(U32.is_lt(U32.add(Gr.U(k), 1), 9)), 0) == True{} : Bool}), +h: Bt.Vars.has(C.St.vs(x), G.Stage(), U32.add(Gr.U(k), 1))) ->
    {T.Code(G.Board.pass(), n, C.St.vs(x), C.St.bs(x)) == T.Code(G.Group.pass(), n, C.St.vs(x), C.St.bs(x)) : Mst()}:
  match nz:
    case Tuple{+a, +b}:
      +vs = C.St.vs(x)
      +bs = C.St.bs(x)
      +s = U32.add(Gr.U(k), 1)
      Equal.sym(Mst(), T.Code(G.Group.pass(), n, vs, bs), T.Code(G.Board.pass(), n, vs, bs), Equal.trans(Mst(), T.Code(G.Group.pass(), n, vs, bs), T.Code(Po.Stages(), n, vs, bs), T.Code(G.Board.pass(), n, vs, bs), Po.choose(s, G.V(G.Stage()), Po.Stages(), G.Group.turn(), n, vs, bs, True{}, h, a),
        Po.choose(Me.Bit(U32.is_lt(s, 9)), Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Po.Decides(), n, vs, bs, True{}, SO.stage.at(s, vs, n, bs, h), b)))

def near.lens(+n: U32, +x: Me.St, y: Me.St, +r: {T.Code(G.Board.pass(), n, C.St.vs(x), C.St.bs(x)) == Some{y} : Mst()}) -> {List.length(&2, U32, C.St.vs(y)) == List.length(&2, U32, C.St.vs(x)) : Nat}:
  match y:
    case Me.St{+ws, +cs}:
      Le.lens(G.Board.pass(), {==})(n)(C.St.vs(x))(C.St.bs(x))(ws)(cs)(r)

def near.run(+n: U32, +x: Me.St, +y: Me.St, +r: {T.Code(G.Board.pass(), n, C.St.vs(x), C.St.bs(x)) == Some{y} : Mst()}) -> Near(x, y):
  +c = G.Group.slice(G.Board.pass())
  (To.kept(c, n, 0, 0, Slots(), C.St.vs(x), C.St.vs(x), C.St.bs(x), y, r, {==}, To.kept.all(Slots(), C.St.vs(x))), (near.lens(n, x, y, r), calm(c, n, 0, 0, C.St.vs(x), C.St.bs(x), y, r, {==})))

# LEMMA. One pass on the way to 9 leaves these
def near.pass(+k: Nat, +n: U32, +x: Me.St, +y: Me.St, +lt: Yes(Nat.is_lt(k, 8n)), +h: Bt.Vars.has(C.St.vs(x), G.Stage(), U32.add(Gr.U(k), 1)), +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Mst()}) -> Near(x, y):
  near.run(n, x, y, Equal.trans(Mst(), T.Code(G.Board.pass(), n, C.St.vs(x), C.St.bs(x)), T.Code(G.Group.pass(), n, C.St.vs(x), C.St.bs(x)), Some{y}, board.run(k, n, x, nz.of(k, lt), h), run))

# All passes
# ----------

# what a lane has at the stage 9. len: the variables of the machine
def Slice(+two: Nat, +l: Nat, +b: Bool, +y: Me.St) -> Data:
  Gc.And(Gc.And(Bt.Vars.has(C.St.vs(y), G.Base(), Gr.U(Nat.mul(l, Sz.Slice.size(two)))), Gc.And(Bt.Vars.has(C.St.vs(y), G.Rel(), Gr.U(Sz.Slice.links(two))), Gc.And(Bt.Vars.has(C.St.vs(y), Ma.Two(), Gr.U(two)), Bt.Vars.has(C.St.vs(y), G.Bank(), Me.Bit(b))))),
    Gc.And({List.length(&2, U32, C.St.vs(y)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, {Me.Read(C.St.bs(y), 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}))

def back(+x: Me.St, +y: Me.St, +i: U32, +v: U32, +e: {Me.At(U32, C.St.vs(x), i, 0) == Me.At(U32, C.St.vs(y), i, 0) : Maybe<&2, U32>}, +h: Bt.Vars.has(C.St.vs(y), i, v)) -> Bt.Vars.has(C.St.vs(x), i, v):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(x), i, 0), Me.At(U32, C.St.vs(y), i, 0), Some{v}, e, h)

def slice.back(+two: Nat, +l: Nat, +b: Bool, +x: Me.St, +y: Me.St, s: Slice(two, l, b, y), q: Near(x, y)) -> Slice(two, l, b, x):
  match s q:
    case Tuple{Tuple{+a, Tuple{+c, Tuple{+d, +e}}}, Tuple{+f, +g}} Tuple{Tuple{+a1, Tuple{+c1, Tuple{+d1, Tuple{+e1, _}}}}, Tuple{+f1, +g1}}:
      ((back(x, y, G.Base(), Gr.U(Nat.mul(l, Sz.Slice.size(two))), a1, a), (back(x, y, G.Rel(), Gr.U(Sz.Slice.links(two)), c1, c), (back(x, y, Ma.Two(), Gr.U(two), d1, d), back(x, y, G.Bank(), Me.Bit(b), e1, e)))),
        (Equal.trans(Nat, List.length(&2, U32, C.St.vs(x)), List.length(&2, U32, C.St.vs(y)), Nat.add(U32.to_nat(G.Vars()), 2n), Equal.sym(Nat, List.length(&2, U32, C.St.vs(y)), List.length(&2, U32, C.St.vs(x)), f1), f), (%g1 : {Me.Read(_, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}; g)))

# what the deal gives
type Deal is Data:
  Deal{w: U32, code: Nat, arr: Nat, xs: Dd.Places()}

def Zs(+two: Nat, +l: Nat, +b: Bool, d: Deal) -> Zo.Zones():
  match d:
    case Deal{+w, +code, +arr, +xs}:
      Bz.Zs(two, l, b, w, code, arr, xs)

def Fits(+two: Nat, +l: Nat, +b: Bool, +d: Deal) -> Data:
  Gc.And(Ct.Fits(two), Gc.And(Yes(Nat.is_lt(l, 64n)), Wi.Has(Zs(two, l, b, d))))

def has.of(+two: Nat, +l: Nat, +b: Bool, +k: Nat, +x: Me.St, s: Slice(two, l, b, x), +h: Bt.Vars.has(C.St.vs(x), G.Stage(), U32.add(Gr.U(k), 1))) -> Bz.Has(two, l, b, k, C.St.vs(x)):
  match s:
    case Tuple{Tuple{+a, Tuple{+c, Tuple{+d, +e}}}, Tuple{+f, +g}}:
      (Rm.room(C.St.vs(x), f), (a, (c, (d, (e, h)))))

def code.of(+two: Nat, +l: Nat, +b: Bool, +x: Me.St, s: Slice(two, l, b, x)) -> {Me.Read(C.St.bs(x), 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  match s:
    case Tuple{_, Tuple{_, +g}}:
      g

def touches(+two: Nat, +l: Nat, +b: Bool, d: Deal, +k: Nat, +x: Me.St, f: Fits(two, l, b, d), +lt: Yes(Nat.is_lt(k, 8n)), +s: Slice(two, l, b, x), +h: Bt.Vars.has(C.St.vs(x), G.Stage(), U32.add(Gr.U(k), 1))) -> Tt.Touches(Gr.U(l), x, Zs(two, l, b, d)):
  match d f:
    case Deal{+w, +code, +arr, +xs} Tuple{+f1, Tuple{+f2, +f3}}:
      Bz.pass(two, l, b, w, code, arr, xs, k, C.St.vs(x), C.St.bs(x), f1, f2, lt, f3, code.of(two, l, b, x, s), has.of(two, l, b, k, x, s, h))

def Before(+two: Nat, +l: Nat, +b: Bool, +d: Deal, +j: Nat, +x: Me.St, +y: Me.St) -> Data:
  Gc.And(Near(x, y), Sl.Within(j, Gr.U(l), x, y, Zs(two, l, b, d)))

def joined(+two: Nat, +l: Nat, +b: Bool, +d: Deal, +i: Nat, +x: Me.St, +z: Me.St, +y: Me.St, +f: Fits(two, l, b, d), +s: Slice(two, l, b, y), +k: Nat, +lt: Yes(Nat.is_lt(k, 8n)), +h: Bt.Vars.has(C.St.vs(x), G.Stage(), U32.add(Gr.U(k), 1)), +p: L.Pass(Gr.U(l), x, z), +run: {L.Run(Pa.Pass(), Gr.U(l), x) == Some{z} : Mst()}, m: Before(two, l, b, d, i, z, y)) -> Before(two, l, b, d, 1n+i, x, y):
  match m:
    case Tuple{+q, more}:
      +r = near.trans(x, z, y, near.pass(k, Gr.U(l), x, z, lt, h, run), q)
      (r, (z, ((touches(two, l, b, d, k, x, f, lt, slice.back(two, l, b, x, y, s, r), h), p), more)))

def stepped(+two: Nat, +l: Nat, +b: Bool, +d: Deal, +i: Nat, +x: Me.St, +z: Me.St, +y: Me.St, +f: Fits(two, l, b, d), +s: Slice(two, l, b, y), +t: U32, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), t), +p: L.Pass(Gr.U(l), x, z), +run: {L.Run(Pa.Pass(), Gr.U(l), x) == Some{z} : Mst()}, g: Goes(t), m: Before(two, l, b, d, i, z, y)) -> Before(two, l, b, d, 1n+i, x, y):
  match g:
    case (+k, (+lt, +e)):
      joined(two, l, b, d, i, x, z, y, f, s, k, lt, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), p, run, m)

def step.at(+two: Nat, +l: Nat, +b: Bool, +d: Deal, +i: Nat, +x: Me.St, +z: Me.St, +y: Me.St, +f: Fits(two, l, b, d), +s: Slice(two, l, b, y), +hy: Nine(y), +p: L.Pass(Gr.U(l), x, z), +run: {L.Run(Pa.Pass(), Gr.U(l), x) == Some{z} : Mst()}, +ps: L.Passes(i, Gr.U(l), z, y), o: Hp.Ex(U32, t => Bt.Vars.has(C.St.vs(x), G.Stage(), t)), m: Before(two, l, b, d, i, z, y)) -> Before(two, l, b, d, 1n+i, x, y):
  match o:
    case (+t, +h):
      stepped(two, l, b, d, i, x, z, y, f, s, t, h, p, run, way(U32.is_eq(t, 0), U32.is_lt(t, 9), U32.is_eq(t, 9), t, i, Gr.U(l), x, z, y, h, hy, {==}, {==}, {==}, run, ps), m)

# LEMMA. All passes until the lane decides
def before(j: Nat, +two: Nat, +l: Nat, +b: Bool, +d: Deal, +x: Me.St, +y: Me.St, +f: Fits(two, l, b, d), +s: Slice(two, l, b, y), +hy: Nine(y), h: L.Passes(j, Gr.U(l), x, y)) -> Before(two, l, b, d, j, x, y):
  match j h:
    case 0n +e:
      ((%e : Near(x, _); near.self(x)), e)
    case 1n+(+i) Tuple{+z, Tuple{Tuple{+t, +run}, +ps}}:
      step.at(two, l, b, d, i, x, z, y, f, s, hy, (t, run), run, ps, stage.some(Me.At(U32, C.St.vs(x), G.Stage(), 0), Gr.U(l), x, z, {==}, run), before(i, two, l, b, d, z, y, f, s, hy, ps))
