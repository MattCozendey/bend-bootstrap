# The whole row of a role
# =======================
#
# Written by mkrowline.py. The answers that the role waits for come first, then the new calls, then the other answers, then the calls that nobody needs. What has no
# room stays in its queue.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./rows.bend as R
import ./line.bend as Ln

import ../../nest.bend as Ne
import ./tables.bend as Tb
import ./sees.bend as Se
import ./fresh.bend as Fh
import ./row_a.bend as Pa0
import ./row_s.bend as Ps0
import ./row_c.bend as Pc0
import ./row_f.bend as Pf0
import ./keep.bend as Kp
import ./row_start.bend as Rw
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra
import ./row_cancel.bend as Ca
import ./row_submit.bend as Su

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# One call is looked at
# ---------------------

def ok.row(+f: R.Fix, +x: L.Line, +row: I.Row, +row2: I.Row, x1: Ln.Ok(f, x, row), g: St.Spots(L.Line.link(x), R.mid(f, L.Line.is_over(x), row), Nil{}) -> St.Spots(L.Line.link(x), R.mid(f, L.Line.is_over(x), row2), Nil{})) -> Ln.Ok(f, x, row2):
  match x x1:
    case L.Line{+l, +rev, +room, +over} Tuple{+u, Tuple{+cs, Tuple{e, Tuple{hold, Tuple{tok, Tuple{+k, r}}}}}}:
      Tuple{u, Tuple{cs, Tuple{e, Tuple{hold, Tuple{tok, Tuple{R.keeps.row(f, l, over, row, over, row2, k, g(Fr.fine.spots(l, R.mid(f, over, row), Nil{}, 0n, 0n, R.keeps.fine(f, l, over, row, k)))), r}}}}}}

def not.more(a: Bool, b: Bool, c: Bool, -d: Bool, h: So(Bool.not(a && (b && c)))) -> So(Bool.not(a && (b && (c && d)))):
  match a b c:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      K.ff(So(Bool.not(d)), h)

def or.r2(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def pop.first(+f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), h: Rh.Told(L.Line.link(x), c, R.Fix.w(f)), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, qc, Con{c, r}})) -> Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, qc, r}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      ok.row(f, L.Line{l, rev, room, over}, I.Row{R.Fix.w(f), qa, qs, qc, Con{c, r}}, I.Row{R.Fix.w(f), qa, qs, qc, r}, x1, +old => Pf0.row_f(l, R.Fix.d(f), R.Fix.g(f), R.Fix.w(f), c, qa, qs, qc, r, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), old, or.r2(I.x.over(I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{I.Row{R.Fix.w(f), qa, qs, qc, Con{c, r}}}}}, R.Fix.w(f)), Bool.not(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && (Bool.not(I.c.silent(l, c)) && I.s.awaits(l, R.Fix.w(f), c)))), not.more(I.c.open(l, c), I.c.from(l, c, R.Fix.w(f)), Bool.not(I.c.silent(l, c)), I.s.awaits(l, R.Fix.w(f), c), h))))

def pop.submit(+f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Su.Known(L.Line.link(x), c, R.Fix.w(f)), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, Con{c, r}, qc, qf})) -> Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, r, qc, qf}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      ok.row(f, L.Line{l, rev, room, over}, I.Row{R.Fix.w(f), qa, Con{c, r}, qc, qf}, I.Row{R.Fix.w(f), qa, r, qc, qf}, x1, +old => Ps0.row_s(l, R.Fix.d(f), R.Fix.g(f), R.Fix.w(f), c, qa, r, qc, qf, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), old, h))

def pop.answer(+f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Rh.Told(L.Line.link(x), c, R.Fix.w(f)), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), Con{c, r}, qs, qc, qf})) -> Ln.Ok(f, x, I.Row{R.Fix.w(f), r, qs, qc, qf}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      ok.row(f, L.Line{l, rev, room, over}, I.Row{R.Fix.w(f), Con{c, r}, qs, qc, qf}, I.Row{R.Fix.w(f), r, qs, qc, qf}, x1, +old => Pa0.row_a(l, R.Fix.d(f), R.Fix.g(f), R.Fix.w(f), c, r, qs, qc, qf, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), old, h))

def pop.cancel(+f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), h: Ca.Kept(L.Line.link(x), c, R.Fix.w(f)), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, Con{c, r}, qf})) -> Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, r, qf}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      ok.row(f, L.Line{l, rev, room, over}, I.Row{R.Fix.w(f), qa, qs, Con{c, r}, qf}, I.Row{R.Fix.w(f), qa, qs, r, qf}, x1, +old => Pc0.row_c(l, R.Fix.d(f), R.Fix.g(f), R.Fix.w(f), c, qa, qs, r, qf, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), old, h))

# All of a queue
# --------------

# what is left has no room after what is there
def Full(-y: L.Line, r: L.Us()) -> Data:
  match r:
    case Nil{}:
      Unit
    case Con{_, _}:
      {L.Line.is_empty(y) == False{} : Bool}

def so.then(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a, b)), g: So(Tt.so(b, c))) -> So(Tt.so(a, c)):
  match a b:
    case False{} _:
      {==}
    case True{} True{}:
      g
    case True{} False{}:
      K.ff(So(c), h)

def grows.then(+x: L.Line, +y: L.Line, +z: L.Line, +w: L.Who, a: Ra.Grows(x, y, w), b: Ra.Grows(y, z, w)) -> Ra.Grows(x, z, w):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      Tuple{so.then(L.Line.is_over(x), L.Line.is_over(y), L.Line.is_over(z), a1, b1), so.then(Ra.can(x, w), Ra.can(y, w), Ra.can(z, w), a2, b2)}

# the queues of w stay, but for what comes late
def Young(-x: L.Line, -y: L.Line, -w: L.Who) -> Data:
  Fh.Same(L.Line.link(x), L.Line.link(y), w)

def ends.any(s: L.Side, +c: U32, h: So(L.Wait.is_any(L.Side.wait(s)))) -> So(L.Side.ends(s, c)):
  match s h:
    case L.Side{+v0, +k0, +o0, +w0, +n0, L.Wait.any{}, +a0, +r0, +d0, +u0, +f0, +q0, +b0, +x0} _:
      {==}
    case L.Side{+v0, +k0, +o0, +w0, +n0, L.Wait.none{}, +a0, +r0, +d0, +u0, +f0, +q0, +b0, +x0} e:
      K.ff(So(L.Dict.has(~Unit, a0, c)), e)
    case L.Side{+v0, +k0, +o0, +w0, +n0, L.Wait.user{}, +a0, +r0, +d0, +u0, +f0, +q0, +b0, +x0} e:
      K.ff(So(L.Dict.has(~Unit, a0, c)), e)
    case L.Side{+v0, +k0, +o0, +w0, +n0, L.Wait.named{_, _}, +a0, +r0, +d0, +u0, +f0, +q0, +b0, +x0} e:
      K.ff(So(L.Dict.has(~Unit, a0, c)), e)

def ends.awaits(s: L.Side, +c: U32, h: So(L.Dict.has(~Unit, L.Side.awaits(s), c))) -> So(L.Side.ends(s, c)):
  match s h:
    case L.Side{v0, k0, o0, w0, n0, L.Wait.any{}, a0, r0, d0, u0, f0, q0, b0, x0} _:
      {==}
    case L.Side{v0, k0, o0, w0, n0, L.Wait.none{}, a0, r0, d0, u0, f0, q0, b0, x0} e:
      e
    case L.Side{v0, k0, o0, w0, n0, L.Wait.user{}, a0, r0, d0, u0, f0, q0, b0, x0} e:
      e
    case L.Side{v0, k0, o0, w0, n0, L.Wait.named{_, _}, a0, r0, d0, u0, f0, q0, b0, x0} e:
      e

def or.map2(a: Bool, -b: Bool, -c: Bool, h: So(a || b), g: So(b) -> So(c)) -> So(a || c):
  match a:
    case True{}:
      {==}
    case False{}:
      g(h)

def so.always(a: Bool, -b: Bool, h: So(b)) -> So(Tt.so(a, b)):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def left.is(a: Bool, -b: Bool, h: So(a)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(So(b), h)

# g: after a look at a queue. x: before it
def Went.first(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us()) -> Type:
  match g:
    case L.Went{+y, +r}:
      Ln.Ok(f, y, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, r, tl)}) & K.P2(Full(y, r), K.P2(Ra.Grows(x, y, R.Fix.w(f)), Young(x, y, R.Fix.w(f))))

def then.first(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), h: Ra.Grows(x, z, R.Fix.w(f)), y: Young(x, z, R.Fix.w(f)), s: Went.first(f, g, z, tl, qa, qs, qc)) -> Went.first(f, g, x, tl, qa, qs, qc):
  match g s:
    case L.Went{+v, +r} Tuple{a, Tuple{b, Tuple{c, d}}}:
      Tuple{a, Tuple{b, Tuple{grows.then(x, z, v, R.Fix.w(f), h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), R.Fix.w(f), y, d)}}}

def row.first(+f: R.Fix, +over: Bool, +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), +c: U32, +r: L.Us()) -> So(I.x.row_f(I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{I.Row{R.Fix.w(f), qa, qs, qc, Con{c, r}}}}}, R.Fix.w(f), c)):
  %Equal.sym(Bool, L.Who.is_same(R.Fix.w(f), R.Fix.w(f)), True{}, At.who.refl(R.Fix.w(f))) : So(_ && I.has(Con{c, r}, c))
  %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : So(_ || I.has(r, c))
  {==}

def one.first.at(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +old: St.Spots(l, R.mid(f, over, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}), Nil{}), x1: Ln.Ok(f, L.Line{l, rev, room, over}, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)})) -> Ra.Did(z => Ra.Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.one(L.What.answer{}, R.Fix.w(f), L.Line{l, rev, room, over}, c), L.Line{l, rev, room, over}, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}):
  Ra.answer(I.call(l, c), f, l, rev, room, over, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}, c, {==}, hw, so.always(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), Wt.or.r(over, L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), ends.awaits(L.Link.side(l, R.Fix.w(f)), c, Tt.so.get(I.s.first(l, R.Fix.w(f), c) || I.x.row_f(I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}}}}, R.Fix.w(f), c), I.s.awaits(l, R.Fix.w(f), c), Wt.or.r(I.s.first(l, R.Fix.w(f), c), I.x.row_f(I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}}}}, R.Fix.w(f), c), row.first(f, over, qa, qs, qc, c, List.append(&2, U32, r, tl))), Ge.firsts(l, R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}}}}, old, R.Fix.w(f), c, 0, 0))))), x1)

def one.first(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)})) -> Ra.Did(z => Ra.Next(x, z, c, R.Fix.w(f)), f, L.Line.one(L.What.answer{}, R.Fix.w(f), x, c), x, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      Su.with.keeps(f, l, rev, room, over, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}, x1, Ra.Did(z => Ra.Next(L.Line{l, rev, room, over}, z, c, R.Fix.w(f)), f, L.Line.one(L.What.answer{}, R.Fix.w(f), L.Line{l, rev, room, over}, c), L.Line{l, rev, room, over}, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}), +k => x2 => one.first.at(f, l, rev, room, over, c, r, tl, qa, qs, qc, hw, Fr.fine.spots(l, R.mid(f, over, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}), Nil{}, 0n, 0n, R.keeps.fine(f, l, over, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}, k)), x2))

def next.first(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), h: Ra.Did(z => Ra.Next(x, z, c, R.Fix.w(f)), f, m, x, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}), y: Fh.Step(x, m, R.Fix.w(f)), ih: @+z: L.Line -> Ra.Grows(x, z, R.Fix.w(f)) -> Ln.Ok(f, z, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, r, tl)}) -> Went.first(f, L.Line.go(r, L.What.answer{}, R.Fix.w(f), z), z, tl, qa, qs, qc)) ->
  Went.first(f, L.Went.next(m, x, Con{c, r}, z => L.Line.go(r, L.What.answer{}, R.Fix.w(f), z)), x, tl, qa, qs, qc):
  match m h y:
    case None{} Tuple{a, b} _:
      Tuple{a, Tuple{b, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}}
    case Some{+z} Tuple{a, Tuple{b, +g}} +y1:
      then.first(f, L.Line.go(r, L.What.answer{}, R.Fix.w(f), z), x, z, tl, qa, qs, qc, g, y1, ih(z)(g)(pop.first(f, z, c, List.append(&2, U32, r, tl), qa, qs, qc, b, a)))

def go.first(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, qc, List.append(&2, U32, cs, tl)})) -> Went.first(f, L.Line.go(cs, L.What.answer{}, R.Fix.w(f), x), x, tl, qa, qs, qc):
  match cs:
    case Nil{}:
      Tuple{x1, Tuple{Unit{}, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}}
    case Con{+c, +r}:
      next.first(L.Line.one(L.What.answer{}, R.Fix.w(f), x, c), f, x, c, r, tl, qa, qs, qc, one.first(f, x, c, r, tl, qa, qs, qc, hw, hm, x1), Fh.one(L.What.answer{}, R.Fix.w(f), x, c, R.Fix.w(f)),
        +z => h2 => y => go.first(r, f, z, tl, qa, qs, qc, hw, hm, y))

# g: after a look at a queue. x: before it
def Went.submit(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us()) -> Type:
  match g:
    case L.Went{+y, +r}:
      Ln.Ok(f, y, I.Row{R.Fix.w(f), qa, List.append(&2, U32, r, tl), qc, qf}) & K.P2(Full(y, r), K.P2(Ra.Grows(x, y, R.Fix.w(f)), Young(x, y, R.Fix.w(f))))

def then.submit(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Ra.Grows(x, z, R.Fix.w(f)), y: Young(x, z, R.Fix.w(f)), s: Went.submit(f, g, z, tl, qa, qc, qf)) -> Went.submit(f, g, x, tl, qa, qc, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, Tuple{b, Tuple{c, d}}}:
      Tuple{a, Tuple{b, Tuple{grows.then(x, z, v, R.Fix.w(f), h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), R.Fix.w(f), y, d)}}}

def one.submit(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, List.append(&2, U32, Con{c, r}, tl), qc, qf})) -> Ra.Did(z => Su.Next(x, z, c, R.Fix.w(f)), f, L.Line.one(L.What.submit{}, R.Fix.w(f), x, c), x, I.Row{R.Fix.w(f), qa, List.append(&2, U32, Con{c, r}, tl), qc, qf}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      Su.submit(I.call(l, c), f, l, rev, room, over, I.Row{R.Fix.w(f), qa, List.append(&2, U32, Con{c, r}, tl), qc, qf}, c, hm, {==}, hw, x1)

def next.submit(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Ra.Did(z => Su.Next(x, z, c, R.Fix.w(f)), f, m, x, I.Row{R.Fix.w(f), qa, List.append(&2, U32, Con{c, r}, tl), qc, qf}), y: Fh.Step(x, m, R.Fix.w(f)), ih: @+z: L.Line -> Ra.Grows(x, z, R.Fix.w(f)) -> Ln.Ok(f, z, I.Row{R.Fix.w(f), qa, List.append(&2, U32, r, tl), qc, qf}) -> Went.submit(f, L.Line.go(r, L.What.submit{}, R.Fix.w(f), z), z, tl, qa, qc, qf)) ->
  Went.submit(f, L.Went.next(m, x, Con{c, r}, z => L.Line.go(r, L.What.submit{}, R.Fix.w(f), z)), x, tl, qa, qc, qf):
  match m h y:
    case None{} Tuple{a, b} _:
      Tuple{a, Tuple{b, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}}
    case Some{+z} Tuple{a, Tuple{b, +g}} +y1:
      then.submit(f, L.Line.go(r, L.What.submit{}, R.Fix.w(f), z), x, z, tl, qa, qc, qf, g, y1, ih(z)(g)(pop.submit(f, z, c, List.append(&2, U32, r, tl), qa, qc, qf, b, a)))

def go.submit(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, List.append(&2, U32, cs, tl), qc, qf})) -> Went.submit(f, L.Line.go(cs, L.What.submit{}, R.Fix.w(f), x), x, tl, qa, qc, qf):
  match cs:
    case Nil{}:
      Tuple{x1, Tuple{Unit{}, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}}
    case Con{+c, +r}:
      next.submit(L.Line.one(L.What.submit{}, R.Fix.w(f), x, c), f, x, c, r, tl, qa, qc, qf, one.submit(f, x, c, r, tl, qa, qc, qf, hw, hm, x1), Fh.one(L.What.submit{}, R.Fix.w(f), x, c, R.Fix.w(f)),
        +z => h2 => y => go.submit(r, f, z, tl, qa, qc, qf, hw, hm, y))

def Taken.submit(+f: R.Fix, t: L.Taken, +x: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us()) -> Type:
  match t:
    case L.Taken{+y, +q}:
      Ln.Ok(f, y, I.Row{R.Fix.w(f), qa, Rw.order(q), qc, qf}) & K.P2(Ra.Grows(x, y, R.Fix.w(f)), Young(x, y, R.Fix.w(f)))

def done.submit(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Ra.Grows(x, z, R.Fix.w(f)), y: Young(x, z, R.Fix.w(f)), s: Went.submit(f, g, z, Nil{}, qa, qc, qf)) -> Taken.submit(f, L.Went.done(g), x, qa, qc, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, Tuple{_, Tuple{c, d}}}:
      Tuple{a, Tuple{grows.then(x, z, v, R.Fix.w(f), h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), R.Fix.w(f), y, d)}}

def late.submit(+f: R.Fix, g: L.Went, +late: L.Us(), +x: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), s: Went.submit(f, g, x, List.reverse(&2, U32, late), qa, qc, qf)) -> Taken.submit(f, L.Went.late(g, late, L.What.submit{}, R.Fix.w(f)), x, qa, qc, qf):
  match g s:
    case L.Went{+v, Nil{}} Tuple{a, Tuple{_, Tuple{+c, d}}}:
      done.submit(f, L.Line.go(List.reverse(&2, U32, late), L.What.submit{}, R.Fix.w(f), v), x, v, qa, qc, qf, c, d, go.submit(List.reverse(&2, U32, late), f, v, Nil{}, qa, qc, qf, hw, hm, (%Equal.sym(L.Us(), List.append(&2, U32, List.reverse(&2, U32, late), Nil{}), List.reverse(&2, U32, late), K.app.nil(U32, List.reverse(&2, U32, late))) : Ln.Ok(f, v, I.Row{R.Fix.w(f), qa, _, qc, qf}); a)))
    case L.Went{+v, Con{+c0, +r}} Tuple{a, Tuple{_, Tuple{c, d}}}:
      Tuple{a, Tuple{c, d}}

def queue.submit(+q: L.Queue, +f: R.Fix, +x: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, Rw.order(q), qc, qf})) -> Taken.submit(f, L.Line.queue(q, x, L.What.submit{}, R.Fix.w(f)), x, qa, qc, qf):
  match q:
    case L.Queue{+todo, +late}:
      late.submit(f, L.Line.go(todo, L.What.submit{}, R.Fix.w(f), x), late, x, qa, qc, qf, hw, hm, go.submit(todo, f, x, List.reverse(&2, U32, late), qa, qc, qf, hw, hm, x1))

# g: after a look at a queue. x: before it
def Went.answer(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us()) -> Type:
  match g:
    case L.Went{+y, +r}:
      Ln.Ok(f, y, I.Row{R.Fix.w(f), List.append(&2, U32, r, tl), qs, qc, qf}) & K.P2(Full(y, r), K.P2(Ra.Grows(x, y, R.Fix.w(f)), Young(x, y, R.Fix.w(f))))

def then.answer(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Ra.Grows(x, z, R.Fix.w(f)), y: Young(x, z, R.Fix.w(f)), s: Went.answer(f, g, z, tl, qs, qc, qf)) -> Went.answer(f, g, x, tl, qs, qc, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, Tuple{b, Tuple{c, d}}}:
      Tuple{a, Tuple{b, Tuple{grows.then(x, z, v, R.Fix.w(f), h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), R.Fix.w(f), y, d)}}}

def one.answer(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +ga: So(Ra.can(x, R.Fix.w(f))), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), List.append(&2, U32, Con{c, r}, tl), qs, qc, qf})) -> Ra.Did(z => Ra.Next(x, z, c, R.Fix.w(f)), f, L.Line.one(L.What.answer{}, R.Fix.w(f), x, c), x, I.Row{R.Fix.w(f), List.append(&2, U32, Con{c, r}, tl), qs, qc, qf}):
  match x ga:
    case L.Line{+l, +rev, +room, +over} +ga:
      Ra.answer(I.call(l, c), f, l, rev, room, over, I.Row{R.Fix.w(f), List.append(&2, U32, Con{c, r}, tl), qs, qc, qf}, c, {==}, hw, so.always(I.c.open(l, c) && (I.c.from(l, c, R.Fix.w(f)) && Bool.not(I.c.silent(l, c))), over || L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), or.map2(over, L.Wait.is_any(L.Side.wait(L.Link.side(l, R.Fix.w(f)))), L.Side.ends(L.Link.side(l, R.Fix.w(f)), c), ga, e => ends.any(L.Link.side(l, R.Fix.w(f)), c, e))), x1)

def gate.answer(+f: R.Fix, +x: L.Line, +z: L.Line, g: Ra.Grows(x, z, R.Fix.w(f)), +ga: So(Ra.can(x, R.Fix.w(f)))) -> So(Ra.can(z, R.Fix.w(f))):
  match g:
    case Tuple{a, b}:
      Tt.so.get(Ra.can(x, R.Fix.w(f)), Ra.can(z, R.Fix.w(f)), ga, b)

def next.answer(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Ra.Did(z => Ra.Next(x, z, c, R.Fix.w(f)), f, m, x, I.Row{R.Fix.w(f), List.append(&2, U32, Con{c, r}, tl), qs, qc, qf}), y: Fh.Step(x, m, R.Fix.w(f)), ih: @+z: L.Line -> Ra.Grows(x, z, R.Fix.w(f)) -> Ln.Ok(f, z, I.Row{R.Fix.w(f), List.append(&2, U32, r, tl), qs, qc, qf}) -> Went.answer(f, L.Line.go(r, L.What.answer{}, R.Fix.w(f), z), z, tl, qs, qc, qf)) ->
  Went.answer(f, L.Went.next(m, x, Con{c, r}, z => L.Line.go(r, L.What.answer{}, R.Fix.w(f), z)), x, tl, qs, qc, qf):
  match m h y:
    case None{} Tuple{a, b} _:
      Tuple{a, Tuple{b, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}}
    case Some{+z} Tuple{a, Tuple{b, +g}} +y1:
      then.answer(f, L.Line.go(r, L.What.answer{}, R.Fix.w(f), z), x, z, tl, qs, qc, qf, g, y1, ih(z)(g)(pop.answer(f, z, c, List.append(&2, U32, r, tl), qs, qc, qf, b, a)))

def go.answer(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +ga: So(Ra.can(x, R.Fix.w(f))), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), List.append(&2, U32, cs, tl), qs, qc, qf})) -> Went.answer(f, L.Line.go(cs, L.What.answer{}, R.Fix.w(f), x), x, tl, qs, qc, qf):
  match cs:
    case Nil{}:
      Tuple{x1, Tuple{Unit{}, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}}
    case Con{+c, +r}:
      next.answer(L.Line.one(L.What.answer{}, R.Fix.w(f), x, c), f, x, c, r, tl, qs, qc, qf, one.answer(f, x, c, r, tl, qs, qc, qf, hw, hm, ga, x1), Fh.one(L.What.answer{}, R.Fix.w(f), x, c, R.Fix.w(f)),
        +z => h2 => y => go.answer(r, f, z, tl, qs, qc, qf, hw, hm, gate.answer(f, x, z, h2, ga), y))

def Taken.answer(+f: R.Fix, t: L.Taken, +x: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us()) -> Type:
  match t:
    case L.Taken{+y, +q}:
      Ln.Ok(f, y, I.Row{R.Fix.w(f), Rw.order(q), qs, qc, qf}) & K.P2(Ra.Grows(x, y, R.Fix.w(f)), Young(x, y, R.Fix.w(f)))

def done.answer(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Ra.Grows(x, z, R.Fix.w(f)), y: Young(x, z, R.Fix.w(f)), s: Went.answer(f, g, z, Nil{}, qs, qc, qf)) -> Taken.answer(f, L.Went.done(g), x, qs, qc, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, Tuple{_, Tuple{c, d}}}:
      Tuple{a, Tuple{grows.then(x, z, v, R.Fix.w(f), h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), R.Fix.w(f), y, d)}}

def late.answer(+f: R.Fix, g: L.Went, +late: L.Us(), +x: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +ga: So(Ra.can(x, R.Fix.w(f))), s: Went.answer(f, g, x, List.reverse(&2, U32, late), qs, qc, qf)) -> Taken.answer(f, L.Went.late(g, late, L.What.answer{}, R.Fix.w(f)), x, qs, qc, qf):
  match g s:
    case L.Went{+v, Nil{}} Tuple{a, Tuple{_, Tuple{+c, d}}}:
      done.answer(f, L.Line.go(List.reverse(&2, U32, late), L.What.answer{}, R.Fix.w(f), v), x, v, qs, qc, qf, c, d, go.answer(List.reverse(&2, U32, late), f, v, Nil{}, qs, qc, qf, hw, hm, gate.answer(f, x, v, c, ga), (%Equal.sym(L.Us(), List.append(&2, U32, List.reverse(&2, U32, late), Nil{}), List.reverse(&2, U32, late), K.app.nil(U32, List.reverse(&2, U32, late))) : Ln.Ok(f, v, I.Row{R.Fix.w(f), _, qs, qc, qf}); a)))
    case L.Went{+v, Con{+c0, +r}} Tuple{a, Tuple{_, Tuple{c, d}}}:
      Tuple{a, Tuple{c, d}}

def queue.answer(+q: L.Queue, +f: R.Fix, +x: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +ga: So(Ra.can(x, R.Fix.w(f))), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), Rw.order(q), qs, qc, qf})) -> Taken.answer(f, L.Line.queue(q, x, L.What.answer{}, R.Fix.w(f)), x, qs, qc, qf):
  match q:
    case L.Queue{+todo, +late}:
      late.answer(f, L.Line.go(todo, L.What.answer{}, R.Fix.w(f), x), late, x, qs, qc, qf, hw, hm, ga, go.answer(todo, f, x, List.reverse(&2, U32, late), qs, qc, qf, hw, hm, ga, x1))

def queue.if.answer(b: Bool, +q: L.Queue, +f: R.Fix, +x: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +e: {Ra.can(x, R.Fix.w(f)) == b : Bool}, x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), Rw.order(q), qs, qc, qf})) -> Taken.answer(f, L.Line.queue.if(b, q, x, L.What.answer{}, R.Fix.w(f)), x, qs, qc, qf):
  match b:
    case True{}:
      queue.answer(q, f, x, qs, qc, qf, hw, hm, e, x1)
    case False{}:
      Tuple{x1, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}

# g: after a look at a queue. x: before it
def Went.cancel(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us()) -> Type:
  match g:
    case L.Went{+y, +r}:
      Ln.Ok(f, y, I.Row{R.Fix.w(f), qa, qs, List.append(&2, U32, r, tl), qf}) & K.P2(Full(y, r), K.P2(Ra.Grows(x, y, R.Fix.w(f)), Young(x, y, R.Fix.w(f))))

def then.cancel(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), h: Ra.Grows(x, z, R.Fix.w(f)), y: Young(x, z, R.Fix.w(f)), s: Went.cancel(f, g, z, tl, qa, qs, qf)) -> Went.cancel(f, g, x, tl, qa, qs, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, Tuple{b, Tuple{c, d}}}:
      Tuple{a, Tuple{b, Tuple{grows.then(x, z, v, R.Fix.w(f), h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), R.Fix.w(f), y, d)}}}

def one.cancel(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), ga: {L.Line.is_over(x) == True{} : Bool}, x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, List.append(&2, U32, Con{c, r}, tl), qf})) -> Ra.Did(z => Ca.Next(x, z, c, R.Fix.w(f)), f, L.Line.one(L.What.cancel{}, R.Fix.w(f), x, c), x, I.Row{R.Fix.w(f), qa, qs, List.append(&2, U32, Con{c, r}, tl), qf}):
  match x ga:
    case L.Line{+l, +rev, +room, True{}} _:
      Ca.cancel(I.call(l, c), f, l, rev, room, I.Row{R.Fix.w(f), qa, qs, List.append(&2, U32, Con{c, r}, tl), qf}, c, hm, {==}, x1)
    case L.Line{+l, +rev, +room, False{}} e:
      K.ff(Ra.Did(z => Ca.Next(L.Line{l, rev, room, False{}}, z, c, R.Fix.w(f)), f, L.Line.one(L.What.cancel{}, R.Fix.w(f), L.Line{l, rev, room, False{}}, c), L.Line{l, rev, room, False{}}, I.Row{R.Fix.w(f), qa, qs, List.append(&2, U32, Con{c, r}, tl), qf}), e)

def gate.cancel(+f: R.Fix, +x: L.Line, +z: L.Line, g: Ra.Grows(x, z, R.Fix.w(f)), +ga: {L.Line.is_over(x) == True{} : Bool}) -> {L.Line.is_over(z) == True{} : Bool}:
  match g:
    case Tuple{a, b}:
      Tt.so.get(L.Line.is_over(x), L.Line.is_over(z), ga, a)

def next.cancel(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), h: Ra.Did(z => Ca.Next(x, z, c, R.Fix.w(f)), f, m, x, I.Row{R.Fix.w(f), qa, qs, List.append(&2, U32, Con{c, r}, tl), qf}), y: Fh.Step(x, m, R.Fix.w(f)), ih: @+z: L.Line -> Ra.Grows(x, z, R.Fix.w(f)) -> Ln.Ok(f, z, I.Row{R.Fix.w(f), qa, qs, List.append(&2, U32, r, tl), qf}) -> Went.cancel(f, L.Line.go(r, L.What.cancel{}, R.Fix.w(f), z), z, tl, qa, qs, qf)) ->
  Went.cancel(f, L.Went.next(m, x, Con{c, r}, z => L.Line.go(r, L.What.cancel{}, R.Fix.w(f), z)), x, tl, qa, qs, qf):
  match m h y:
    case None{} Tuple{a, b} _:
      Tuple{a, Tuple{b, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}}
    case Some{+z} Tuple{a, Tuple{b, +g}} +y1:
      then.cancel(f, L.Line.go(r, L.What.cancel{}, R.Fix.w(f), z), x, z, tl, qa, qs, qf, g, y1, ih(z)(g)(pop.cancel(f, z, c, List.append(&2, U32, r, tl), qa, qs, qf, b, a)))

def go.cancel(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +ga: {L.Line.is_over(x) == True{} : Bool}, x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, List.append(&2, U32, cs, tl), qf})) -> Went.cancel(f, L.Line.go(cs, L.What.cancel{}, R.Fix.w(f), x), x, tl, qa, qs, qf):
  match cs:
    case Nil{}:
      Tuple{x1, Tuple{Unit{}, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}}
    case Con{+c, +r}:
      next.cancel(L.Line.one(L.What.cancel{}, R.Fix.w(f), x, c), f, x, c, r, tl, qa, qs, qf, one.cancel(f, x, c, r, tl, qa, qs, qf, hw, hm, ga, x1), Fh.one(L.What.cancel{}, R.Fix.w(f), x, c, R.Fix.w(f)),
        +z => h2 => y => go.cancel(r, f, z, tl, qa, qs, qf, hw, hm, gate.cancel(f, x, z, h2, ga), y))

def Taken.cancel(+f: R.Fix, t: L.Taken, +x: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us()) -> Type:
  match t:
    case L.Taken{+y, +q}:
      Ln.Ok(f, y, I.Row{R.Fix.w(f), qa, qs, Rw.order(q), qf}) & K.P2(Ra.Grows(x, y, R.Fix.w(f)), Young(x, y, R.Fix.w(f)))

def done.cancel(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), h: Ra.Grows(x, z, R.Fix.w(f)), y: Young(x, z, R.Fix.w(f)), s: Went.cancel(f, g, z, Nil{}, qa, qs, qf)) -> Taken.cancel(f, L.Went.done(g), x, qa, qs, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, Tuple{_, Tuple{c, d}}}:
      Tuple{a, Tuple{grows.then(x, z, v, R.Fix.w(f), h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), R.Fix.w(f), y, d)}}

def late.cancel(+f: R.Fix, g: L.Went, +late: L.Us(), +x: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +ga: {L.Line.is_over(x) == True{} : Bool}, s: Went.cancel(f, g, x, List.reverse(&2, U32, late), qa, qs, qf)) -> Taken.cancel(f, L.Went.late(g, late, L.What.cancel{}, R.Fix.w(f)), x, qa, qs, qf):
  match g s:
    case L.Went{+v, Nil{}} Tuple{a, Tuple{_, Tuple{+c, d}}}:
      done.cancel(f, L.Line.go(List.reverse(&2, U32, late), L.What.cancel{}, R.Fix.w(f), v), x, v, qa, qs, qf, c, d, go.cancel(List.reverse(&2, U32, late), f, v, Nil{}, qa, qs, qf, hw, hm, gate.cancel(f, x, v, c, ga), (%Equal.sym(L.Us(), List.append(&2, U32, List.reverse(&2, U32, late), Nil{}), List.reverse(&2, U32, late), K.app.nil(U32, List.reverse(&2, U32, late))) : Ln.Ok(f, v, I.Row{R.Fix.w(f), qa, qs, _, qf}); a)))
    case L.Went{+v, Con{+c0, +r}} Tuple{a, Tuple{_, Tuple{c, d}}}:
      Tuple{a, Tuple{c, d}}

def queue.cancel(+q: L.Queue, +f: R.Fix, +x: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +ga: {L.Line.is_over(x) == True{} : Bool}, x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, Rw.order(q), qf})) -> Taken.cancel(f, L.Line.queue(q, x, L.What.cancel{}, R.Fix.w(f)), x, qa, qs, qf):
  match q:
    case L.Queue{+todo, +late}:
      late.cancel(f, L.Line.go(todo, L.What.cancel{}, R.Fix.w(f), x), late, x, qa, qs, qf, hw, hm, ga, go.cancel(todo, f, x, List.reverse(&2, U32, late), qa, qs, qf, hw, hm, ga, x1))

def queue.if.cancel(b: Bool, +q: L.Queue, +f: R.Fix, +x: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), +e: {L.Line.is_over(x) == b : Bool}, x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), qa, qs, Rw.order(q), qf})) -> Taken.cancel(f, L.Line.queue.if(b, q, x, L.What.cancel{}, R.Fix.w(f)), x, qa, qs, qf):
  match b:
    case True{}:
      queue.cancel(q, f, x, qa, qs, qf, hw, hm, e, x1)
    case False{}:
      Tuple{x1, Tuple{Ra.grows.same(x, R.Fix.w(f)), {==}}}

