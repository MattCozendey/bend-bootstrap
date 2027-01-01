# Each lane that reads the boards stays in what it may touch
# ==========================================================
#
# ./idle_looks.bend says this of a lane without work. Here it is said of each lane, also of the first one, and only from what such a pass needs: where the slice is, the size of the program, the bank, and the stage. The solver computes it from
# the text of the code (fair), with the symbols of ./idle_symbols.bend. A pass reads the word 47 of the own links, and the boards of 8 lanes in the bank that nobody writes (LAW board).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./together.bend as T
import ./control.bend as C
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./flow_places.bend as Pl
import ./board_text.bend as Bt
import ./lets.bend as L
import ./known.bend as Kn
import ./known_zones.bend as Kz
import ./idle_known.bend as Ik
import ./idle_fair.bend as If
import ./idle_symbols.bend as Is
import ./idle_apart.bend as Ia
import ./idle_loops.bend as Ip
import ./idle_zones.bend as Iz
import ./idle_looks.bend as Il
import ./zones.bend as Zo
import ./deals.bend as D
import ./cuts.bend as Cu
import ./dispatch_deal.bend as Dd
import ./width_touched.bend as Wi

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the numbers behind the symbols in the pass s + 1
def Syms(+two: Nat, +l: Nat, +b: Bool, +s: Nat) -> Us():
  Is.Syms(two, l, b, False{}, False{}, 0, 0, 0, 0, 0, 0, Ia.Starts(8n, two, Nat.mul(8n, s)))

def Vars(+st: U32) -> List<&2, Kn.Var>:
  [Kn.Var{G.Base(), Ik.Sym(1)}, Kn.Var{G.Rel(), Ik.Sym(2)}, Kn.Var{Ma.Two(), Ik.Sym(5)}, Kn.Var{G.Bank(), Ik.Sym(6)}, Kn.Var{G.Stage(), Ik.Num(st)}, Ik.Blank(G.CH())]

def Side(+s: U32) -> Kn.Side:
  Kn.Side{Nil{}, List.append(&2, Kn.Rule, Ik.Place.rules(), Ik.Looks(8n, s, 0)), Ik.Words()}

def Fair(+s: U32) -> Bool:
  Kz.Code.fair(If.Pass(), 0, 0, Kn.Env{Vars(U32.add(s, 1)), Nil{}}, Nil{}, Side(s), Ik.Look.zones())

def fair(s: Nat, +h: Yes(Nat.is_lt(s, 8n))) -> Yes(Fair(Gr.U(s))):
  match s:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n++p:
      K.lt.zero(Yes(Fair(Gr.U(8n+p))), p, h)

# what the lane has when the pass begins
def Has(+two: Nat, +l: Nat, +b: Bool, +s: Nat, +vs: Us()) -> Data:
  K.P2(L.Room(vs), K.P2(Bt.Vars.has(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), K.P2(Bt.Vars.has(vs, G.Rel(), Is.Rel(two)), K.P2(Bt.Vars.has(vs, Ma.Two(), Gr.U(two)), K.P2(Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), Bt.Vars.has(vs, G.Stage(), U32.add(Gr.U(s), 1)))))))

def vars(+two: Nat, +l: Nat, +b: Bool, +s: Nat, +vs: Us(), h: Has(two, l, b, s, vs)) -> Kn.Vars.hold(Vars(U32.add(Gr.U(s), 1)), vs, Syms(two, l, b, s)):
  match h:
    case Tuple{+r, Tuple{+ba, Tuple{+re, Tuple{+tw, Tuple{+bk, +st}}}}}:
      +ss = Syms(two, l, b, s)
      (Ip.sym(vs, ss, G.Base(), 1, Gr.U(Nat.mul(l, Sl.Slice.size(two))), ba, {==}), (Ip.sym(vs, ss, G.Rel(), 2, Is.Rel(two), re, {==}), (Ip.sym(vs, ss, Ma.Two(), 5, Gr.U(two), tw, {==}), (Ip.sym(vs, ss, G.Bank(), 6, Me.Bit(b), bk, {==}),
        (Ip.num(vs, ss, G.Stage(), U32.add(Gr.U(s), 1), st), (Ip.free(vs, ss, G.CH(), r, {==}), Unit{}))))))

def side(+two: Nat, +l: Nat, +b: Bool, +s: Nat, +m: Mm.Buffers, +g: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +hl: Yes(Nat.is_le(l, 448n)), +hs: Yes(Nat.is_lt(s, 8n))) -> Kn.Side.holds(Side(Gr.U(s)), m, Syms(two, l, b, s)):
  +ss = Syms(two, l, b, s)
  (Unit{}, (Is.append(Ik.Place.rules(), Ik.Looks(8n, Gr.U(s), 0), ss, Is.places(two, l, b, False{}, False{}, 0, 0, 0, 0, 0, 0, Ia.Starts(8n, two, Nat.mul(8n, s)), hl), Ia.looks(two, l, b, False{}, False{}, 0, 0, 0, 0, 0, 0, s, hs)),
    ((Gr.U(two), (g, Inl{Is.sym(Gr.U(two))})), Unit{})))

# The places
# ----------

def Good(+two: Nat, +l: Nat, +b: Bool, +w: U32, +t: Bool, +i: U32) -> Data:
  Cs.Zoned(l, two, b, w, T.Touch{t, 0, i})

def no.write(t: Bool, +i: U32, +two: Nat, +l: Nat, +b: Bool, +w: U32, h: Yes(Kz.Can(t, False{})), g: Good(two, l, b, w, False{}, i)) -> Good(two, l, b, w, t, i):
  match t:
    case True{}:
      K.ff(Good(two, l, b, w, True{}, i), h)
    case False{}:
      g

# the epoch that the lane knows
def epoch.own(l: Nat, b: Bool) -> Yes(Pl.Owned(l, b, 47n)):
  match l b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      {==}

def at.link(+s: U32, +r: U32, +d: U32, +i: U32, +z: {d == 47 : U32}, +e: {i == U32.add(U32.add(s, U32.add(r, 0)), d) : U32}) -> {U32.add(s, U32.add(r, 47)) == i : U32}:
  %z : {U32.add(s, U32.add(r, _)) == i : U32}
  Equal.trans(U32, U32.add(s, U32.add(r, d)), U32.add(U32.add(s, U32.add(r, 0)), d), i, Iz.sum.link(s, r, d), Equal.sym(U32, i, U32.add(U32.add(s, U32.add(r, 0)), d), e))

def seen.epoch(+two: Nat, +l: Nat, +b: Bool, +w: U32, +t: Bool, +d: U32, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +lt: Yes(U32.is_lt(U32.sub(d, 47), 1)), +e: {i == U32.add(U32.add(Is.Base(two, l), U32.add(Is.Rel(two), 0)), d) : U32}) -> Good(two, l, b, w, t, i):
  +z = {Q.eq.of(d, 47, Iz.of(1, 47, Iz.Ask.is{47}, d, {==}, lt)) : {d == 47 : U32}}
  Pl.link(l, l, two, b, w, 1n+l, 47, t, i, f, o, Pl.own(l, b, w, 47n, epoch.own(l, b)), Pl.may.own(l, t), at.link(Is.Base(two, l), Is.Rel(two), d, i, z, e))

def may.read(+l: Nat) -> Yes(C.May(0n, l, False{})):
  {==}

def board(+two: Nat, +m: Nat, +l: Nat, +b: Bool, +w: U32, +t: Bool, +d: U32, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(m, 64n)), +lt: Yes(U32.is_lt(U32.sub(d, 0), 5)), +c: Yes(Kz.Can(t, False{})),
  +e: {i == U32.add(U32.add(Is.Base(two, l), U32.add(Is.Rel(two), U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(two))), U32.add(Is.Row(b), U32.add(U32.sub(0, Is.Base(two, l)), 0))))), d) : U32}) -> Good(two, l, b, w, t, i):
  +s = Is.Base(two, l)
  +y = Gr.U(Nat.mul(m, Sl.Slice.size(two)))
  +x = U32.add(Is.Row(b), d)
  no.write(t, i, two, l, b, w, c, Pl.link(m, l, two, b, w, 0n, x, False{}, i, f, o, Pl.unowned(m, b, w, U32.to_nat(x), Iz.like(m, b, U32.to_nat(x), Iz.of(5, 0, Iz.Ask.board{b}, d, Iz.board.all(b), lt))), may.read(l),
    Iz.sum(two, m, x, i, U32.add(U32.add(s, U32.add(Is.Rel(two), U32.add(y, U32.add(Is.Row(b), U32.add(U32.sub(0, s), 0))))), d), e, Iz.sum.far(s, Is.Rel(two), y, Is.Row(b), d))))

# The 8 boards of the pass s + 1, from the last one to the first one
def boards.n7(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      board(two, 7n+Nat.mul(8n, s), l, b, w, t, d, i, f, Iz.less(Nat.mul(8n, s), 7n, hs, {==}), lt, c, e)
    case Inr{rest}:
      Empty.absurd(Good(two, l, b, w, t, i), rest)

def boards.n6(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      board(two, 6n+Nat.mul(8n, s), l, b, w, t, d, i, f, Iz.less(Nat.mul(8n, s), 6n, hs, {==}), lt, c, e)
    case Inr{rest}:
      boards.n7(two, l, b, w, s, t, i, f, hs, rest)

def boards.n5(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      board(two, 5n+Nat.mul(8n, s), l, b, w, t, d, i, f, Iz.less(Nat.mul(8n, s), 5n, hs, {==}), lt, c, e)
    case Inr{rest}:
      boards.n6(two, l, b, w, s, t, i, f, hs, rest)

def boards.n4(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      board(two, 4n+Nat.mul(8n, s), l, b, w, t, d, i, f, Iz.less(Nat.mul(8n, s), 4n, hs, {==}), lt, c, e)
    case Inr{rest}:
      boards.n5(two, l, b, w, s, t, i, f, hs, rest)

def boards.n3(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      board(two, 3n+Nat.mul(8n, s), l, b, w, t, d, i, f, Iz.less(Nat.mul(8n, s), 3n, hs, {==}), lt, c, e)
    case Inr{rest}:
      boards.n4(two, l, b, w, s, t, i, f, hs, rest)

def boards.n2(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 22, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      board(two, 2n+Nat.mul(8n, s), l, b, w, t, d, i, f, Iz.less(Nat.mul(8n, s), 2n, hs, {==}), lt, c, e)
    case Inr{rest}:
      boards.n3(two, l, b, w, s, t, i, f, hs, rest)

def boards.n1(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 21, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 22, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      board(two, 1n+Nat.mul(8n, s), l, b, w, t, d, i, f, Iz.less(Nat.mul(8n, s), 1n, hs, {==}), lt, c, e)
    case Inr{rest}:
      boards.n2(two, l, b, w, s, t, i, f, hs, rest)

def boards.n0(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 20, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 21, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 22, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      board(two, Nat.mul(8n, s), l, b, w, t, d, i, f, Iz.less(Nat.mul(8n, s), 0n, hs, {==}), lt, c, e)
    case Inr{rest}:
      boards.n1(two, l, b, w, s, t, i, f, hs, rest)

def placed(+two: Nat, +l: Nat, +b: Bool, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), +o: Yes(Nat.is_lt(l, 64n)), z: Kz.Placed(Ik.Look.zones(), t, Syms(two, l, b, s), i)) -> Good(two, l, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}:
      seen.epoch(two, l, b, w, t, d, i, f, o, lt, e)
    case Inr{rest}:
      boards.n0(two, l, b, w, s, t, i, f, hs, rest)

# In the deal
# -----------

def Zs(+two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Zo.Zones():
  D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs)))

def size4(+zs: Zo.Zones(), +t: Bool, +b: U32, +i: U32, +e: {t == False{} : Bool}, +f: {b == 3 : U32}, +g: {i == 4 : U32}, +h: Wi.Has(zs)) -> Yes(Zo.Zones.have(zs, T.Touch{t, b, i})):
  %Equal.sym(Bool, t, False{}, e) : Yes(Zo.Zones.have(zs, T.Touch{_, b, i}))
  %Equal.sym(U32, b, 3, f) : Yes(Zo.Zones.have(zs, T.Touch{False{}, _, i}))
  %Equal.sym(U32, i, 4, g) : Yes(Zo.Zones.have(zs, T.Touch{False{}, 3, _}))
  h

def zero(+zs: Zo.Zones(), +t: Bool, +b: U32, +i: U32, +e: {b == 0 : U32}, h: Yes(Zo.Zones.have(zs, T.Touch{t, 0, i}))) -> Yes(Zo.Zones.have(zs, T.Touch{t, b, i})):
  %Equal.sym(U32, b, 0, e) : Yes(Zo.Zones.have(zs, T.Touch{t, _, i}))
  h

def one(x: T.Touch, +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +s: Nat, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), +z4: Wi.Has(Zs(two, l, b, w, code, arr, xs)), h: Kz.Touch.fair(Ik.Look.zones(), Syms(two, l, b, s), x)) -> Yes(Zo.Zones.have(Zs(two, l, b, w, code, arr, xs), x)):
  match x h:
    case T.Touch{+t, +j, +i} Inl{Tuple{+e, Tuple{+p, +g}}}:
      size4(Zs(two, l, b, w, code, arr, xs), t, j, i, e, p, g, z4)
    case T.Touch{+t, +j, +i} Inr{Tuple{+e0, z}}:
      zero(Zs(two, l, b, w, code, arr, xs), t, j, i, e0, Dd.control(l, two, b, w, code, arr, xs, T.Touch{t, 0, i}, placed(two, l, b, w, s, t, i, f, hs, o, z)))

def all(ts: T.Touches(), +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +s: Nat, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), +z4: Wi.Has(Zs(two, l, b, w, code, arr, xs)), h: Kz.All(ts, Ik.Look.zones(), Syms(two, l, b, s))) -> Zo.Inside(ts, Zs(two, l, b, w, code, arr, xs)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{a, more}:
      (one(t, two, l, b, w, code, arr, xs, s, f, o, hs, z4, a), all(rest, two, l, b, w, code, arr, xs, s, f, o, hs, z4, more))

# LAW: the pass s + 1 over the boards touches only what the deal gives the lane l
def pass(+two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hs: Yes(Nat.is_lt(s, 8n)), +z4: Wi.Has(Zs(two, l, b, w, code, arr, xs)), +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +h: Has(two, l, b, s, vs)) -> Zo.Inside(T.Code.touches(If.Pass(), Gr.U(l), 0, 0, vs, bs), Zs(two, l, b, w, code, arr, xs)):
  +ss = Syms(two, l, b, s)
  +l6 = K.le.trans(l, 64n, 448n, K.lt.weak(l, 64n, o), {==})
  all(T.Code.touches(If.Pass(), Gr.U(l), 0, 0, vs, bs), two, l, b, w, code, arr, xs, s, f, o, K.p2.snd(Yes(Nat.is_lt(s, 8n)), Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), Il.few(s, K.lt.le(s, 8n, hs))), z4,
    Kz.code(If.Pass(), Vars(U32.add(Gr.U(s), 1)), Nil{}, Nil{}, Side(Gr.U(s)), Ik.Look.zones(), Gr.U(l), 0, 0, vs, bs, ss, fair(s, hs), vars(two, l, b, s, vs, h), Unit{}, Unit{}, side(two, l, b, s, bs, g, l6, hs)))
