# A turn that writes only slots of the frames
# ===========================================
#
# Slots(cs, two): each write of cs is in control, behind the registers and before the links. Ran(cs, v, w): w is v after the writes cs. LEMMA did: then the turn is one of the lane (Writes), and the links, the registers and the status stay.
# LEMMA same: the same writes on two buffers that are the same for the way back (Loads.same of ./lanes_now.bend) leave them so.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as Ts
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/writes_split.bend as Ws
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/reads.bend as Rd
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_jumps.bend as J
import ./lanes_ground.bend as E
import ./lanes_told_start.bend as Te
import ./lanes_control.bend as Ct
import ./lanes_grow.bend as Gw
import ./lanes_saved.bend as Sa
import ./lanes_next_view.bend as Nv
import ./lanes_mark_chosen.bend as Mc
import ./lanes_turn_keeps.bend as Tk
import ./lanes_boots_act.bend as Ba
import ./lanes_inside_like.bend as Lk
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_links.bend as Il
import ./lanes_inside_save.bend as Sv

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Fits(+n: Nat) -> Data:
  Yes(Nm.fits(Nu.n32(), n))

def L(+two: Nat) -> Nat:
  Sl.Slice.links(two)

# The writes
# ----------

def Slot(+two: Nat, +b: U32, +i: U32) -> Data:
  Gc.And({b == 0 : U32}, Hp.Ex(Nat, p => Gc.And({i == Gr.U(p) : U32}, Gc.And(Gc.Le(128n, p), Gc.Le(1n+p, L(two))))))

def Slots(cs: St.Stores(), +two: Nat) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{+b, +i, _}, rest}:
      Gc.And(Slot(two, b, i), Slots(rest, two))

def Ran(+cs: St.Stores(), +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And({w == St.After(cs, v) : Mm.Buffers}, St.There(cs, v))

def small(+two: Nat, +p: Nat, +f: Fits(Nat.add(L(two), 128n)), h: Gc.Le(1n+p, L(two))) -> Fits(p):
  Nm.fits.le(Nu.n32(), p, Nat.add(L(two), 128n), K.le.trans(p, 1n+p, Nat.add(L(two), 128n), K.le.right(1n, p), K.le.trans(1n+p, L(two), Nat.add(L(two), 128n), h, K.le.add(L(two), 128n))), f)

# no write is to a word between lo and hi
def side(+two: Nat, +lo: Nat, +hi: Nat, +p: Nat, +a: Gc.Le(128n, p), +b: Gc.Le(1n+p, L(two)), c: Gc.Alt(Gc.Le(hi, 128n), Gc.Le(L(two), lo))) -> Gc.Alt(Gc.Le(1n+p, lo), Gc.Le(hi, p)):
  match c:
    case Inl{h}:
      Inr{K.le.trans(hi, 128n, p, h, a)}
    case Inr{h}:
      Inl{K.le.trans(1n+p, L(two), lo, b, h)}

def out(cs: St.Stores(), +two: Nat, +lo: Nat, +hi: Nat, +f: Fits(Nat.add(L(two), 128n)), +c: Gc.Alt(Gc.Le(hi, 128n), Gc.Le(L(two), lo)), h: Slots(cs, two)) -> Ct.Out(cs, lo, hi):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{Tuple{_, Tuple{+p, Tuple{e, Tuple{+a, +d}}}}, r}:
      ((p, (e, (small(two, p, f, d), side(two, lo, hi, p, a, d, c)))), out(rest, two, lo, hi, f, c, r))

# What stays
# ----------

def word(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +y: Nat, +lo: Nat, +hi: Nat, +f: Fits(Nat.add(L(two), 128n)), +c: Gc.Alt(Gc.Le(hi, 128n), Gc.Le(L(two), lo)), +fy: Fits(y), +a: Gc.Le(lo, y), +b: Gc.Le(1n+y, hi), +t: St.There(cs, v), +h: Slots(cs, two)) -> {Me.Read(St.After(cs, v), 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Mu()}:
  St.kept(cs, v, 0, Gr.U(y), t, Ct.not.at(cs, y, lo, hi, fy, a, b, out(cs, two, lo, hi, f, c, h)))

# a word before the frames
def low(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +y: Nat, +f: Fits(Nat.add(L(two), 128n)), +b: Gc.Le(1n+y, 128n), +t: St.There(cs, v), +h: Slots(cs, two)) -> {Me.Read(St.After(cs, v), 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Mu()}:
  word(cs, v, two, y, 0n, 128n, f, Inl{{==}}, small(two, y, f, K.le.trans(1n+y, 128n, L(two), b, K.le.add(128n, Nat.mul(32n, two)))), K.le.of_zero(y), b, t, h)

# a word behind them
def up.le(+two: Nat, +i: Nat, +b: Gc.Le(1n+i, 128n)) -> Gc.Le(1n+Nat.add(L(two), i), Nat.add(L(two), 128n)):
  %K.add.succ(L(two), i) : Gc.Le(_, Nat.add(L(two), 128n))
  K.le.mono(L(two), 1n+i, 128n, b)

def up.fit(+two: Nat, +i: Nat, +f: Fits(Nat.add(L(two), 128n)), +b: Gc.Le(1n+i, 128n)) -> Fits(Nat.add(L(two), i)):
  Nm.fits.le(Nu.n32(), Nat.add(L(two), i), Nat.add(L(two), 128n), K.le.trans(Nat.add(L(two), i), 1n+Nat.add(L(two), i), Nat.add(L(two), 128n), K.le.right(1n, Nat.add(L(two), i)), up.le(two, i, b)), f)

def up(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: Nat, +f: Fits(Nat.add(L(two), 128n)), +b: Gc.Le(1n+i, 128n), +t: St.There(cs, v), +h: Slots(cs, two)) -> {Me.Read(St.After(cs, v), 0, Gr.U(Nat.add(L(two), i))) == Me.Read(v, 0, Gr.U(Nat.add(L(two), i))) : Mu()}:
  word(cs, v, two, Nat.add(L(two), i), L(two), Nat.add(L(two), 128n), f, Inr{K.le.refl(L(two))}, up.fit(two, i, f, b), K.le.add(L(two), i), up.le(two, i, b), t, h)

def link(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: Nat, +f: Fits(Nat.add(L(two), 128n)), +b: Gc.Le(1n+i, 128n), +t: St.There(cs, v), +h: Slots(cs, two)) -> Is.Link.same(two, v, St.After(cs, v), Gr.U(i)):
  %Equal.sym(U32, J.Link.word(two, Gr.U(i)), Gr.U(Nat.add(L(two), i)), Ct.link.at(two, i)) : {Me.Read(St.After(cs, v), 0, _) == Me.Read(v, 0, _) : Mu()}
  up(cs, v, two, i, f, b, t, h)

def links(n: Nat, +cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: Nat, +f: Fits(Nat.add(L(two), 128n)), +b: Gc.Le(Nat.add(i, n), 128n), +t: St.There(cs, v), +h: Slots(cs, two)) -> S.Words.both(n, v, 0, Nat.add(L(two), i), St.After(cs, v), 0, Nat.add(L(two), i)):
  match n b:
    case 0n _:
      Unit{}
    case 1n++p +b0:
      +b1 = {(%K.add.succ(i, p) : Gc.Le(_, 128n); b0) : Gc.Le(1n+Nat.add(i, p), 128n)}
      ((%Equal.sym(Nat, Nat.add(Nat.add(L(two), i), p), Nat.add(L(two), Nat.add(i, p)), K.add.assoc(L(two), i, p)) : {Me.Read(v, 0, Gr.U(_)) == Me.Read(St.After(cs, v), 0, Gr.U(_)) : Mu()};
        Equal.sym(Mu(), Me.Read(St.After(cs, v), 0, Gr.U(Nat.add(L(two), Nat.add(i, p)))), Me.Read(v, 0, Gr.U(Nat.add(L(two), Nat.add(i, p)))), up(cs, v, two, Nat.add(i, p), f, b1, t, h))),
        links(p, cs, v, two, i, f, K.le.trans(Nat.add(i, p), 1n+Nat.add(i, p), 128n, K.le.right(1n, Nat.add(i, p)), b1), t, h))

# the other buffers
def far(cs: St.Stores(), +two: Nat, +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, h: Slots(cs, two)) -> Tk.Far(cs, c):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{Tuple{+e, _}, r}:
      ((%Equal.sym(U32, b, 0, e) : {U32.is_eq(c, _) == False{} : Bool}; n), far(rest, two, c, n, r))

def buffer(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, +t: St.There(cs, v), +h: Slots(cs, two)) -> Sc.Buffer.same(St.After(cs, v), v, c):
  Tk.after.same(cs, v, c, far(cs, two, c, n, h), t)

# The writes are of the lane
# --------------------------

def Said(cs: St.Stores()) -> T.Touches():
  match cs:
    case Nil{}:
      Nil{}
    case Con{St.Store{b, i, _}, rest}:
      Con{T.Touch{True{}, b, i}, Said(rest)}

def more(cs: St.Stores(), +y: T.Touch, +ts: T.Touches(), h: Lk.Made(cs, ts)) -> Lk.Made(cs, Con{y, ts}):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{a, r}:
      (Inr{a}, more(rest, y, ts, r))

def made(cs: St.Stores()) -> Lk.Made(cs, Said(cs)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest}:
      (Inl{{==}}, more(rest, T.Touch{True{}, b, i}, Said(rest), made(rest)))

def zone(+two: Nat, +p: Nat, +f: Fits(p), +a: Gc.Le(128n, p), +b: Gc.Le(1n+p, L(two))) -> Yes(Zo.Zone.has(Zo.Zone{True{}, 0, 6n, Nat.sub(L(two), 6n)}, T.Touch{True{}, 0, Gr.U(p)})):
  %Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, Pc.to.u(p, f)) : Yes(Bool.and(Nat.is_le(6n, _), Nat.is_lt(_, L(two))))
  K.and.i(Nat.is_le(6n, p), Nat.is_lt(p, L(two)), K.le.trans(6n, 128n, p, {==}, a), K.le.lt(p, L(two), b))

def first(zs: Zo.Zones(), +t: T.Touch, +z: Zo.Zone, e: Hp.Ex(Zo.Zones(), r => {zs == Con{z, r} : Zo.Zones()}), +h: Yes(Zo.Zone.has(z, t))) -> Yes(Zo.Zones.have(zs, t)):
  (+r, +q) = e
  %Equal.sym(Zo.Zones(), zs, Con{z, r}, q) : Yes(Zo.Zones.have(_, t))
  %Equal.sym(Bool, Zo.Zone.has(z, t), True{}, h) : Yes(Bool.or(_, Zo.Zones.have(r, t)))
  {==}

def zones(+g: N.Prog, +cs: S.Cells) -> Hp.Ex(Zo.Zones(), r => {Is.Zones(g, 0n, cs) == Con{Zo.Zone{True{}, 0, 6n, Nat.sub(L(N.Prog.two(g)), 6n)}, r} : Zo.Zones()}):
  (List.drop(&2, Zo.Zone, Is.Zones(g, 0n, cs), 1n), {==})

def may(+g: N.Prog, +cs: S.Cells, +two: Nat, +e: {N.Prog.two(g) == two : Nat}, +i: U32, +p: Nat, +ei: {i == Gr.U(p) : U32}, +f: Fits(p), +a: Gc.Le(128n, p), +b: Gc.Le(1n+p, L(two))) -> Yes(Lk.Ok(Is.Zones(g, 0n, cs), Gr.U(0n), 0, i)):
  %Equal.sym(U32, i, Gr.U(p), ei) : Yes(Lk.Ok(Is.Zones(g, 0n, cs), Gr.U(0n), 0, _))
  %Equal.sym(U32, U32.add(Gr.U(0n), Gr.U(p)), Gr.U(p), Ba.zero.add(Gr.U(p))) : Yes(Zo.Zones.have(Is.Zones(g, 0n, cs), T.Touch{True{}, 0, _}))
  first(Is.Zones(g, 0n, cs), T.Touch{True{}, 0, Gr.U(p)}, Zo.Zone{True{}, 0, 6n, Nat.sub(L(N.Prog.two(g)), 6n)}, zones(g, cs), (%Equal.sym(Nat, N.Prog.two(g), two, e) : Yes(Zo.Zone.has(Zo.Zone{True{}, 0, 6n, Nat.sub(L(_), 6n)}, T.Touch{True{}, 0, Gr.U(p)})); zone(two, p, f, a, b)))

def touches(cs: St.Stores(), +g: N.Prog, +ce: S.Cells, +two: Nat, +e: {N.Prog.two(g) == two : Nat}, +f: Fits(Nat.add(L(two), 128n)), h: Slots(cs, two)) -> Lk.Touches.ok(Said(cs), Is.Zones(g, 0n, ce), Gr.U(0n)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{Tuple{+e0, Tuple{+p, Tuple{+ei, Tuple{+a, +d}}}}, r}:
      ((%Equal.sym(U32, b, 0, e0) : Yes(Lk.Ok(Is.Zones(g, 0n, ce), Gr.U(0n), _, i)); may(g, ce, two, e, i, p, ei, small(two, p, f, d), a, d)), touches(rest, g, ce, two, e, f, r))

def writes(+cs: St.Stores(), +v: Mm.Buffers, +g: N.Prog, +ce: S.Cells, +two: Nat, +e: {N.Prog.two(g) == two : Nat}, +f: Fits(Nat.add(L(two), 128n)), +t: St.There(cs, v), +h: Slots(cs, two)) -> Sv.Writes(g, 0n, ce, v, St.After(cs, v)):
  (Said(cs), (touches(cs, g, ce, two, e, f, h), (cs, ({==}, (t, made(cs))))))

# LEMMA. What else Did of ./lanes_inside_ahead.bend asks, and Rises
def did(+cs: St.Stores(), +v: Mm.Buffers, +w: Mm.Buffers, +g: N.Prog, +ce: S.Cells, +two: Nat, +e: {N.Prog.two(g) == two : Nat}, +f: Fits(Nat.add(L(two), 128n)), +h: Slots(cs, two), r: Ran(cs, v, w)) ->
  Gc.And(Gc.And(Sv.Writes(g, 0n, ce, v, w), Il.Links(two, v, w)), Is.Steady(0n, two, v, w)):
  (+q, +t) = r
  %Equal.sym(Mm.Buffers, w, St.After(cs, v), q) : Gc.And(Gc.And(Sv.Writes(g, 0n, ce, v, _), Il.Links(two, v, _)), Is.Steady(0n, two, v, _))
  ((writes(cs, v, g, ce, two, e, f, t, h), ((%K.add.zero(L(two)) : S.Words.both(96n, v, 0, _, St.After(cs, v), 0, _); links(96n, cs, v, two, 0n, f, {==}, t, h)), links(28n, cs, v, two, 100n, f, {==}, t, h))),
    Inr{((link(cs, v, two, 20n, f, {==}, t, h), link(cs, v, two, 21n, f, {==}, t, h)), (link(cs, v, two, 44n, f, {==}, t, h), link(cs, v, two, 45n, f, {==}, t, h)))})

def status(+cs: St.Stores(), +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +f: Fits(Nat.add(L(two), 128n)), +h: Slots(cs, two), r: Ran(cs, v, w), z: S.Control.is(v, 0, 0)) -> S.Control.is(w, 0, 0):
  (+q, +t) = r
  %Equal.sym(Mm.Buffers, w, St.After(cs, v), q) : S.Control.is(_, 0, 0)
  Equal.trans(Mu(), Me.Read(St.After(cs, v), 0, Gr.U(0n)), Me.Read(v, 0, Gr.U(0n)), Some{0}, low(cs, v, two, 0n, f, {==}, t, h), z)

def rises(+cs: St.Stores(), +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +f: Fits(Nat.add(L(two), 128n)), +h: Slots(cs, two), r: Ran(cs, v, w)) -> {Me.Read(w, 0, G.Pages.all()) == Me.Read(v, 0, G.Pages.all()) : Mu()} & E.Ends.up(v, w):
  (+q, +t) = r
  %Equal.sym(Mm.Buffers, w, St.After(cs, v), q) : ({Me.Read(_, 0, G.Pages.all()) == Me.Read(v, 0, G.Pages.all()) : Mu()} & E.Ends.up(v, _))
  (low(cs, v, two, 34n, f, {==}, t, h), Te.ends(v, v, v, St.After(cs, v), {==}, {==}, low(cs, v, two, 28n, f, {==}, t, h), low(cs, v, two, 29n, f, {==}, t, h), +e => a => i => (e, (a, (i, K.le.refl(e))))))

def size(+cs: St.Stores(), +v: Mm.Buffers, +w: Mm.Buffers, +c: U32, r: Ran(cs, v, w)) -> {W.Size(w, c) == W.Size(v, c) : Mu()}:
  (+q, +t) = r
  %Equal.sym(Mm.Buffers, w, St.After(cs, v), q) : {W.Size(_, c) == W.Size(v, c) : Mu()}
  St.after.size(cs, v, c, t)

def calls(+cs: St.Stores(), +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +f: Fits(Nat.add(L(two), 128n)), +h: Slots(cs, two), +r: Ran(cs, v, w), c: N.Calls.in(v, two)) -> N.Calls.in(w, two):
  match r c:
    case Tuple{+q, +t} Tuple{Tuple{a, b}, s}:
      (((%Equal.sym(Mm.Buffers, w, St.After(cs, v), q) : S.Link.is(_, two, G.At.follow(), 0); Equal.trans(Mu(), S.Link(St.After(cs, v), two, Gr.U(96n)), S.Link(v, two, Gr.U(96n)), Some{0}, link(cs, v, two, 96n, f, {==}, t, h), a)),
        (%Equal.sym(Mm.Buffers, w, St.After(cs, v), q) : S.Link.is(_, two, G.At.copy(), 0); Equal.trans(Mu(), S.Link(St.After(cs, v), two, Gr.U(97n)), S.Link(v, two, Gr.U(97n)), Some{0}, link(cs, v, two, 97n, f, {==}, t, h), b))),
        Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, size(cs, v, w, 0, (q, t)), s))

# The same writes on both sides
# -----------------------------

def gets(cs: St.Stores(), +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, +e: {Me.Read(u, b, i) == Me.Read(v, b, i) : Mu()}) -> {St.Get(cs, u, b, i) == St.Get(cs, v, b, i) : Mu()}:
  match cs:
    case Nil{}:
      e
    case Con{St.Store{+c, +j, +x}, +rest}:
      Equal.cong(Mu(), Mu(), q => Bool.pick(Mu(), St.Same(c, j, b, i), Some{x}, q), St.Get(rest, u, b, i), St.Get(rest, v, b, i), gets(rest, u, v, b, i, e))

def both(n: Nat, +cs: St.Stores(), +u: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +tu: St.There(cs, u), +tv: St.There(cs, v), h: S.Words.both(n, u, 0, i, v, 0, i)) -> S.Words.both(n, St.After(cs, u), 0, i, St.After(cs, v), 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+e, r}:
      (K.trans3(Mu(), Me.Read(St.After(cs, u), 0, Gr.U(Nat.add(i, p))), St.Get(cs, u, 0, Gr.U(Nat.add(i, p))), St.Get(cs, v, 0, Gr.U(Nat.add(i, p))), Me.Read(St.After(cs, v), 0, Gr.U(Nat.add(i, p))),
        St.get(cs, u, 0, Gr.U(Nat.add(i, p)), tu), gets(cs, u, v, 0, Gr.U(Nat.add(i, p)), e), Equal.sym(Mu(), Me.Read(St.After(cs, v), 0, Gr.U(Nat.add(i, p))), St.Get(cs, v, 0, Gr.U(Nat.add(i, p))), St.get(cs, v, 0, Gr.U(Nat.add(i, p)), tv))), both(p, cs, u, v, i, tu, tv, r))

def move(+cs: St.Stores(), +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, +tu: St.There(cs, u), +tv: St.There(cs, v), +h: Slots(cs, two), e: Sc.Buffer.same(u, v, c)) -> Sc.Buffer.same(St.After(cs, u), St.After(cs, v), c):
  K.trans3(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(St.After(cs, u), c), Mm.Buffers.at(u, c), Mm.Buffers.at(v, c), Mm.Buffers.at(St.After(cs, v), c), buffer(cs, u, two, c, n, tu, h), e, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(St.After(cs, v), c), Mm.Buffers.at(v, c), buffer(cs, v, two, c, n, tv, h)))

# LEMMA
def same(+cs: St.Stores(), +m: List<&2, Nt.Wd>, +u: Mm.Buffers, +v: Mm.Buffers, +u2: Mm.Buffers, +v2: Mm.Buffers, +two: Nat, +h: Slots(cs, two), ru: Ran(cs, u, u2), rv: Ran(cs, v, v2), +l: N.Loads.same(m, u, v, two), +c: N.Scan.same(u, v, two)) -> Gc.And(N.Loads.same(m, u2, v2, two), N.Scan.same(u2, v2, two)):
  match ru rv l:
    case Tuple{+qu, +tu} Tuple{+qv, +tv} Tuple{w1, Tuple{b2, Tuple{b3, w0}}}:
      %Equal.sym(Mm.Buffers, u2, St.After(cs, u), qu) : Gc.And(N.Loads.same(m, _, v2, two), N.Scan.same(_, v2, two))
      %Equal.sym(Mm.Buffers, v2, St.After(cs, v), qv) : Gc.And(N.Loads.same(m, St.After(cs, u), _, two), N.Scan.same(St.After(cs, u), _, two))
      ((Gw.both.move(Nat.double(List.length(&2, Nt.Wd, m)), u, v, 1, St.After(cs, u), St.After(cs, v), buffer(cs, u, two, 1, {==}, tu, h), buffer(cs, v, two, 1, {==}, tv, h), w1), (move(cs, u, v, two, 2, {==}, tu, tv, h, b2), (move(cs, u, v, two, 3, {==}, tu, tv, h, b3), both(Nat.sub(L(two), 16n), cs, u, v, 16n, tu, tv, w0)))),
        both(4n, cs, u, v, Nat.add(L(two), 96n), tu, tv, c))

# Two words in a slot
# -------------------

def Two(+q: Nat, +lo: U32, +hi: U32) -> St.Stores():
  [St.Store{0, U32.add(Ls.At(q), 1), hi}, St.Store{0, Ls.At(q), lo}]

def two.ran.of(+v: Mm.Buffers, +q: Nat, +lo: U32, +hi: U32, +w: Mm.Buffers, p: W.First(v, 0, Ls.At(q), lo, hi, w)) -> Ran(Two(q, lo, hi), v, w):
  (+c, h) = p
  (+a, +b) = h
  +i = {Ws.in.write(v, 0, Ls.At(q), lo, c, a) : W.In(v, 0, Ls.At(q))}
  +e = {K.some.inj(Mm.Buffers, c, St.Do(v, 0, Ls.At(q), lo), Equal.trans(Maybe<&2, Mm.Buffers>, Some{c}, Me.Write(v, 0, Ls.At(q), lo), Some{St.Do(v, 0, Ls.At(q), lo)}, Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(v, 0, Ls.At(q), lo), Some{c}, a), St.do.is(v, 0, Ls.At(q), lo, i))) : {c == St.Do(v, 0, Ls.At(q), lo) : Mm.Buffers}}
  +j = {Ws.in.write(c, 0, U32.add(Ls.At(q), 1), hi, w, b) : W.In(c, 0, U32.add(Ls.At(q), 1))}
  +j2 = {W.in.move(c, v, 0, U32.add(Ls.At(q), 1), Equal.sym(Mu(), W.Size(c, 0), W.Size(v, 0), W.size(v, 0, Ls.At(q), lo, c, 0, a)), j) : W.In(v, 0, U32.add(Ls.At(q), 1))}
  +e2 = {K.some.inj(Mm.Buffers, w, St.Do(c, 0, U32.add(Ls.At(q), 1), hi), Equal.trans(Maybe<&2, Mm.Buffers>, Some{w}, Me.Write(c, 0, U32.add(Ls.At(q), 1), hi), Some{St.Do(c, 0, U32.add(Ls.At(q), 1), hi)}, Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(c, 0, U32.add(Ls.At(q), 1), hi), Some{w}, b), St.do.is(c, 0, U32.add(Ls.At(q), 1), hi, j))) : {w == St.Do(c, 0, U32.add(Ls.At(q), 1), hi) : Mm.Buffers}}
  ((%e : {w == St.Do(_, 0, U32.add(Ls.At(q), 1), hi) : Mm.Buffers}; e2), (j2, (i, Unit{})))

def high(+q: Nat) -> {U32.add(Ls.At(q), 1) == Gr.U(1n+Nat.double(q)) : U32}:
  %Equal.sym(U32, Ls.At(q), Gr.U(Nat.double(q)), Ls.at.u(q)) : {U32.add(_, 1) == Gr.U(1n+Nat.double(q)) : U32}
  Rd.one.more(Nat.double(q))

# LEMMA
def two.ran(+v: Mm.Buffers, +q: Nat, +lo: U32, +hi: U32, +w: Mm.Buffers, p: W.Put(v, 0, Ls.At(q), lo, hi, w)) -> Ran(Two(q, lo, hi), v, w):
  two.ran.of(v, q, lo, hi, w, W.first(v, 0, Ls.At(q), lo, hi, w, p))

def two.slots(+tp: Nat, +two: Nat, +e: {two == Nat.double(tp) : Nat}, +q: Nat, +lo: U32, +hi: U32, +a: Gc.Le(64n, q), +b: Gc.Le(1n+q, Fr.Frame.end(tp))) -> Slots(Two(q, lo, hi), two):
  %Equal.sym(Nat, two, Nat.double(tp), e) : Slots(Two(q, lo, hi), _)
  +h = {(%Mc.links(tp) : Gc.Le(2n+Nat.double(q), _); K.double.le(1n+q, Fr.Frame.end(tp), b)) : Gc.Le(2n+Nat.double(q), L(Nat.double(tp)))}
  +l = {K.double.le(64n, q, a) : Gc.Le(128n, Nat.double(q))}
  (({==}, (1n+Nat.double(q), (high(q), (K.le.trans(128n, Nat.double(q), 1n+Nat.double(q), l, K.le.right(1n, Nat.double(q))), h)))),
    (({==}, (Nat.double(q), (Ls.at.u(q), (l, K.le.trans(1n+Nat.double(q), 2n+Nat.double(q), L(Nat.double(tp)), K.le.right(1n, 1n+Nat.double(q)), h))))), Unit{}))
