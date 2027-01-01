# One turn of a stop, from the walk to the lane
# =============================================
#
# In a stop the walk has the whole memory, and the lane sees all of it (Halts of ./lanes_now.bend): both have the same buffers but for the first words of control. So each word that a turn touches is the lane's own, with the space that starts at 0.
# LEMMA step: a turn of the walk (Made) is a turn of the lane (Did of ./lanes_inside_ahead.bend), and behind it the lane sees the walk again.

import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_memory.bend as Mw
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/stores_both.bend as Bo
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_marks.bend as Tm
import ../../Machine/proofs/together_step.bend as Ts2
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_sees.bend as Be
import ./lanes_done_asks.bend as Da
import ./lanes_grow_halt.bend as Ga
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_ended.bend as En
import ./lanes_inside_flags.bend as Fl
import ./lanes_inside_head.bend as Hd
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_like.bend as Il
import ./lanes_inside_links.bend as Il2
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_part.bend as Pt
import ./lanes_inside_save.bend as Sv
import ./lanes_inside_seen.bend as Se2
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_stays.bend as Sy
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_touch.bend as To
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_now.bend as N
import ./lanes_own_rule.bend as Os
import ./lanes_own_view.bend as O
import ./lanes_rest.bend as Re
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_reads.bend as Wr
import ./lanes_walk_turn.bend as Wt

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The space of the whole memory
# -----------------------------

def Lay() -> Rt.Layout:
  Ga.Empty.layout()

def Whole() -> S.Space:
  Ga.Empty.space()

def Cells() -> S.Cells:
  S.Cells{Nil{}, Nil{}, Nil{}, [S.Lane{0n, Whole()}]}

def among(+i: U32, +n: U32, l: Gc.Le(1n+U32.to_nat(i), U32.to_nat(n))) -> Wt.Among(Nat.sub(U32.to_nat(n), 0n), 0n, i):
  (U32.to_nat(i), ((%Equal.sym(Nat, Nat.sub(U32.to_nat(n), 0n), U32.to_nat(n), K.sub.zero(U32.to_nat(n))) : Gc.Le(1n+U32.to_nat(i), _); l), Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i))))

def cell(+wr: Bool, +b: U32, +i: U32, +two: Nat, +w: Mm.Buffers, h: Os.Rest.one(0n, T.Touch{wr, b, i}, w)) -> Gc.Alt({b == 0 : U32}, Wt.Own(0n, Lay(), Nil{}, Whole(), two, False{}, w, b, i)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{Inl{e}}}:
      Inr{Inr{Inr{Inr{Inl{e}}}}}
    case Inr{Inr{Inr{Tuple{+e, Tuple{+n, Tuple{+sn, +l}}}}}}:
      Inr{Inr{Inr{Inr{Inr{(e, Inr{(n, (sn, among(i, n, l)))})}}}}}

def cells(ts: T.Touches(), +two: Nat, +w: Mm.Buffers, h: Os.Rest(ts, 0n, w)) -> Wr.Cells.own(ts, 0n, Lay(), Nil{}, Whole(), two, w):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+wr, +b, +i}, +rest} Tuple{a, r}:
      (cell(wr, b, i, two, w, a), cells(rest, two, w, r))

def owns(+ts: T.Touches(), +two: Nat, +last: Bool, +w: Mm.Buffers, +rd: Yes(Wr.Reads.own(ts, two, last)), +ca: Yes(To.All.calm(False{}, ts)), +th: Th.All.there(ts, Tm.Sizes(w))) -> Wt.Touches.own(ts, 0n, Lay(), Nil{}, Nil{}, 0n, Whole(), two, last, w):
  (Wr.own(ts, 0n, Lay(), Nil{}, Whole(), two, last, w, rd, cells(ts, two, w, Ow.rest.first(ts, w, ca, th))), Unit{})

# The walk t and the slice v
# --------------------------

def Same(+t: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +last: Bool) -> Data:
  Gc.And(N.Unread(last, t, v), Gc.And(S.View.same(0n, t, v, two), N.Scan.same(t, v, two)))

def Sees(+two: Nat, +last: Bool, +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Wt.Sees(0n, Lay(), Nil{}, Nil{}, 0n, Whole(), two, last, t, t, v)

def one.of(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, h: S.View.same(0n, t, v, two)) -> Sc.Buffer.same(t, v, 1):
  ((a, _), _) = h
  a

def sees(+two: Nat, +last: Bool, +t: Mm.Buffers, +v: Mm.Buffers, +z: Hp.Ex(U32, n => {W.Size(v, 1) == Some{n} : Mu()}), h: Same(t, v, two, last)) -> Sees(two, last, t, v):
  (u, (+vw, sc)) = h
  ((u, Unit{}), ({==}, (Ga.sides(two, t, v, one.of(two, t, v, vw), vw, z), sc)))

def part(+c: Sh.Code, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w2: Mm.Buffers, +run: Gt.Runs(c, 0, 0, vs, t, ws, w2), +z0: {W.Size(v, 0) == W.Size(t, 0) : Mu()}, +rd: Yes(Wr.Reads.own(T.Code.touches(c, 0, 0, 0, vs, t), two, last)), +ca: Yes(To.All.calm(False{}, T.Code.touches(c, 0, 0, 0, vs, t))), +se: Sees(two, last, t, v)) ->
  Wt.After(c, 0n, Lay(), Nil{}, Nil{}, 0n, Whole(), two, vs, t, v, ws, t, w2):
  Wt.code(c, 0n, Lay(), Nil{}, Nil{}, 0n, Whole(), two, last, vs, t, v, ws, t, w2, run, z0, se, owns(T.Code.touches(c, 0, 0, 0, vs, t), two, last, t, rd, ca, Th.code(c, 0, 0, 0, vs, t, Tm.Sizes(t), Me.St{ws, w2}, run, {==})))

# The head of the turn
# --------------------

def reads(xs: T.Touches(), +ts: T.Touches(), +two: Nat, +last: Bool, s: Xt.Subs(xs, ts), +h: Yes(Wr.Reads.own(ts, two, last))) -> Yes(Wr.Reads.own(xs, two, last)):
  Pt.reads(xs, ts, two, last, s, h)

def head.of(+two: Nat, +z: S.Cpu, +vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, t, xs, t), +a: R.Is(Mu.Num(), xs, t, k), f: Tr.From(two, vs, z), g: Tr.From(two, vm, z), +r: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v)) -> Hp.Ex(Vs(), us => Hx.Head(vs, vm, t, v, k, xs, us)):
  match f g:
    case Tuple{+f1, Tuple{+c1, +t1}} Tuple{+f2, Tuple{+c2, +t2}}:
      Hx.head.as(vs, vm, t, v, k, xs, h, a, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, vm, v, Me.St{xs, v}, Ts.flow.head(), Wm.agree(vs, vm, z, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, r))

def head.at(+two: Nat, +z: S.Cpu, +vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, t, xs, t), +a: R.Is(Mu.Num(), xs, t, k), f: Tr.From(two, vs, z), g: Tr.From(two, vm, z), e: Wt.After(Ks.Turn.head(), 0n, Lay(), Nil{}, Nil{}, 0n, Whole(), two, vs, t, v, xs, t, t)) -> Hp.Ex(Vs(), us => Hx.Head(vs, vm, t, v, k, xs, us)):
  (+v2, e1) = e
  (_, e2) = e1
  (+r, _) = e2
  head.of(two, z, vs, vm, t, v, k, xs, h, a, f, g, (%Hd.still(vs, v, xs, v2, r) : Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, _); r))

def head(+two: Nat, +last: Bool, +z: S.Cpu, +vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, t, xs, t), +a: R.Is(Mu.Num(), xs, t, k), +f: Tr.From(two, vs, z), +g: Tr.From(two, vm, z), +z0: {W.Size(v, 0) == W.Size(t, 0) : Mu()}, +rd: Yes(Wr.Reads.own(Be.Touched(vs, t), two, last)), +se: Sees(two, last, t, v)) -> Hp.Ex(Vs(), us => Hx.Head(vs, vm, t, v, k, xs, us)):
  head.at(two, z, vs, vm, t, v, k, xs, h, a, f, g, part(Ks.Turn.head(), two, last, vs, t, v, xs, t, h, z0, reads(T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, t), Be.Touched(vs, t), two, last, Pt.head(vs, t), rd), To.code(False{}, Ks.Turn.head(), 0, 0, 0, vs, t, To.head.ok(False{})), se))

# The flags of a frame
# --------------------

def flag.at(m: Mu(), +t: Mm.Buffers, +v: Mm.Buffers, +x: U32, +e: Sc.Buffer.same(v, t, 1), h: {Maybe.bind(&2, U32, U32, m, j => Me.Read(t, 1, j)) == Some{x} : Mu()}) -> {Maybe.bind(&2, U32, U32, m, j => Me.Read(v, 1, j)) == Some{x} : Mu()}:
  match m h:
    case None{} h:
      h
    case Some{+j} h:
      Equal.trans(Mu(), Me.Read(v, 1, j), Me.Read(t, 1, j), Some{x}, O.buffer.read(v, t, 1, j, e), h)

def flag(+il: U32, +xs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +x: U32, +e: Sc.Buffer.same(v, t, 1), h: R.Is(Fl.One(il), xs, t, x)) -> R.Is(Fl.One(il), xs, v, x):
  flag.at(Me.Exp.eval(Ma.Add(Ma.Shr(Ma.V(il), 2), Ma.K(1)), 0, xs, t), t, v, x, e, h)

def worth.if(b: Bool, +vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +il: U32, +k: U32, +xs: Vs(), +us: Vs(), +rd: Yes(Ts.Exp.reads(Fl.One(il), Ts.Seen())), +hd: Hx.Head(vs, vm, t, v, k, xs, us), +e: Sc.Buffer.same(v, t, 1), h: Gt.Only(b, Mu.Worth(Fl.One(il), xs, t))) -> Gt.Only(b, Mu.Worth(Fl.One(il), us, v)):
  match b h:
    case True{} Tuple{+x, +hx}:
      Fl.framed.by(il, vs, vm, t, v, k, xs, us, rd, hd, (x, (hx, flag(il, xs, t, v, x, e, hx))))
    case False{} _:
      Unit{}

def framed(+vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +il: U32, +ih: U32, +k: U32, +xs: Vs(), +us: Vs(), +rd: Yes(Ts.Exp.reads(Fl.One(il), Ts.Seen())), +ri: Yes(Ts.Exp.reads(Ma.V(ih), Ts.Seen())), +hd: Hx.Head(vs, vm, t, v, k, xs, us), +e: Sc.Buffer.same(v, t, 1), h: Mu.Framed(il, ih, xs, t)) -> Mu.Framed(il, ih, us, v):
  (+y, h1) = h
  (+hy, h2) = h1
  (y, (Fl.high(ih, vs, vm, t, v, k, xs, us, y, ri, hd, hy), worth.if(J.Jump.is_frame(y), vs, vm, t, v, il, k, xs, us, rd, hd, e, h2)))

def if.on(b: Bool, +vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +il: U32, +ih: U32, +k: U32, +xs: Vs(), +us: Vs(), +rd: Yes(Ts.Exp.reads(Fl.One(il), Ts.Seen())), +ri: Yes(Ts.Exp.reads(Ma.V(ih), Ts.Seen())), +hd: Hx.Head(vs, vm, t, v, k, xs, us), +e: Sc.Buffer.same(v, t, 1), h: Gt.Only(b, Mu.Framed(il, ih, xs, t))) -> Gt.Only(b, Mu.Framed(il, ih, us, v)):
  match b h:
    case True{} h:
      framed(vs, vm, t, v, il, ih, k, xs, us, rd, ri, hd, e, h)
    case False{} _:
      Unit{}

def frames(+vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs(), +hd: Hx.Head(vs, vm, t, v, k, xs, us), +e: Sc.Buffer.same(v, t, 1), h: Mu.Frames(k, xs, t)) -> Mu.Frames(k, us, v):
  (a, (b, c)) = h
  (if.on(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})), vs, vm, t, v, Ma.XL(), Ma.XHi(), k, xs, us, {==}, {==}, hd, e, a), (if.on(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})), vs, vm, t, v, Ma.YL(), Ma.YHi(), k, xs, us, {==}, {==}, hd, e, b), if.on(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), vs, vm, t, v, Ma.YL(), Ma.YHi(), k, xs, us, {==}, {==}, hd, e, c)))

# What the lane looks at
# ----------------------

def looks.at(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +k: U32, +us: Vs(), +own: Gt.Own(more, G.Me(), 0), +fr: Mu.Frames(k, us, v),
  +k2: U32, +us2: Vs(), +y2: Mm.Buffers, +ws2: Vs(), +z2: Mm.Buffers, +a1: R.Is(Mu.Num(), us2, y2, k2), +c1: Gt.Runs(To.Ops(), k2, 0, us2, y2, ws2, z2), +r: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a: R.Is(Mu.Num(), us, v, k), +fu: Gt.Full(us), +e: {Me.St{us, v} == Me.St{us2, y2} : Me.St}) -> Ah.Looks(vm, more, v):
  +eu = {Equal.cong(Me.St, Vs(), s0 => Fl.Vars.of(s0), Me.St{us, v}, Me.St{us2, y2}, e) : {us == us2 : Vs()}}
  +ev = {Equal.cong(Me.St, Mm.Buffers, s0 => En.Mem.of(s0), Me.St{us, v}, Me.St{us2, y2}, e) : {v == y2 : Mm.Buffers}}
  (Gt.Mid{k, us, v, ws2, z2}, (((r, (a, (%Equal.sym(U32, k, k2, En.looks.num(us, v, us2, y2, k, k2, e, a, a1)) : Gt.Runs(To.Ops(), _, 0, us, v, ws2, z2); (%Equal.sym(Vs(), us, us2, eu) : Gt.Runs(To.Ops(), k2, 0, _, v, ws2, z2); (%Equal.sym(Mm.Buffers, v, y2, ev) : Gt.Runs(To.Ops(), k2, 0, us2, _, ws2, z2); c1)))))), (fr, En.seen.at(0n, k, us, more, v, 0, {==}, {==}, fu, own))))

def looks.of(+vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +k: U32, +xs: Vs(), +us: Vs(), +own: Gt.Own(more, G.Me(), 0), +fr: Mu.Frames(k, us, v), h: Hp.Ex(Gt.Mid, m => Gt.Mid.is(vm, v, m)), g1: Hx.Head(vs, vm, t, v, k, xs, us)) -> Ah.Looks(vm, more, v):
  match h g1:
    case Tuple{Gt.Mid{+k2, +us2, +y2, +ws2, +z2}, Tuple{+h1, Tuple{+a1, +c1}}} Tuple{Tuple{_, +r}, Tuple{Tuple{_, +a}, Tuple{_, Tuple{_, +fu}}}}:
      looks.at(vm, more, v, k, us, own, fr, k2, us2, y2, ws2, z2, a1, c1, r, a, fu, En.vars.is(vm, v, us, v, us2, y2, r, h1))

# the flags that the operation of the walk asks for are there
def Framed(+vs: Vs(), +t: Mm.Buffers) -> Data:
  Hp.Ex(Gt.Mid, m => Gc.And(Gt.Mid.is(vs, t, m), Mu.Mid.frames(m)))

def looks.head(+vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +k: U32, +xs: Vs(), +us: Vs(), +v3: Mm.Buffers, +us3: Vs(), +own: Gt.Own(more, G.Me(), 0), +fr: Mu.Frames(k, xs, t), +e: Sc.Buffer.same(v, t, 1), +r: Gt.Runs(Ma.Turn(), 0, 0, vm, v, us3, v3), +hd: Hx.Head(vs, vm, t, v, k, xs, us)) -> Ah.Looks(vm, more, v):
  looks.of(vs, vm, t, v, more, k, xs, us, own, frames(vs, vm, t, v, k, xs, us, hd, e, fr), Gt.mid(vm, v, Me.St{us3, v3}, r), hd)

def looks.ex(+vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +k: U32, +xs: Vs(), +v3: Mm.Buffers, +us3: Vs(), +own: Gt.Own(more, G.Me(), 0), +fr: Mu.Frames(k, xs, t), +e: Sc.Buffer.same(v, t, 1), +r: Gt.Runs(Ma.Turn(), 0, 0, vm, v, us3, v3), h: Hp.Ex(Vs(), us => Hx.Head(vs, vm, t, v, k, xs, us))) -> Ah.Looks(vm, more, v):
  (+us, hd) = h
  looks.head(vs, vm, t, v, more, k, xs, us, v3, us3, own, fr, e, r, hd)

def looks.mid(+two: Nat, +last: Bool, +z: S.Cpu, +vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +v3: Mm.Buffers, +us3: Vs(), +own: Gt.Own(more, G.Me(), 0), +e: Sc.Buffer.same(v, t, 1), +r: Gt.Runs(Ma.Turn(), 0, 0, vm, v, us3, v3), +f: Tr.From(two, vs, z), +g: Tr.From(two, vm, z), +z0: {W.Size(v, 0) == W.Size(t, 0) : Mu()}, +rd: Yes(Wr.Reads.own(Be.Touched(vs, t), two, last)), +se: Sees(two, last, t, v),
  +k: U32, +xs: Vs(), +y: Mm.Buffers, +ey: {y == t : Mm.Buffers}, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, t, xs, y), +a: R.Is(Mu.Num(), xs, y, k), +fr: Mu.Frames(k, xs, y)) -> Ah.Looks(vm, more, v):
  looks.ex(vs, vm, t, v, more, k, xs, v3, us3, own, (%ey : Mu.Frames(k, xs, _); fr), e, r, head(two, last, z, vs, vm, t, v, k, xs, (%ey : Gt.Runs(Ks.Turn.head(), 0, 0, vs, t, xs, _); h), (%ey : R.Is(Mu.Num(), xs, _, k); a), f, g, z0, rd, se))

def looks(+two: Nat, +last: Bool, +z: S.Cpu, +vs: Vs(), +vm: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +v3: Mm.Buffers, +us3: Vs(), +own: Gt.Own(more, G.Me(), 0), +e: Sc.Buffer.same(v, t, 1), +r: Gt.Runs(Ma.Turn(), 0, 0, vm, v, us3, v3), +f: Tr.From(two, vs, z), +g: Tr.From(two, vm, z), +z0: {W.Size(v, 0) == W.Size(t, 0) : Mu()}, +rd: Yes(Wr.Reads.own(Be.Touched(vs, t), two, last)), +se: Sees(two, last, t, v), h: Framed(vs, t)) -> Ah.Looks(vm, more, v):
  match h:
    case Tuple{Gt.Mid{+k, +xs, +y, _, _}, Tuple{Tuple{+h1, Tuple{+a, _}}, +fr}}:
      looks.mid(two, last, z, vs, vm, t, v, more, v3, us3, own, e, r, f, g, z0, rd, se, k, xs, y, Hd.still(vs, t, xs, y, h1), h1, a, fr)

# What the turn stores
# --------------------

def store.zero(+g: N.Prog, +ts: T.Touches(), +i: U32, +ro: Re.Room(N.Prog.two(g)), +lo: Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), ts)), +hi: Mr.High.all(ts), +q: Ts2.In(T.Touch{True{}, 0, i}, ts)) -> Sr.Ok(g, 0n, Cells(), 0, i):
  +two = N.Prog.two(g)
  Sr.control.in(g, 0n, Cells(), i, {==}, ro, Sr.high.one(i, Sr.high.at(ts, T.Touch{True{}, 0, i}, hi, q)), Sr.under(two, i, Sr.two.fits(two, ro), Da.may.at(ts, Gr.U(two), T.Touch{True{}, 0, i}, q, lo)))

def store.one(+g: N.Prog, +i: U32, +f: Gc.Le(1n+U32.to_nat(i), 1073741824n)) -> Sr.Ok(g, 0n, Cells(), 1, i):
  Sr.memory.in(g, 0n, Cells(), Whole(), i, {==}, +j => Inr{Inl{(K.le.of_zero(Mw.Word.of(i)), Sr.ahead(0n, i, f))}})

def store.at(+g: N.Prog, +ts: T.Touches(), +b: U32, +i: U32, +f: Gc.Le(1n+U32.to_nat(i), 1073741824n), +ro: Re.Room(N.Prog.two(g)), +lo: Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), ts)), +hi: Mr.High.all(ts), +q: Ts2.In(T.Touch{True{}, b, i}, ts), +c: Yes(To.Place.calm(False{}, True{}, b))) -> Sr.Ok(g, 0n, Cells(), b, i):
  Ow.or.case(Sr.Ok(g, 0n, Cells(), b, i), U32.is_eq(b, 0), U32.is_eq(b, 1) || U32.is_eq(b, 2), c,
    +k => (%Equal.sym(U32, b, 0, Ow.eq(b, 0, k)) : Sr.Ok(g, 0n, Cells(), _, i); store.zero(g, ts, i, ro, lo, hi, Sr.as(ts, i, b, 0, Ow.eq(b, 0, k), q))),
    r => Ow.or.case(Sr.Ok(g, 0n, Cells(), b, i), U32.is_eq(b, 1), U32.is_eq(b, 2), r,
      +k => (%Equal.sym(U32, b, 1, Ow.eq(b, 1, k)) : Sr.Ok(g, 0n, Cells(), _, i); store.one(g, i, f)),
      +k => (%Equal.sym(U32, b, 2, Ow.eq(b, 2, k)) : Sr.Ok(g, 0n, Cells(), _, i); Sr.arrays.in(0n, g, Cells(), i, f, {==}))))

def stores(as: St.Stores(), +g: N.Prog, +ts: T.Touches(), +v: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +lo: Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), ts)), +hi: Mr.High.all(ts), +ca: Yes(To.All.calm(False{}, ts)), t: St.There(as, v), d: Bo.Made(as, ts)) -> Il.Touches.ok(Sr.Puts(as), Is.Zones(g, 0n, Cells()), Ko.Start(0n, N.Prog.two(g))):
  match as t d:
    case Nil{} _ _:
      Unit{}
    case Con{St.Store{+b, +i, _}, +rest} Tuple{+t1, t2} Tuple{+d1, d2}:
      (store.at(g, ts, b, i, Sr.few(i, v, b, t1), ro, lo, hi, d1, Sr.calm.at(ts, False{}, T.Touch{True{}, b, i}, ca, d1)), stores(rest, g, ts, v, ro, lo, hi, ca, t2, d2))

def writes(+g: N.Prog, +ts: T.Touches(), +t: Mm.Buffers, +v: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +lo: Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), ts)), +hi: Mr.High.all(ts), +ca: Yes(To.All.calm(False{}, ts)), d: Wt.Same(t, v, ts, t2, v2)) -> Sv.Writes(g, 0n, Cells(), v, v2):
  (+as, ((_, +e), ((_, +i), +q))) = d
  (Sr.Puts(as), (stores(as, g, ts, v, ro, lo, hi, ca, i, q), (as, (e, (i, Sr.made(as))))))

# The walk behind the turn
# ------------------------

def view(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +d: Wt.Same(t, v, ts, t2, v2), +w: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t2, 0, 16n, v2, 0, 16n), h: S.View.same(0n, t, v, two)) -> S.View.same(0n, t2, v2, two):
  ((a, (b, c)), _) = h
  ((Bo.buffer(t, v, ts, t2, v2, 1, d, a), (Bo.buffer(t, v, ts, t2, v2, 2, d, b), Bo.buffer(t, v, ts, t2, v2, 3, d, c))), w)

# the walk t comes to u by the turn from vs to ws
def Made(+two: Nat, +last: Bool, +z: S.Cpu, +vs: Vs(), +t: Mm.Buffers, +z1: S.Cpu, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(Tr.From(two, vs, z), N.Turned(two, vs, t, ws, u)), Gc.And(S.Vars.cpu(ws, z1), Gc.And(S.Placed(z1), S.Control.is(u, 0, 0)))), Gc.And(Gc.And(Yes(Wr.Reads.own(Be.Touched(vs, t), two, last)), Yes(Ls.Touches.may(Gr.U(two), Be.Touched(vs, t)))), Gc.And(Mr.High.all(Be.Touched(vs, t)), Framed(vs, t))))

# what the lane has of it
def Next(+g: N.Prog, +z1: S.Cpu, +u: Mm.Buffers, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers) -> Data:
  +two = N.Prog.two(g)
  Gc.And(Ah.Did(g, 0n, None{}, Cells(), Whole(), vm, more, v, us, v3), Gc.And(Gc.And(Ah.Machine(z1, us), N.Status.now(0n, two, u, v3)), Same(u, v3, two, False{})))

def back(+t: Mm.Buffers, +v: Mm.Buffers, e: Sc.Buffer.same(t, v, 1)) -> Sc.Buffer.same(v, t, 1):
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, 1), Mm.Buffers.at(v, 1), e)

def words(+two: Nat, +u: Mm.Buffers, +v3: Mm.Buffers, h: Se.Lane.view(0n, Lay(), Nil{}, Whole(), u, v3, two)) -> S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v3, 0, 16n):
  (_, (_, (_, (_, k)))) = h
  k

def sees.same(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +u: Mm.Buffers, +v3: Mm.Buffers, +d: Wt.Same(t, v, ts, u, v3), +vw: S.View.same(0n, t, v, two), se: Sees(two, False{}, u, v3)) -> Same(u, v3, two, False{}):
  ((un, _), (_, (a, sc))) = se
  (un, (view(two, t, v, ts, u, v3, d, words(two, u, v3, a), vw), sc))

# the facts that stay as they are
def Known(+g: N.Prog, +last: Bool, +z: S.Cpu, +vm: Vs(), +more: Vs(), +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Tr.From(N.Prog.two(g), vm, z), Gc.And(Gt.Own(more, G.Me(), 0), Re.Room(N.Prog.two(g)))), Gc.And(Gc.And({W.Size(v, 0) == W.Size(t, 0) : Mu()}, Hp.Ex(U32, n => {W.Size(v, 1) == Some{n} : Mu()})), Gc.And(S.Control.is(v, 0, 0), Same(t, v, N.Prog.two(g), last))))

def Gives(+g: N.Prog, +z1: S.Cpu, +u: Mm.Buffers, +vm: Vs(), +more: Vs(), +t: Mm.Buffers, +v: Mm.Buffers) -> Type:
  Sigma<&2, &1, Vs(), us => Sigma<&2, &1, Mm.Buffers, v3 => Next(g, z1, u, vm, more, v, us, v3) & Ah.Rises(0n, v, v3)>>

def step.at(+g: N.Prog, +last: Bool, +z: S.Cpu, +vs: Vs(), +t: Mm.Buffers, +z1: S.Cpu, +ws: Vs(), +u: Mm.Buffers, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +ts: T.Touches(), +ets: {ts == Be.Touched(vs, t) : T.Touches()}, +f: Tr.From(N.Prog.two(g), vs, z), +fm: Tr.From(N.Prog.two(g), vm, z), +cp: S.Vars.cpu(ws, z1), +pl: S.Placed(z1), +cu: S.Control.is(u, 0, 0), +rd: Yes(Wr.Reads.own(Be.Touched(vs, t), N.Prog.two(g), last)), +lo: Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), ts)), +hi: Mr.High.all(ts), +fr: Framed(vs, t),
  +own: Gt.Own(more, G.Me(), 0), +ro: Re.Room(N.Prog.two(g)), +z0: {W.Size(v, 0) == W.Size(t, 0) : Mu()}, +cv: S.Control.is(v, 0, 0), +sa: Same(t, v, N.Prog.two(g), last), +se: Sees(N.Prog.two(g), last, t, v), +r: Se2.Turn(vm, v, us, v3), +al: Se2.Alike(ws, us), +se2: Sees(N.Prog.two(g), False{}, u, v3), +d: Wt.Same(t, v, ts, u, v3)) -> Next(g, z1, u, vm, more, v, us, v3):
  +two = N.Prog.two(g)
  +ca = {(%Equal.sym(T.Touches(), ts, Be.Touched(vs, t), ets) : Yes(To.All.calm(False{}, _)); To.first(vs, t)) : Yes(To.All.calm(False{}, ts))}
  +vw = {L.fst(S.View.same(0n, t, v, two), N.Scan.same(t, v, two), L.snd(N.Unread(last, t, v), Gc.And(S.View.same(0n, t, v, two), N.Scan.same(t, v, two)), sa)) : S.View.same(0n, t, v, two)}
  +li = {Sy.links(two, t, v, ts, u, v3, ro, lo, d) : Il2.Links(two, v, v3)}
  +c3 = {Equal.trans(Mu(), Me.Read(v3, 0, 0), Me.Read(v, 0, 0), Some{0}, Sy.lows(t, v, ts, u, v3, 0, {==}, hi, d), cv) : S.Control.is(v3, 0, 0)}
  (((Inl{(r, looks(two, last, z, vs, vm, t, v, more, v3, us, own, back(t, v, one.of(two, t, v, vw)), r, f, fm, z0, rd, se, fr))}, c3), ((writes(g, ts, t, v, u, v3, ro, lo, hi, ca, d), li), (Sy.calm(0n, Lay(), Nil{}, Nil{}, 0n, Whole(), two, last, t, t, v, u, u, v3, (se, se2), li, Unit{}), Unit{}))),
    (((Tr.cpu.move(ws, us, z1, u, al, cp), pl), Inl{(cu, Inl{c3})}), sees.same(two, t, v, ts, u, v3, d, vw, se2)))

def step.seen(+g: N.Prog, +last: Bool, +z: S.Cpu, +vs: Vs(), +t: Mm.Buffers, +z1: S.Cpu, +ws: Vs(), +u: Mm.Buffers, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, e: Sy.Ends(0n, t, u), +kn: Known(g, last, z, vm, more, t, v), +ma: Made(N.Prog.two(g), last, z, vs, t, z1, ws, u), +se: Sees(N.Prog.two(g), last, t, v), +sn: Se2.Seen(0n, Lay(), Nil{}, Nil{}, 0n, Whole(), N.Prog.two(g), t, t, vm, v, u, vs, ws, us, v3, t3)) -> Gives(g, z1, u, vm, more, t, v):
  ((+fm, (+own, +ro)), ((+z0, _), (+cv, +sa))) = kn
  (((+f, _), (+cp, (+pl, +cu))), ((+rd, +lo), (+hi, +fr))) = ma
  (+r, (+al, (+s2, +d0))) = sn
  (_, (+kp, _)) = s2
  +two = N.Prog.two(g)
  +et = {K.some.inj(Mm.Buffers, u, t3, kp) : {u == t3 : Mm.Buffers}}
  +eb = {Equal.sym(Mm.Buffers, u, t3, et) : {t3 == u : Mm.Buffers}}
  +d = {(%eb : Wt.Same(t, v, Be.Touched(vs, t), _, v3); d0) : Wt.Same(t, v, Be.Touched(vs, t), u, v3)}
  +se2 = {(%eb : Wt.Sees(0n, Lay(), Nil{}, Nil{}, 0n, Whole(), two, False{}, u, _, v3); s2) : Sees(two, False{}, u, v3)}
  (us, (v3, (step.at(g, last, z, vs, t, z1, ws, u, vm, more, v, us, v3, Be.Touched(vs, t), {==}, f, fm, cp, pl, cu, rd, Fi.loose(Be.Touched(vs, t), Gr.U(two), lo), hi, fr, own, ro, z0, cv, sa, se, r, al, se2, d), Sy.rises(0n, Lay(), Nil{}, Nil{}, 0n, Whole(), two, last, t, t, v, u, u, v3, (se, se2), e))))

def step.of(+g: N.Prog, +last: Bool, +z: S.Cpu, +vs: Vs(), +t: Mm.Buffers, +z1: S.Cpu, +ws: Vs(), +u: Mm.Buffers, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, e: Sy.Ends(0n, t, u), +kn: Known(g, last, z, vm, more, t, v), +ma: Made(N.Prog.two(g), last, z, vs, t, z1, ws, u), +se: Sees(N.Prog.two(g), last, t, v), h: Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, v3 => Hp.Ex(Mm.Buffers, t3 => Se2.Seen(0n, Lay(), Nil{}, Nil{}, 0n, Whole(), N.Prog.two(g), t, t, vm, v, u, vs, ws, us, v3, t3))))) -> Gives(g, z1, u, vm, more, t, v):
  (+us, h1) = h
  (+v3, h2) = h1
  (+t3, sn) = h2
  step.seen(g, last, z, vs, t, z1, ws, u, vm, more, v, us, v3, t3, e, kn, ma, se, sn)

def step.go(+g: N.Prog, +last: Bool, +z: S.Cpu, +vs: Vs(), +t: Mm.Buffers, +z1: S.Cpu, +ws: Vs(), +u: Mm.Buffers, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, e: Sy.Ends(0n, t, u), +kn: Known(g, last, z, vm, more, t, v), +ma: Made(N.Prog.two(g), last, z, vs, t, z1, ws, u), +fm: Tr.From(N.Prog.two(g), vm, z), +z0: {W.Size(v, 0) == W.Size(t, 0) : Mu()}, +se: Sees(N.Prog.two(g), last, t, v), +f: Tr.From(N.Prog.two(g), vs, z), +r: Se2.Turn(vs, t, ws, u), +rd: Yes(Wr.Reads.own(Be.Touched(vs, t), N.Prog.two(g), last))) -> Gives(g, z1, u, vm, more, t, v):
  step.of(g, last, z, vs, t, z1, ws, u, vm, more, v, e, kn, ma, se, Se2.seen(0n, Lay(), Nil{}, Nil{}, 0n, Whole(), N.Prog.two(g), last, z, t, t, vm, v, u, vs, ws, z0, f, fm, r, se, owns(Be.Touched(vs, t), N.Prog.two(g), last, t, rd, To.first(vs, t), Th.code(Ma.Turn(), 0, 0, 0, vs, t, Tm.Sizes(t), Me.St{ws, u}, r, {==}))))

# LEMMA. One turn of the walk is one of the lane, which then sees the walk behind it
def step(+g: N.Prog, +last: Bool, +z: S.Cpu, +vs: Vs(), +t: Mm.Buffers, +z1: S.Cpu, +ws: Vs(), +u: Mm.Buffers, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, e: Sy.Ends(0n, t, u), +kn: Known(g, last, z, vm, more, t, v), +ma: Made(N.Prog.two(g), last, z, vs, t, z1, ws, u)) -> Gives(g, z1, u, vm, more, t, v):
  ((+fm, _), ((+z0, +sz), (_, +sa))) = kn
  (((+f, (_, +r)), _), ((+rd, _), _)) = ma
  step.go(g, last, z, vs, t, z1, ws, u, vm, more, v, e, kn, ma, fm, z0, sees(N.Prog.two(g), last, t, v, sz, sa), f, r, rd)
