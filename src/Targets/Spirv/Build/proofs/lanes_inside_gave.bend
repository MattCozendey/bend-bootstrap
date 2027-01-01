# A helper does not give up in a turn that goes
# =============================================
#
# The walk is at an instruction at which a helper gives up (N.Gives.out). Then the kind of the turn of the lane fails, so it is none of those that go. LEMMA gives. It wants that the head touches only what the lane may (Says).

import Base
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_inside_poor.bend as Po
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_head.bend as Hd
import ./lanes_inside_part.bend as Pt
import ./lanes_inside_touch.bend as To
import ./lanes_inside_owned.bend as Ow
import ./lanes_over_run.bend as Ov
import ./lanes_turns.bend as Tu
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_store.bend as Sr
import ./lanes_own_notes.bend as On
import ./lanes_kept_rule.bend as Kr
import ./lanes_block.bend as Bl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_rule.bend as Os
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_turn.bend as Wt
import ./lanes_lane.bend as L
import ./lanes_inside_onward.bend as Onw
import ./lanes_inside_quit.bend as Qi
import ./lanes_inside_kind.bend as Ki
import ./lanes_inside_stood.bend as Sta
import ./lanes_host_starts.bend as Hs
import ./lanes_behind_here.bend as Bh
import ./lanes_behind_start.bend as Bst
import ./lanes_rest.bend as Re
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_inside_ahead.bend as Ah
import ./lanes_known_on.bend as Ko
import ./lanes_inside_goes.bend as Go
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_behind_ground.bend as Bg
import ./lanes_main.bend as Lms
import ./lanes_inside_stay.bend as Is2
import ./lanes_meets.bend as Mt
import ../../Shader/proofs/code.bend as C

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Mu32() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The word that it reads
# ----------------------

# at flat_get a helper that does not fail has a word that says where the arrays are
def not.far(b: Bool, +c: U32, +k: U32, +x: U32, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +us: Vs(), +la: Qi.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qi.Help.er(me), +mu: Qi.Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a: R.Is(Mu.Num(), us, v, k),
  +hk: {U32.and(c, 127) == k : U32}, +hu: R.Is(Ma.X(), us, v, x), +e: {U32.is_eq(c, 43) == b : Bool}) -> Gc.Alt({b == False{} : Bool}, Gc.And({U32.is_ge(x, 64) == False{} : Bool}, {U32.is_eq(x, 8) == False{} : Bool})):
  match b:
    case False{}:
      Inl{{==}}
    case True{}:
      +ek = {Po.num.of(c, k, 43, e, hk, {==}) : {k == Po.Get() : U32}}
      Inr{Po.near.of(us, more, v, x, hu, Qi.get(n, vm, more, v, bs, start, size, wd, me, us, v, la, ne, mu, h, (%ek : R.Is(Mu.Num(), us, v, _); a)))}

def none.vals(+w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +y: U32, +vm: Vs(), +xs: Vs(), +us: Vs(), +n: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +la: Qi.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qi.Help.er(me), +mu: Qi.Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})),
  +r: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a: R.Is(Mu.Num(), xs, w, k), +a2: R.Is(Mu.Num(), us, v, k), +q: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Vs()}, +hy: R.Is(N.Gives.out(), xs, w, y),
  c: Sigma<&2, &2, U32, c => R.Is(Ma.V(Ma.Code()), xs, w, c)>, x: Sigma<&2, &2, U32, x => R.Is(Ma.X(), xs, w, x)>) -> {0 == y : U32}:
  (+c0, +hc) = c
  (+x0, +hx) = x
  +hk = {Tr.at.one(U32.and(c0, 127), k, Me.Exp.eval(Mu.Num(), 0, xs, w), Ov.code.is(xs, w, c0, hc), a) : {U32.and(c0, 127) == k : U32}}
  Tr.at.one(0, y, Me.Exp.eval(N.Gives.out(), 0, xs, w), Po.out(xs, w, c0, x0, hc, hx, Po.not.set(U32.is_eq(c0, 57), c0, k, n, vm, more, v, bs, start, size, wd, me, us, la, ne, mu, r, a2, hk, {==}),
    not.far(U32.is_eq(c0, 43), c0, k, x0, n, vm, more, v, bs, start, size, wd, me, us, la, ne, mu, r, a2, hk, Ts.value(Ma.X(), Ts.Seen(), xs, us, v, x0, {==}, q, hx), {==})), hy)

def zero.no(+y: U32, +e: {0 == y : U32}, h: Yes(U32.is_ne(y, 0))) -> Empty:
  K.ff(Empty, (%Equal.sym(U32, 0, y, e) : Yes(U32.is_ne(_, 0)); h))

# LEMMA. Both are at the same head, and the walk gives up there: then the kind of the helper fails
def none(+vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +y: U32, +xs: Vs(), +n: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +la: Qi.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qi.Help.er(me), +mu: Qi.Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +hy: R.Is(N.Gives.out(), xs, w, y), +ny: Yes(U32.is_ne(y, 0)), h: Hp.Ex(Vs(), us => Hx.Head(vs, vm, w, v, k, xs, us))) -> Empty:
  (+us, h1) = h
  ((_, +r), ((+a, +a2), (+q, (+fx, _)))) = h1
  zero.no(y, none.vals(w, v, k, y, vm, xs, us, n, more, bs, start, size, wd, me, la, ne, mu, r, a, a2, q, hy, La.total(Ma.V(Ma.Code()), xs, w, {==}, Ov.fits.full(xs, fx)), La.total(Ma.X(), xs, w, {==}, Ov.fits.full(xs, fx))), ny)

# The head, with what is known of its touches alone
# -------------------------------------------------

def from.vars(z: S.Cpu, +two: Nat) -> Tr.From(two, S.Cpu.vars(z, Gr.U(two)), z):
  match z:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      (Onw.full.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), (({==}, ({==}, ({==}, ({==}, {==})))), {==}))

def head.back(+l: Nat, +g: N.Prog, +ks: Os.Spots(), +s: S.Space, +ys: N.Halfs(), +n: Nat, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +a: R.Is(Mu.Num(), xs, w, k), fs: Tr.From(N.Prog.two(g), vs, zh), fm: Tr.From(N.Prog.two(g), vm, zh), e: Wt.After(Ks.Turn.head(), l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, t, v, xs, w, w)) -> Hp.Ex(Vs(), us => Hx.Head(vs, vm, w, v, k, xs, us)):
  (+f1, (+c1, +t1)) = fs
  (+f2, (+c2, +t2)) = fm
  (+v2, e1) = e
  (_, e2) = e1
  (+r, _) = e2
  Hx.head.as(vs, vm, w, v, k, xs, h, a, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, vm, v, Me.St{xs, v}, Ts.flow.head(), Wm.agree(vs, vm, zh, Gr.U(N.Prog.two(g)), f1, f2, c1, c2, t1, t2), f1, f2, (%Hd.still(vs, v, xs, v2, r) : Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, _); r)))

# what the turns say of the head at which a helper gives up
def Says(+n9: Nat, +x: Ss.Fix, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +s: S.Space, +l: Nat, +two: Nat, +last: Bool, +z: S.Cpu, +w: Mm.Buffers) -> Data:
  Pt.Good(Kr.Rule(n9, x, p), On.Notes(ys, n, s), l, two, last, T.Code.touches(Ks.Turn.head(), 0, 0, 0, S.Cpu.vars(z, Gr.U(two)), w))

def num.of(+xs: Vs(), +w: Mm.Buffers, h: Sigma<&2, &2, U32, c => R.Is(Ma.V(Ma.Code()), xs, w, c)>) -> Sigma<&2, &2, U32, k => R.Is(Mu.Num(), xs, w, k)>:
  (+c, +hc) = h
  (U32.and(c, 127), Ov.code.is(xs, w, c, hc))

def total.num(+xs: Vs(), +w: Mm.Buffers, +f: Gt.Full(xs)) -> Sigma<&2, &2, U32, k => R.Is(Mu.Num(), xs, w, k)>:
  num.of(xs, w, La.total(Ma.V(Ma.Code()), xs, w, {==}, Ov.fits.full(xs, f)))

def gives.at(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +z: S.Cpu, +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +y: U32, +xs: Vs(), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu32()}, +st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), +se: Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v), +fm: Tr.From(N.Prog.two(g), vm, z),
  +la: Qi.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qi.Help.er(me), +mu: Qi.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +sa: Says(n9, x, p, ys, n, s, l, N.Prog.two(g), last, z, w), +h: Gt.Runs(Ks.Turn.head(), 0, 0, S.Cpu.vars(z, Gr.U(N.Prog.two(g))), w, xs, w), +hy: R.Is(N.Gives.out(), xs, w, y), +ny: Yes(U32.is_ne(y, 0)), k: Sigma<&2, &2, U32, k => R.Is(Mu.Num(), xs, w, k)>) -> Empty:
  (+k0, +a) = k
  +vs = {S.Cpu.vars(z, Gr.U(N.Prog.two(g))) : Vs()}
  none(vs, vm, w, v, k0, y, xs, n1, more, bs, start, size, wd, me, la, ne, mu, hy, ny, head.back(l, g, ks, s, ys, n, z, vs, vm, w, t, v, k0, xs, h, a, from.vars(z, N.Prog.two(g)), fm,
    Pt.code(Ks.Turn.head(), n9, g, x, l, cs, m, ks, s, p, ys, n, last, vs, t, v, xs, w, w, h, z0, st, sa, To.code(Ow.Helps(l), Ks.Turn.head(), 0, 0, 0, vs, w, To.head.ok(Ow.Helps(l))), se)))

# LEMMA. The walk gives up at z and w, and the lane is there
def gives(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +z: S.Cpu, +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu32()}, +st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), +se: Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v), +fm: Tr.From(N.Prog.two(g), vm, z),
  +la: Qi.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qi.Help.er(me), +mu: Qi.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +sa: Says(n9, x, p, ys, n, s, l, N.Prog.two(g), last, z, w), up: Tu.Gives.up(N.Prog.two(g), z, w)) -> Empty:
  match up:
    case Tuple{+xs, Tuple{+y, Tuple{+h, Tuple{+hy, +ny}}}}:
      gives.at(n9, g, x, l, cs, m, ks, s, p, ys, n, last, z, vm, w, t, v, n1, more, bs, start, size, wd, me, y, xs, z0, st, se, fm, la, ne, mu, sa, h, hy, ny, total.num(xs, w, Gt.wide.full(Ks.Turn.head(), 0, 0, S.Cpu.vars(z, Gr.U(N.Prog.two(g))), w, xs, w, {==}, Onw.full.vars(z, Gr.U(N.Prog.two(g))), h)))

# The lane that stands in its call
# --------------------------------

# what the walk shows there: Next.Gave of ./lanes_next_turn.bend where the lane is, and what the turns say of this head
def Shown(+h: L.Here, +own: Maybe<&2, S.Own>, +es: Es(), +s: S.Space, at: Ah.At, now: Ah.Now, +pg: Nat, +p: Bl.Where) -> Data:
  match at now:
    case Ah.At{_, _, _, _, _, +ns, +ms} Ah.Now{_, +z, +w, _, +last}:
      Gc.And(Gc.Lt(0n, L.Here.l(h)), Gc.And(Tu.Gives.up(Go.Two(h), z, w), Says(Hs.Word.count(), Go.Fx(h, pg), p, ms, N.Task.count(own, es, ns), s, L.Here.l(h), Go.Two(h), last, z, w)))

def helper(l: Nat, +lt: Gc.Lt(0n, l), +h: Gc.Le(1n+l, 64n)) -> Qi.Help.er(Gr.U(l)):
  match l lt h:
    case 0n lt _:
      K.ff(Qi.Help.er(Gr.U(0n)), lt)
    case 1n+(+i) _ +h:
      Is2.num(1n+i, h)

def sees.of(+g: N.Prog, +l: Nat, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: Vs(), +v: Mm.Buffers, h: Onw.Told(g, l, cs, s, x0, u0, m, ks, hs, ys, n, j, z, w, t, last, vm, v)) -> Gc.And(S.Vars.cpu(vm, z), Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v)):
  (_, (((+c, _), ((_, +un), +ar)), (+kp, ((_, +vw), +sc)))) = h
  (c, ((un, ar), (kp, (vw, sc))))

def gone(+h: L.Here, +x: Me.St, +q: L.Deed, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +pg: Nat, +p: Bl.Where, at: Ah.At, now: Ah.Now, +go: Qi.Goes(q), la: Ki.Lane(h, x, q, vm, more), +hl: Gc.Le(1n+L.Here.l(h), 64n), sd: Sta.Stood(h, cs, s, at, pg, p), +sr: Ah.Start.is(Ist.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), +on: Ah.Goes.on(Ist.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vm, Bg.V0(h, x)), sh: Shown(h, own, es, s, at, now, pg, p)) -> Empty:
  match at now la sd sr on sh:
    case Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Ah.Now{+j, +z, +w, +t, +last} Tuple{Tuple{Tuple{+li, +dq}, Tuple{+fm, +tm}}, Tuple{_, +sv}} Tuple{+st, _} +sr +on Tuple{+lt, Tuple{+up, +sa}}:
      +g = Ist.Prog(I.Tn(h))
      +l = L.Here.l(h)
      +v = {Bg.V0(h, x) : Mm.Buffers}
      +wd = Lms.Turn.w(I.Tn(h))
      +cn = {N.Task.count(own, es, ns) : Nat}
      +to = {Onw.open(g, l, own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v, on) : Onw.Told(g, l, cs, s, x0, u0, m, ks, hs, ms, cn, j, z, w, t, last, vm, v)}
      +se = {sees.of(g, l, cs, s, x0, u0, m, ks, hs, ms, cn, j, z, w, t, last, vm, v, to) : Gc.And(S.Vars.cpu(vm, z), Wt.Sees(l, N.Prog.layout(g), ks, ms, cn, s, N.Prog.two(g), last, w, t, v))}
      gives(Hs.Word.count(), g, Go.Fx(h, pg), l, cs, Bh.Mem(l, m), ks, s, p, ms, cn, last, z, vm, w, t, v, Gr.U(l), more, C.St.bs(x), Ko.Start(l, Go.Two(h)), Ko.Size(Go.Two(h)), Gr.U(wd), Gr.U(l),
        Is2.start.size(g, l, cs, s, x0, u0, m, ks, hs, ms, cn, j, z, w, t, last, vm, v, c, k, sv, to, Bst.called(g, l, own, c, es, k, cs, s, x0, u0, m, ks, hs, ns, ms, sr)),
        st, K.p2.snd(S.Vars.cpu(vm, z), Wt.Sees(l, N.Prog.layout(g), ks, ms, cn, s, N.Prog.two(g), last, w, t, v), se), (fm, (K.p2.fst(S.Vars.cpu(vm, z), Wt.Sees(l, N.Prog.layout(g), ks, ms, cn, s, N.Prog.two(g), last, w, t, v), se), tm)),
        li, helper(l, lt, hl), (%Equal.sym(L.Deed, L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), C.St.bs(x)}), q, dq) : Qi.Goes(_); go), sa, up)

def start.of(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now)) -> Gc.And(Ah.Start.is(Ist.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), Gc.And(Ah.Space.is(L.Here.l(h), cs, s), Re.Room(Go.Two(h)))):
  match to:
    case Tuple{Tuple{Tuple{_, Tuple{_, +sp}}, Tuple{Tuple{Tuple{Tuple{_, +ro}, _}, _}, _}}, Tuple{Tuple{+sr, _}, _}}:
      (sr, (sp, ro))

def no.gave.of(+q: L.Deed, +h: L.Here, +x: Me.St, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +go: Qi.Goes(q), +on: Ah.Goes.on(Ist.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vm, Bg.V0(h, x)), +pc: Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n), +sh: Shown(h, own, es, s, at, now, pg, p),
  la: Gc.And(Ki.Lane(h, x, q, vm, more), Gc.Le(1n+L.Here.l(h), 64n)), sb: Gc.And(Ah.Start.is(Ist.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), Gc.And(Ah.Space.is(L.Here.l(h), cs, s), Re.Room(Go.Two(h))))) -> Empty:
  match la sb:
    case Tuple{+la, +hl} Tuple{+sr, Tuple{+sp, +ro}}:
      gone(h, x, q, cs, own, c, es, vm, more, s, k, pg, p, at, now, go, la, hl, Sta.stood(h, own, c, es, cs, s, k, at, now, pg, d, p, n, sp, hl, ro, pc), sr, on, sh)

# LEMMA. No lane whose turn goes stands where a helper gives up
def no.gave(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now), +pc: Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n), +sh: Shown(h, own, es, s, at, now, pg, p)) -> Empty:
  no.gave.of(q, h, x, cs, own, c, es, vm, more, s, k, at, now, pg, d, p, n, Ki.goes.of(q, Ki.among(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to)), Ki.goes.on(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to), pc, sh, Ki.lane(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to), start.of(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to))
