# X2: a dispatch between two turns
# ================================
#
# dispatch: X.Dispatch.law of lanes_x2.bend in the place boots, from Module.law, Boots.law and Done.law of lanes_x2_laws.bend. After it the place is boots with fewer steps, or works.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/run_steps.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

import ./lanes_x2_works.bend as Wk

# How many dispatches are left
# ----------------------------

def counts.on(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +o: Br.Says, +i: Nat, +j: Nat, +h: Lo.Le(1n+j, i), c: X.Counts(left, X.Place.boots{o, i}, z, s, xs)) -> Wk.Counted(left, X.Place.boots{o, j}, z, s, xs):
  match left c:
    case None{} _:
      Tuple{None{}, Tuple{Unit{}, Unit{}}}
    case Some{+n} Tuple{+r, Tuple{+le, +g}}:
      Tuple{Some{Nat.add(j, r)}, Tuple{Wk.fewer.sum(j, i, r, n, h, le), Tuple{r, Tuple{K.le.refl(Nat.add(j, r)), g}}}}

def rest.nil(y: Fs.Turn, +z: X.Fixed, +m: Nat) -> X.Rest.after(Nil{}, z, y, m):
  Unit{}

def rest.con(y: Fs.Turn, +i: T.Bytes(), +us: X.Bs(), +z: X.Fixed, +m: Nat, h: X.Rest.next(y, i, m, s2 => m2 => X.Rest(us, z, s2, m2))) -> X.Rest.after(Con{i, us}, z, y, m):
  match y:
    case Fs.Turn.ask{_, _}:
      h
    case Fs.Turn.halt{_}:
      Unit{}
    case Fs.Turn.none{}:
      Unit{}
    case Fs.Turn.wrong{}:
      Unit{}
    case Fs.Turn.more{}:
      Unit{}

# The steps q of the turn that begins, when they are known, and then the count from before its first call on
def Known(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Data:
  Hp.Ex(Maybe<&2, Nat>, q => Gc.And(L.Ends(q, z, s), X.Counts(left, X.Place.works{L.Start(q, z)}, z, s, xs)))

def known.le(+i: Nat, +r: Nat, +n: Nat, +d: Nat, +h: Lo.Le(1n, i), +l: Lo.Le(Nat.add(i, r), n), +g: Lo.Le(d, r)) -> Lo.Le(1n+d, n):
  K.le.trans(1n+d, 1n+r, n, g, Wk.fewer.sum(0n, i, r, n, h, l))

def known.of(xs: X.Bs(), +z: X.Fixed, +s: Fl.Step, +n: Nat, +i: Nat, +r: Nat, +h: Lo.Le(1n, i), +l: Lo.Le(Nat.add(i, r), n), g: X.Rest(xs, z, s, r)) -> Known(Some{n}, z, s, xs):
  match xs g:
    case Nil{} Tuple{+b, Tuple{+v, Tuple{+c, Tuple{+m, Tuple{+e, Tuple{+q, Tuple{+le, _}}}}}}}:
      +d = {Nat.add(X.Done.steps(X.Fixed.size(z), s, v, Nil{}), m) : Nat}
      Tuple{Some{b}, Tuple{Tuple{v, e}, Tuple{b, Tuple{v, Tuple{1n+X.Cap(X.Fixed.size(z), b), Tuple{m, Tuple{e, Tuple{{==}, Tuple{known.le(i, r, n, Nat.add(X.Cap(X.Fixed.size(z), b), d), h, l, (%q : Lo.Le(Nat.add(_, d), r); le)), rest.nil(Fs.Val.turn(v), z, m)}}}}}}}}}
    case Con{+a, +us} Tuple{+b, Tuple{+v, Tuple{+c, Tuple{+m, Tuple{+e, Tuple{+q, Tuple{+le, +f}}}}}}}:
      +d = {Nat.add(X.Done.steps(X.Fixed.size(z), s, v, Con{a, us}), m) : Nat}
      Tuple{Some{b}, Tuple{Tuple{v, e}, Tuple{b, Tuple{v, Tuple{1n+X.Cap(X.Fixed.size(z), b), Tuple{m, Tuple{e, Tuple{{==}, Tuple{known.le(i, r, n, Nat.add(X.Cap(X.Fixed.size(z), b), d), h, l, (%q : Lo.Le(Nat.add(_, d), r); le)), rest.con(Fs.Val.turn(v), a, us, z, m, f)}}}}}}}}}

def known(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +i: Nat, +h: Lo.Le(1n, i), c: X.Counts(left, X.Place.boots{Br.Says.has{}, i}, z, s, xs)) -> Known(left, z, s, xs):
  match left c:
    case None{} _:
      Tuple{None{}, Tuple{Unit{}, Unit{}}}
    case Some{+n} Tuple{+r, Tuple{+le, +g}}:
      known.of(xs, z, s, n, i, r, h, le, g)

# The state after it
# ------------------

def Session(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +o: Br.Says) -> Data:
  Gc.And(X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), Gc.And(X.Fixed.fine(z), X.Free.fit(X.Run.free(X.Fixed.run(z)), xs)))

# it is still between two turns
def next.on(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +u: Mm.Buffers, +o: Br.Says, +i: Nat, +same: Session(z, t, n, us, asked, k, j, s, xs, qs, o), +few: Gc.And(L.Epoch.few(e), Gc.Le(1n, w0)), +flat: Wk.Flat(u), +kp: L.Kept(z, u), cn: Wk.Counted(left, X.Place.boots{o, i}, z, s, xs),
  bo: Br.Boots(False{}, i, X.Fixed.driver(z), o, X.Turn.of(z, s, X.Bank(odd), e, w0), xs, u)) -> Wk.Next(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, u):
  match same kp cn:
    case Tuple{+wh, +fi} Tuple{+sz, +ct} Tuple{+l, Tuple{+fw, +co}}:
      +b = {Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, flat) : {u == Mm.Buffers.settle(u) : Mm.Buffers}}
      Tuple{X.Pos{X.Place.boots{o, i}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, l}, Tuple{Tuple{Tuple{bo, (%b : X.Sized(X.Fixed.two(z), X.Fixed.most(z), _); sz)},
        Tuple{wh, Tuple{fi, Tuple{Tuple{few, (%b : S.Control.is(_, 1, 1); ct)}, co}}}}, Tuple{fw, Tuple{{==}, {==}}}}}

# all lanes work now, or the turn is over already
def next.known(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +u: Mm.Buffers, done: L.Done.law(), +same: Session(z, t, n, us, asked, k, j, s, xs, qs, Br.Says.has{}), +w1: Gc.Le(1n, w0), +flat: Wk.Flat(u), +q: Maybe<&2, Nat>, +cn: X.Counts(left, X.Place.works{L.Start(q, z)}, z, s, xs),
  h: Sigma<U32, e2 => L.Epoch.few(e2) & L.Left(z, X.Turn.of(z, s, X.Bank(odd), e2, w0), L.Start(q, z), u)>) -> Sigma<U32, e2 => Wk.Next(z, t, n, us, asked, k, j, s, xs, qs, odd, e2, w0, left, u)>:
  match h:
    case Tuple{+e2, Tuple{+fw, lf}}:
      Tuple{e2, Wk.left.of(z, t, n, us, asked, k, j, s, xs, qs, odd, e2, w0, L.Start(q, z), left, u, done, same, Tuple{fw, w1}, flat, cn, lf)}

def next.begin(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +u: Mm.Buffers, done: L.Done.law(), +same: Session(z, t, n, us, asked, k, j, s, xs, qs, Br.Says.has{}), +w1: Gc.Le(1n, w0), +flat: Wk.Flat(u), kn: Known(left, z, s, xs), h: L.Begun(z, s, X.Bank(odd), w0, u)) -> Sigma<U32, e2 => Wk.Next(z, t, n, us, asked, k, j, s, xs, qs, odd, e2, w0, left, u)>:
  match kn:
    case Tuple{+q, Tuple{+en, +cn}}:
      next.known(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, u, done, same, w1, flat, q, cn, h(q)(en))

# The law
# -------

# the step where the next turn starts, or where the last one did, is the start of a turn. LAW, link3
def Legal.law() -> Type:
  @+z: X.Fixed -> @+w: X.Pos -> X.Fixed.fine(z) -> X.Where(z, w) -> L.Legal(z, X.Pos.s(w))

def Goes(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next) -> Type:
  X.Dispatched(z, X.Pos{X.Place.boots{o, i}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, x)

def joined(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next, +c: Ln.Code, +u: Mm.Buffers, a: On.Served(X.Fixed.b(z), X.Fixed.host(z), c, u, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), +odd2: Bool, +e2: U32, +w: Nat, b: Wk.Next(z, t, n, us, asked, k, j, s, xs, qs, odd2, e2, w, left, u)) ->
  Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, x):
  match b:
    case Tuple{+v, Tuple{h, c1}}:
      Tuple{c, Tuple{u, Tuple{v, Tuple{a, Tuple{h, c1}}}}}

def begun(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next, +c: Ln.Code, +u: Mm.Buffers, +w: Nat, a: On.Served(X.Fixed.b(z), X.Fixed.host(z), c, u, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), b: Sigma<U32, e2 => Wk.Next(z, t, n, us, asked, k, j, s, xs, qs, Bool.not(odd), e2, w, left, u)>) -> Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, x):
  match b:
    case Tuple{+e2, nx}:
      joined(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, x, c, u, a, Bool.not(odd), e2, w, nx)

def after(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next, +c: Ln.Code, +u: Mm.Buffers, +w: Nat, done: L.Done.law(), +same: Session(z, t, n, us, asked, k, j, s, xs, qs, o), +few: Gc.And(L.Epoch.few(e), Gc.Le(1n, w)), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs),
  h: L.Booted(z, s, X.Bank(Bool.not(odd)), e, w, i, o, xs, u), a: Wk.Flat(u) & On.Served(X.Fixed.b(z), X.Fixed.host(z), c, u, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs)) -> Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, x):
  match few h a:
    case few1 Tuple{Tuple{_, +kp}, Inl{Tuple{+i2, Tuple{+lt, bo}}}} Tuple{+flat, sv}:
      +odd2 = {Bool.not(odd) : Bool}
      joined(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, x, c, u, sv, odd2, e, w, next.on(z, t, n, us, asked, k, j, s, xs, qs, odd2, e, w, left, u, o, i2, same, few1, flat, kp, counts.on(left, z, s, xs, o, i, i2, lt, cn), bo))
    case Tuple{_, +w1} Tuple{Tuple{+i1, +kp}, Inr{Tuple{+eo, bg}}} Tuple{+flat, sv}:
      begun(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, x, c, u, w, sv, next.begin(z, t, n, us, asked, k, j, s, xs, qs, Bool.not(odd), e, w, left, u, done, (%eo : Session(z, t, n, us, asked, k, j, s, xs, qs, _); same), w1, flat, known(left, z, s, xs, i, i1, (%eo : X.Counts(left, X.Place.boots{_, i}, z, s, xs); cn)), bg))

def ran(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next, +c: Ln.Code, +m: Nat, +r: Ds.Run, +w: Nat, +ex: {x == Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}, +le: Lo.Le(m, X.Fixed.b(z)),
  done: L.Done.law(), +same: Session(z, t, n, us, asked, k, j, s, xs, qs, o), +few: Gc.And(L.Epoch.few(e), Gc.Le(1n, w)), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), h: Sigma<Mm.Buffers, u => Od.Done(m, c, u, r, order) & L.Booted(z, s, X.Bank(Bool.not(odd)), e, w, i, o, xs, u)>) -> Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, x):
  match h:
    case Tuple{+u, Tuple{d, bo}}:
      after(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, x, c, u, w, done, same, few, cn, bo, Wk.served(z, m, c, u, r, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs, ex, le, d))

def boots.at(boots: L.Boots.law(), +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +m: Nat, +order: List<&2, Nat>) -> L.Boots.goes(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order):
  boots(z)(s)(r)(e)(w)(d)(w0)(k)(o)(xs)(bs)(ls)(c)(m)(order)

def boots.use(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +m: Nat, +order: List<&2, Nat>, g: L.Boots.goes(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order), +l: L.Legal(z, s), +w1: Gc.Le(1n, w0), bo: Br.Boots(True{}, k, X.Fixed.driver(z), o, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs), +fi: M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)), sts: M.Starts(d, ls, c, m, Mm.Buffers.settle(bs)),
  +kp: Gc.And(L.Kept(z, Mm.Buffers.settle(bs)), L.Epoch.few(e))) -> L.Boots.after(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order):
  g(l)(w1)(bo)(fi)(sts)(kp)

def started(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, boots: L.Boots.law(), legal: Legal.law(), done: L.Done.law(), +same: Session(z, t, n, us, asked, k, j, s, xs, qs, o), +b1: Mm.Buffers, bo: Br.Boots(True{}, i, X.Fixed.driver(z), o, X.Turn.of(z, s, X.Bank(odd), e, w0), xs, b1), +sz: X.Sized(X.Fixed.two(z), X.Fixed.most(z), Mm.Buffers.settle(b1)), +fw: L.Epoch.few(e), +w1: Gc.Le(1n, w0), +ct: S.Control.is(Mm.Buffers.settle(b1), 1, 1),
  +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), +eb: {On.Fresh(bs, Sv.Spirv.turn(ts)) == b1 : Mm.Buffers}, h: L.Started(z, order, ts, gs, xs, qs, bs)) -> Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs)):
  match same h:
    case Tuple{+wh, Tuple{+fine, +fit}} Tuple{M.Disp{+dn, +dz, +dk}, Tuple{+ls, Tuple{+c, Tuple{+r, Tuple{Tuple{+ex, +le}, Tuple{sts, Tuple{+f1, Tuple{Tuple{+w2, +f2}, +f3}}}}}}}}:
      +d = {M.Disp{dn, dz, dk} : M.Disp}
      +w = {M.Wide(dn) : Nat}
      +odd2 = {Bool.not(odd) : Bool}
      +t1 = {X.Turn.of(z, s, X.Bank(odd2), e, w) : N.Turn}
      +t0 = {X.Turn.of(z, s, X.Bank(odd), e, w0) : N.Turn}
      +el = {Equal.sym(N.Turn, M.Turn.last(t1, w0), t0, Wk.turn.last(z, s, odd, e, w0, w)) : {t0 == M.Turn.last(t1, w0) : N.Turn}}
      ran(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs), c, Nat.mul(dn, r), Ds.Run.on{ls, Mm.Buffers.settle(b1)}, w,
        (%eb : {Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs) == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{ls, Mm.Buffers.settle(_)}, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}; ex), le, done, Tuple{wh, Tuple{fine, fit}}, Tuple{fw, w2}, cn,
        boots.use(z, s, X.Bank(odd2), e, w, d, w0, i, o, xs, b1, ls, c, r, order, boots.at(boots, z, s, X.Bank(odd2), e, w, d, w0, i, o, xs, b1, ls, c, r, order), legal(z)(X.Pos{X.Place.boots{o, i}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left})(fine)(wh), w1, (%el : Br.Boots(True{}, i, X.Fixed.driver(z), o, _, xs, b1); bo),
          (%eb : M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(_)); Tuple{f1, Tuple{Tuple{w2, f2}, f3}}), (%eb : M.Starts(d, ls, c, r, Mm.Buffers.settle(_)); sts), Tuple{Tuple{sz, ct}, fw}))

# LAW: Dispatch.law in this place
def dispatch(module: L.Module.law(), boots: L.Boots.law(), legal: Legal.law(), done: L.Done.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, h: X.Held(True{}, z, X.Pos{X.Place.boots{o, i}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, On.Fresh(bs, Sv.Spirv.turn(ts)))) ->
  Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, X.Goes(z, X.Pos{X.Place.boots{o, i}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  match h:
    case Tuple{Tuple{bo, +sz}, Tuple{+wh, Tuple{Tuple{+fine, +fit}, Tuple{Tuple{Tuple{+fw, +w1}, +ct}, +cn}}}}:
      started(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, bs, boots, legal, done, Tuple{wh, Tuple{fine, fit}}, On.Fresh(bs, Sv.Spirv.turn(ts)), bo, sz, fw, w1, ct, cn, {==}, module(z)(order)(ts)(gs)(xs)(qs)(bs)(fine)(ct)(sz))
