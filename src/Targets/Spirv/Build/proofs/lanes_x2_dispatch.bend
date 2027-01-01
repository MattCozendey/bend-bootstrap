# X2: one dispatch of the first module
# ====================================
#
# LAW: First.law of ./lanes_x2_join.bend. The stages of the program in it are in lanes_x2_two.bend and lanes_x2_early.bend. What the two machines have together is in lanes_x2_once.bend. Here: the counts.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/once.bend as Oe
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_loop.bend as Lo
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_call.bend as Ca
import ./lanes_x2_enough.bend as En
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_session.bend as Sn
import ./lanes_x2_wait.bend as Xw
import ./lanes_x2_once.bend as O
import ./lanes_x2_rest.bend as Rs
import ./lanes_x2_two.bend as Tw
import ./lanes_x2_early.bend as Ey
import ./lanes_x2_word.bend as Wo
import ./lanes_x2_firsts.bend as Jo
import ./lanes_x2_code.bend as Xc

def MU() -> Data:
  Maybe<&2, U32>

# WHAT IS USED: the law of one turn behind a call, for any number of turns
def Uses.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> L.Legal(z, s) -> @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), s)

# The counts
# ----------

def Next(c: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match c:
    case Some{+a}:
      Some{X.Pred(a)}
    case None{}:
      None{}

# a dispatch was left
def Live(c: Maybe<&2, Nat>) -> Data:
  match c:
    case Some{+a}:
      Gc.Le(1n, a)
    case None{}:
      Unit

def pred(x: Nat, a: Nat, h: Gc.Le(1n+x, a)) -> Gc.Le(x, X.Pred(a)):
  match a h:
    case 0n no:
      K.ff(Gc.Le(x, 0n), no)
    case 1n+_ l:
      l

def one(+x: Nat, +a: Nat, h: Gc.Le(1n+x, a)) -> Gc.Le(1n, a):
  K.le.trans(1n, 1n+x, a, K.le.add(1n, x), h)

def under.way(c: Maybe<&2, Nat>, +f: Nat, +l: Nat, +n: Nat, +k: Nat, +j: Nat, +le: Gc.Le(1n+j, k), g: O.Gone(c, f, l, n), u: X.Under(c, X.Less(f, n), k)) -> Gc.And(Live(c), X.Under(Next(c), X.Less(Nat.add(f, l), n), j)):
  match c g u:
    case None{} _ _:
      (Unit{}, Unit{})
    case Some{+a} +h1 +h2:
      +p = X.Less(f, n)
      +q = X.Less(Nat.add(f, l), n)
      +h = {Li.lin([q, p, k, j, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}, {==}, (h1, (h2, (le, {==})))) : Gc.Le(1n+Nat.add(q, j), a)}
      (one(Nat.add(q, j), a, h), pred(Nat.add(q, j), a, h))

def under.behind(c: Maybe<&2, Nat>, +f: Nat, +l: Nat, +n: Nat, +k: Nat, g: O.Gone(c, f, l, n), u: X.Under(c, X.Less(f, n), k)) -> Gc.And(Live(c), X.Under(Next(c), X.Less(Nat.add(f, l), n), 0n)):
  match c g u:
    case None{} _ _:
      (Unit{}, Unit{})
    case Some{+a} +h1 +h2:
      +p = X.Less(f, n)
      +q = X.Less(Nat.add(f, l), n)
      +h = {Li.lin([q, p, k, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.v{3n}, {==}, (h1, (h2, {==}))) : Gc.Le(1n+Nat.add(q, 0n), a)}
      (one(Nat.add(q, 0n), a, h), pred(Nat.add(q, 0n), a, h))

def enough.of(free: Bool, c: Maybe<&2, Nat>, +q: Fp.Prog, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +n: Nat, h: En.Enough(free, c, q, i, rs, pages, n)) -> En.Enough(free, Next(c), q, i, rs, pages, n):
  match free c h:
    case True{} Some{+a} x:
      x
    case True{} None{} x:
      x
    case False{} Some{+a} x:
      x
    case False{} None{} x:
      x

def came(+c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, h: X.Came(False{}, c, n, hs, z, xs, qs, m)) -> X.Came(False{}, Next(c), n, hs, z, xs, qs, m):
  (e, w) = h
  (enough.of(X.Run.free(X.Fixed.run(z)), c, X.Run.q(X.Fixed.run(z)), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), X.Fixed.pages(z), n, e), w)

def same(+a: Nat, +c: Maybe<&2, Nat>, +e: {c == Some{a} : Maybe<&2, Nat>}, l: Live(c)) -> Gc.Le(1n, a):
  %e : Live(_)
  l

def cut(a: Nat, n: Nat, +r: Nat, +c: Maybe<&2, Nat>, +o: B.Says, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), l: Gc.Le(1n, a), e: {c == Some{a} : Maybe<&2, Nat>}, le: Gc.Le(Nat.add(a, r), n), q: X.Rest.boots(o, xs, z, s, r)) ->
  Gc.And(X.Fewer(Some{n}, Some{X.Pred(n)}), X.Counts(Some{X.Pred(n)}, X.Place.first{o, Next(c)}, z, s, xs)):
  match a n l e le:
    case 0n +n0 no _ _:
      K.ff(Gc.And(X.Fewer(Some{n0}, Some{X.Pred(n0)}), X.Counts(Some{X.Pred(n0)}, X.Place.first{o, Next(c)}, z, s, xs)), no)
    case 1n++a0 0n _ _ no:
      K.ff(Gc.And(X.Fewer(Some{0n}, Some{0n}), X.Counts(Some{0n}, X.Place.first{o, Next(c)}, z, s, xs)), no)
    case 1n++a0 1n++n0 _ +e1 le0:
      (K.le.refl(1n+n0), (a0, (r, (Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, x => Next(x), c, Some{1n+a0}, e1), (le0, q)))))

def counts(left: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, +o: B.Says, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +l: Live(c), h: X.Counts(left, X.Place.first{o, c}, z, s, xs)) -> Gc.And(X.Fewer(left, Next(left)), X.Counts(Next(left), X.Place.first{o, Next(c)}, z, s, xs)):
  match left h:
    case None{} _:
      (Unit{}, Unit{})
    case Some{+n} Tuple{+a, Tuple{+r, Tuple{+e, Tuple{+le, q}}}}:
      +l1 = {same(a, c, e, l) : Gc.Le(1n, a)}
      cut(a, n, r, c, o, z, s, xs, l1, e, le, q)

# The program in the dispatch
# ---------------------------

def Ran(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers) -> Type:
  Sigma<Nat, k => X.Under(c, p, k) & Tw.Out(z, b, k, o, s, xs, m, cs)>

def ran(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+i: Nat -> Ca.Uses(i, X.Fixed.g(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +le: Gc.Le(1n+U32.to_nat(n), m), r2: S.Control.is(cs, 2, n),
  r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()}, h: X.Middle(True{}, b, c, p, z, o, s, xs, cs)) -> Ran(z, b, c, p, o, s, xs, m, cs):
  match uses h:
    case fu Inl{Tuple{+k, Tuple{u, Inl{Tuple{+wd, x}}}}}:
      (k, (u, Tw.way(z, b, k, o, s, xs, m, cs, n, fu, co, fw, le, r2, r4, wd, x)))
    case fu Inl{Tuple{+k, Tuple{u, Inr{x}}}}:
      (k, (u, Ey.early(z, b, k, o, s, xs, m, cs, n, fu, co, fw, le, r2, r4, x)))
    case fu Inr{Tuple{Tuple{u, +has}, x}}:
      (0n, (u, Tw.behind(z, b, 0n, o, s, xs, m, cs, n, fu(m), fw, le, r2, r4, has, x)))

def after.way(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +j: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers, h: Gc.And(Live(c), X.Under(Next(c), p, j)), x: X.Ahead(False{}, b, j, z, o, s, xs, u)) -> Live(c) & X.Middle(False{}, b, Next(c), p, z, o, s, xs, u):
  (v, y) = h
  (v, Inl{(j, (y, x))})

def after.behind(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers, +has: {o == B.Says.has{} : B.Says}, h: Gc.And(Live(c), X.Under(Next(c), p, 0n)), x: X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, u)) ->
  Live(c) & X.Middle(False{}, b, Next(c), p, z, o, s, xs, u):
  (v, y) = h
  (v, Inr{((y, has), x)})

# where the program is after it
def after(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +f: Nat, +l: Nat, +n: Nat, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers, g: O.Gone(c, f, l, n), q: X.Under(c, X.Less(f, n), k),
  h: Either<(Sigma<Nat, j => Gc.Le(1n+j, k) & X.Ahead(False{}, b, j, z, o, s, xs, u)>), ({o == B.Says.has{} : B.Says} & X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, u))>) -> Live(c) & X.Middle(False{}, b, Next(c), X.Less(Nat.add(f, l), n), z, o, s, xs, u):
  match h:
    case Inl{Tuple{+j, Tuple{+le, x}}}:
      after.way(z, b, c, X.Less(Nat.add(f, l), n), j, o, s, xs, u, under.way(c, f, l, n, k, j, le, g, q), x)
    case Inr{Tuple{+has, x}}:
      after.behind(z, b, c, X.Less(Nat.add(f, l), n), o, s, xs, u, has, under.behind(c, f, l, n, k, g, q), x)

# The law
# -------

def counted(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +code: Ln.Code,
  sv: On.Served(X.Fixed.b(z), X.Fixed.host(z), code, w2, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), lk: X.One.like(False{}, b, Mm.Buffers.settle(w2), u), cd: X.Coded(z, u),
  cm: X.Came(False{}, c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u), q: Gc.And(X.Fewer(left, Next(left)), X.Counts(Next(left), X.Place.first{o, Next(c)}, z, s, xs)), x: X.Middle(False{}, b, Next(c), X.Less(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts))), n1), z, o, s, xs, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (fe, ct) = q
  (code, (w2, (X.Pos{X.Place.first{o, Next(c)}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, Next(left)}, (sv, (((u, (b, (lk, (cd, (n1, (Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, (came(c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u, cm), +i => x))))))), (wh, (fi, ((few, Unit{}), ct)))), (fe, ({==}, {==})))))))

def ends(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs),
  sv: Xw.Served(z, order, ts, gs, xs, qs, bs, w2), lk: X.One.like(False{}, b, Mm.Buffers.settle(w2), u), cd: X.Coded(z, u), cm: X.Came(False{}, c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u),
  h: Live(c) & X.Middle(False{}, b, Next(c), X.Less(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts))), n1), z, o, s, xs, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (+code, sv1) = sv
  (+lv, x) = h
  counted(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, w2, wh, fi, few, code, sv1, lk, cd, cm, counts(left, c, o, z, s, xs, lv, ct), x)

def goes(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +r: Nat, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs), un: X.Under(c, X.Less(X.Way.steps(hs), n1), r),
  x: Either<(Sigma<Nat, j => Gc.Le(1n+j, r) & X.Ahead(False{}, b, j, z, o, s, xs, u)>), ({o == B.Says.has{} : B.Says} & X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, u))>, h: O.Left(z, order, ts, gs, xs, qs, bs, b, c, n1, hs, m, ws, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (+w2, (sv, (lk, (cd, (cm, go))))) = h
  ends(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, w2, wh, fi, few, ct, sv, lk, cd, cm, after(z, b, c, X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts)), n1, r, o, s, xs, u, go, un, x))

def runs(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs), +zero: S.Control.is(O.Buf(bs, ts), 1, 0), +cd: X.Coded(z, m), +cm: X.Came(True{}, c, n1, hs, z, xs, qs, m), +lk: X.One.like(True{}, b, O.Buf(bs, ts), m),
  h: Ran(z, b, c, X.Less(X.Way.steps(hs), n1), o, s, xs, 1n+O.Turns(ts), Md.Ready(m, O.Turns(ts)))) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (+r, (un, (+ws, (+u, (+run, x))))) = h
  goes(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, r, wh, fi, few, ct, un, x, O.goes(z, fi, order, ts, gs, xs, qs, bs, b, c, n1, hs, m, ws, u, zero, cd, cm, run, lk, Rs.rest(True{}, c, n1, hs, z, xs, qs, m, fi, cm)))

def law.of(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, uses: Uses.law(), h: X.Held(True{}, z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, On.Fresh(bs, Sv.Spirv.turn(ts)))) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  ((+m, (+b, (+lk, (+cd, (+n1, (+hs, (+cm, f))))))), (+wh, (+fi, ((+few, +zero), +ct)))) = h
  +t1 = O.Turns(ts)
  runs(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, wh, fi, few, ct, zero, cd, cm, lk, ran(z, b, c, X.Less(X.Way.steps(hs), n1), o, s, xs, 1n+t1, Md.Ready(m, t1), U32.from_nat(t1), uses(z)(s)(Sn.legal(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, fi, wh)), Xc.there(z, Md.Ready(m, t1), fi, Wo.coded(z, m, t1, cd)), Wo.fits(z, fi), Na.bits.le(t1), Wo.turns(bs, ts, b, m, lk), Wo.two(z, m, t1, fi, cd), f(t1)))

# LAW
def first(uses: Uses.law()) -> Jo.First.law():
  +z => +o => +c => +t => +n => +us => +asked => +k => +j => +s => +xs => +qs => +odd => +e => +w0 => +left => +order => +ts => +gs => +bs => h => law.of(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, uses, h)
