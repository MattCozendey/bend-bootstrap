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
import ./lanes_x2_two.bend as Tw
import ./lanes_x2_early.bend as Ey
import ./lanes_x2_word.bend as Wo
import ./lanes_x2_firsts.bend as Jo
import ./lanes_x2_code.bend as Xc
import ./lanes_x2_over.bend as Ov
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_works.bend as Wk
import ./lanes_x2_boots.bend as Bo

def MU() -> Data:
  Maybe<&2, U32>

# what the state of the first module says of the machine alone: LEMMA rest of ./lanes_x2_rest.bend, which needs the whole linked program
def Rests.law() -> Type:
  @+said: Bool -> @+c: Maybe<&2, Nat> -> @+n: Nat -> @+hs: X.Hops() -> @+z: X.Fixed -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+m: Mm.Buffers -> X.Fixed.fine(z) -> X.Came(said, c, n, hs, z, xs, qs, m) -> X.Rest.one(said, c, X.Less(X.Way.steps(hs), n), z, xs, qs, m)

# the law of one turn behind a call, for any number of turns
def Uses.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> L.Legal(z, s) -> @+n: Nat -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s)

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

# a turn ended in the dispatch: k dispatches are enough for what comes until the host has all of it
def Then(c: Maybe<&2, Nat>, +k: Nat) -> Maybe<&2, Nat>:
  match c:
    case Some{+a}:
      Some{Nat.add(X.Pred(a), k)}
    case None{}:
      None{}

def under.then(c: Maybe<&2, Nat>, +q: Nat, +k: Nat, +j: Nat, +le: Gc.Le(1n+j, 1n+k), u: Gc.And(Live(c), X.Under(Next(c), q, 0n))) -> Gc.And(Live(c), X.Under(Then(c, k), q, j)):
  match c u:
    case None{} _:
      (Unit{}, Unit{})
    case Some{+a} Tuple{l, +h}:
      +p = X.Pred(a)
      (l, {Li.lin([q, k, j, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, {==}, (h, (le, {==}))) : Gc.Le(Nat.add(q, j), Nat.add(p, k))})

def enough.then(free: Bool, c: Maybe<&2, Nat>, +d: Nat, +q: Fp.Prog, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +n: Nat, h: En.Enough(free, c, q, i, rs, pages, n)) -> En.Enough(free, Then(c, d), q, i, rs, pages, n):
  match free c h:
    case True{} Some{+a} x:
      x
    case True{} None{} x:
      x
    case False{} Some{+a} x:
      x
    case False{} None{} x:
      x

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

def came.then(+c: Maybe<&2, Nat>, +d: Nat, +n: Nat, +hs: X.Hops(), +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, h: X.Came(False{}, c, n, hs, z, xs, qs, m)) -> X.Came(False{}, Then(c, d), n, hs, z, xs, qs, m):
  (e, w) = h
  (enough.then(X.Run.free(X.Fixed.run(z)), c, d, X.Run.q(X.Fixed.run(z)), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), X.Fixed.pages(z), n, e), w)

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

# The counts behind a turn that ended
# -----------------------------------

# what r0 has room for: the time after the last call, and m more
def Costs(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +r0: Nat) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(Fl.Val, v => Hp.Ex(Nat, m => Gc.And({Fl.State.run(b, X.Fixed.blocks(z), s) == Fl.Step.done{v} : Fl.Step}, Gc.And(Gc.Le(Nat.add(Ov.Steps(z, s, xs, v), m), r0), X.Rest.after(xs, z, Fp.Val.turn(v), m))))))

def less(+c: Nat, +d: Nat, +r0: Nat, le: Gc.Le(Nat.add(c, d), r0)) -> Gc.Le(d, r0):
  K.le.trans(d, Nat.add(c, d), r0, (%K.add.comm(d, c) : Gc.Le(d, _); K.le.add(d, c)), le)

def costs(xs: X.Bs(), +z: X.Fixed, +s: Fl.Step, +r0: Nat, h: X.Rest(xs, z, s, r0)) -> Costs(z, s, xs, r0):
  match xs h:
    case Nil{} Tuple{+b, Tuple{+v, Tuple{+c, Tuple{+m, Tuple{+e, Tuple{_, Tuple{+le, _}}}}}}}:
      (b, (v, (m, (e, (less(c, Nat.add(Ov.Steps(z, s, Nil{}, v), m), r0, le), Bo.rest.nil(Fp.Val.turn(v), z, m))))))
    case Con{+i, +us} Tuple{+b, Tuple{+v, Tuple{+c, Tuple{+m, Tuple{+e, Tuple{_, Tuple{+le, +g}}}}}}}:
      (b, (v, (m, (e, (less(c, Nat.add(Ov.Steps(z, s, Con{i, us}, v), m), r0, le), Bo.rest.con(Fp.Val.turn(v), i, us, z, m, g))))))

# the value is that of the run
def costs.at(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +r0: Nat, +r: Fl.Val, g: Ov.Gives(z, s, r), h: Costs(z, s, xs, r0)) -> Hp.Ex(Nat, m => Gc.And(Gc.Le(Nat.add(Ov.Steps(z, s, xs, r), m), r0), X.Rest.after(xs, z, Fp.Val.turn(r), m))):
  (+a, +ea) = g
  (+b, (+v, (+m, (+e, q)))) = h
  (m, (%Wk.done.one(b, a, X.Fixed.blocks(z), s, v, r, e, ea) : Gc.And(Gc.Le(Nat.add(Ov.Steps(z, s, xs, _), m), r0), X.Rest.after(xs, z, Fp.Val.turn(_), m)); q))

def cut.then(a: Nat, n: Nat, +r0: Nat, +c: Maybe<&2, Nat>, +z: X.Fixed, +xs: X.Bs(), +s2: Fl.Step, +r: Fl.Val, +d: Nat, +m: Nat, l: Gc.Le(1n, a), e: {c == Some{a} : Maybe<&2, Nat>}, le: Gc.Le(Nat.add(a, r0), n), +lm: Gc.Le(Nat.add(d, m), r0), q: X.Rest.after(xs, z, Fp.Val.turn(r), m)) ->
  Gc.And(X.Fewer(Some{n}, Some{X.Pred(n)}), X.Counts(Some{X.Pred(n)}, X.Place.first{Ov.Said(r), Then(c, d)}, z, s2, xs)):
  match a n l e le:
    case 0n +n0 no _ _:
      K.ff(Gc.And(X.Fewer(Some{n0}, Some{X.Pred(n0)}), X.Counts(Some{X.Pred(n0)}, X.Place.first{Ov.Said(r), Then(c, d)}, z, s2, xs)), no)
    case 1n++a0 0n _ _ no:
      K.ff(Gc.And(X.Fewer(Some{0n}, Some{0n}), X.Counts(Some{0n}, X.Place.first{Ov.Said(r), Then(c, d)}, z, s2, xs)), no)
    case 1n++a0 1n++n0 _ +e1 +le0:
      (K.le.refl(1n+n0), (Nat.add(a0, d), (m, (Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, x => Then(x, d), c, Some{1n+a0}, e1), ({Li.lin([a0, d, m, r0, n0], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{4n}, {==}, (le0, (lm, {==}))) : Gc.Le(Nat.add(Nat.add(a0, d), m), n0)}, q)))))

def counts.at(+a: Nat, +n: Nat, +r0: Nat, +c: Maybe<&2, Nat>, +z: X.Fixed, +xs: X.Bs(), +s2: Fl.Step, +r: Fl.Val, +d: Nat, l: Gc.Le(1n, a), e: {c == Some{a} : Maybe<&2, Nat>}, le: Gc.Le(Nat.add(a, r0), n), h: Hp.Ex(Nat, m => Gc.And(Gc.Le(Nat.add(d, m), r0), X.Rest.after(xs, z, Fp.Val.turn(r), m)))) ->
  Gc.And(X.Fewer(Some{n}, Some{X.Pred(n)}), X.Counts(Some{X.Pred(n)}, X.Place.first{Ov.Said(r), Then(c, d)}, z, s2, xs)):
  (+m, (+lm, q)) = h
  cut.then(a, n, r0, c, z, xs, s2, r, d, m, l, e, le, lm, q)

def counts.then(left: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +r: Fl.Val, +l: Live(c), +g: Ov.Gives(z, s, r), h: X.Counts(left, X.Place.first{B.Says.has{}, c}, z, s, xs)) ->
  Gc.And(X.Fewer(left, Next(left)), X.Counts(Next(left), X.Place.first{Ov.Said(r), Then(c, Ov.Steps(z, s, xs, r))}, z, Ov.Then(s, xs, r), xs)):
  match left h:
    case None{} _:
      (Unit{}, Unit{})
    case Some{+n} Tuple{+a, Tuple{+r0, Tuple{+e, Tuple{+le, q}}}}:
      +l1 = {same(a, c, e, l) : Gc.Le(1n, a)}
      counts.at(a, n, r0, c, z, xs, Ov.Then(s, xs, r), r, Ov.Steps(z, s, xs, r), l1, e, le, costs.at(z, s, xs, r0, r, g, costs(xs, z, s, r0, q)))

# The program in the dispatch
# ---------------------------

def Ran(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers) -> Type:
  Sigma<Nat, k => X.Under(c, p, k) & Ov.Out(z, b, k, o, s, xs, m, cs)>

def ran(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+i: Nat -> Ca.Uses(i, X.Fixed.g(z), X.Fixed.x(z), s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), cs), +sz: Ov.Sized(z, cs), lw: Ov.Once(o, z, s, xs), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +le: Gc.Le(1n+U32.to_nat(n), m), r2: S.Control.is(cs, 2, n),
  r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()}, h: X.Middle(True{}, b, c, p, z, o, s, xs, cs)) -> Ran(z, b, c, p, o, s, xs, m, cs):
  match uses lw h:
    case fu w Inl{Tuple{+k, Tuple{u, Inl{Tuple{+wd, x}}}}}:
      (k, (u, Tw.way(z, b, k, o, s, xs, m, cs, n, fu, co, sz, w, fw, le, r2, r4, wd, x)))
    case fu w Inl{Tuple{+k, Tuple{u, Inr{x}}}}:
      (k, (u, Ey.early(z, b, k, o, s, xs, m, cs, n, fu, co, sz, w, fw, le, r2, r4, x)))
    case fu w Inr{Tuple{Tuple{u, +has}, x}}:
      (0n, (u, Tw.behind(z, b, 0n, o, s, xs, m, cs, n, fu, sz, w, fw, le, r2, r4, has, x)))

def after.way(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +j: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers, h: Gc.And(Live(c), X.Under(Next(c), p, j)), x: X.Ahead(False{}, b, j, z, o, s, xs, u)) -> Live(c) & X.Middle(False{}, b, Next(c), p, z, o, s, xs, u):
  (v, y) = h
  (v, Inl{(j, (y, x))})

def after.behind(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers, +has: {o == B.Says.has{} : B.Says}, h: Gc.And(Live(c), X.Under(Next(c), p, 0n)), x: X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, u)) ->
  Live(c) & X.Middle(False{}, b, Next(c), p, z, o, s, xs, u):
  (v, y) = h
  (v, Inr{((y, has), x)})

# the turn ended with r
def Overs(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers) -> Type:
  Sigma<Fl.Val, r => Gc.And({o == B.Says.has{} : B.Says}, Ov.Gives(z, s, r)) & (Live(c) & X.Middle(False{}, b, Then(c, Ov.Steps(z, s, xs, r)), p, z, Ov.Said(r), Ov.Then(s, xs, r), xs, u))>

def After(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers) -> Type:
  Either<(Live(c) & X.Middle(False{}, b, Next(c), p, z, o, s, xs, u)), Overs(z, b, c, p, o, s, xs, u)>

def after.then(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +d: Nat, +j: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers, h: Gc.And(Live(c), X.Under(Then(c, d), p, j)), x: X.Ahead(False{}, b, j, z, o, s, xs, u)) -> Live(c) & X.Middle(False{}, b, Then(c, d), p, z, o, s, xs, u):
  (v, y) = h
  (v, Inl{(j, (y, x))})

# where the program is after it
def after(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +f: Nat, +l: Nat, +n: Nat, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers, g: O.Gone(c, f, l, n), q: X.Under(c, X.Less(f, n), k),
  h: Either<(Sigma<Nat, j => Gc.Le(1n+j, k) & X.Ahead(False{}, b, j, z, o, s, xs, u)>), Either<({o == B.Says.has{} : B.Says} & X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, u)), Ov.Ended(z, b, o, s, xs, u)>>) -> After(z, b, c, X.Less(Nat.add(f, l), n), o, s, xs, u):
  match h:
    case Inl{Tuple{+j, Tuple{+le, x}}}:
      Inl{after.way(z, b, c, X.Less(Nat.add(f, l), n), j, o, s, xs, u, under.way(c, f, l, n, k, j, le, g, q), x)}
    case Inr{Inl{Tuple{+has, x}}}:
      Inl{after.behind(z, b, c, X.Less(Nat.add(f, l), n), o, s, xs, u, has, under.behind(c, f, l, n, k, g, q), x)}
    case Inr{Inr{Tuple{+r, Tuple{w, Tuple{+j, Tuple{+le, x}}}}}}:
      +d = Ov.Steps(z, s, xs, r)
      Inr{(r, (w, after.then(z, b, c, X.Less(Nat.add(f, l), n), d, j, Ov.Said(r), Ov.Then(s, xs, r), xs, u, under.then(c, X.Less(Nat.add(f, l), n), d, j, le, under.behind(c, f, l, n, k, g, q)), x)))}

# The law
# -------

def counted(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +code: Ln.Code,
  sv: On.Served(X.Fixed.b(z), X.Fixed.host(z), code, w2, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), lk: X.One.like(False{}, b, Mm.Buffers.settle(w2), u), cd: X.Coded(z, u),
  cm: X.Came(False{}, c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u), q: Gc.And(X.Fewer(left, Next(left)), X.Counts(Next(left), X.Place.first{o, Next(c)}, z, s, xs)), x: X.Middle(False{}, b, Next(c), X.Less(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts))), n1), z, o, s, xs, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (fe, ct) = q
  (code, (w2, (X.Pos{X.Place.first{o, Next(c)}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, Next(left)}, (sv, (((u, (b, (lk, (cd, (n1, (Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, (came(c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u, cm), +i => x))))))), (wh, (fi, ((few, Unit{}), ct)))), (fe, ({==}, {==})))))))

def stays(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs),
  sv: Xw.Served(z, order, ts, gs, xs, qs, bs, w2), lk: X.One.like(False{}, b, Mm.Buffers.settle(w2), u), cd: X.Coded(z, u), cm: X.Came(False{}, c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u),
  h: Live(c) & X.Middle(False{}, b, Next(c), X.Less(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts))), n1), z, o, s, xs, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (+code, sv1) = sv
  (+lv, x) = h
  counted(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, w2, wh, fi, few, code, sv1, lk, cd, cm, counts(left, c, o, z, s, xs, lv, ct), x)

def not.gives(-C: Type, +y: Fp.Turn, e: {B.Says.gives{y} == B.Says.has{} : B.Says}) -> C:
  K.ft(C, Equal.sym(Bool, False{}, True{}, Equal.cong(B.Says, Bool, x => Ov.Says.has(x), B.Says.gives{y}, B.Says.has{}, e)))

def not.wants(-C: Type, e: {B.Says.wants{} == B.Says.has{} : B.Says}) -> C:
  K.ft(C, Equal.sym(Bool, False{}, True{}, Equal.cong(B.Says, Bool, x => Ov.Says.has(x), B.Says.wants{}, B.Says.has{}, e)))

# the session behind a turn that ended
def where.then(+z: X.Fixed, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +r: Fl.Val, +c2: Maybe<&2, Nat>, +left2: Maybe<&2, Nat>, g: Ov.Gives(z, s, r), h: X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs)) -> X.Where(z, X.Pos{X.Place.first{Ov.Said(r), c2}, t, n, us, asked, k, j, Ov.Then(s, xs, r), xs, qs, odd, e, w0, left2}):
  (+a, +ea) = g
  (+at, (+es, (+ex, +eq))) = h
  +y = {Fp.Val.turn(r) : Fp.Turn}
  +s2 = {Ov.Then(s, xs, r) : Fl.Step}
  +en = {(a, (%es : {Fp.Step.turn(Fl.State.run(a, X.Fixed.blocks(z), _)) == y : Fp.Turn}; Equal.cong(Fl.Step, Fp.Turn, x => Fp.Step.turn(x), Fl.State.run(a, X.Fixed.blocks(z), s), Fl.Step.done{r}, ea))) : Hp.Ex(Nat, m => {F.Turn(m, X.Fixed.blocks(z), k, j) == y : Fp.Turn})}
  +e2 = {(%ex : {s2 == B.Start.next(y, _, X.Start(k, j)) : Fl.Step}; %es : {s2 == B.Start.next(y, xs, _) : Fl.Step}; {==}) : {s2 == B.Start.next(y, us, X.Start(k, j)) : Fl.Step}}
  ((at, en), (e2, (ex, eq)))

def over.at(+z: X.Fixed, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +r: Fl.Val, +gv: Ov.Gives(z, s, r), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{B.Says.has{}, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{B.Says.has{}, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), q: Gc.And(X.Fewer(left, Next(left)), X.Counts(Next(left), X.Place.first{Ov.Said(r), Then(c, Ov.Steps(z, s, xs, r))}, z, Ov.Then(s, xs, r), xs)),
  +code: Ln.Code, sv: On.Served(X.Fixed.b(z), X.Fixed.host(z), code, w2, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), lk: X.One.like(False{}, b, Mm.Buffers.settle(w2), u), cd: X.Coded(z, u), cm: X.Came(False{}, c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u),
  x: X.Middle(False{}, b, Then(c, Ov.Steps(z, s, xs, r)), X.Less(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts))), n1), z, Ov.Said(r), Ov.Then(s, xs, r), xs, u)) -> X.Dispatched(z, X.Pos{X.Place.first{B.Says.has{}, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{B.Says.has{}, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (fe, ct) = q
  +d = Ov.Steps(z, s, xs, r)
  (code, (w2, (X.Pos{X.Place.first{Ov.Said(r), Then(c, d)}, t, n, us, asked, k, j, Ov.Then(s, xs, r), xs, qs, odd, e, w0, Next(left)}, (sv, (((u, (b, (lk, (cd, (n1, (Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, (came.then(c, d, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u, cm), +i => x))))))), (where.then(z, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, r, Then(c, d), Next(left), gv, wh), (fi, ((few, Unit{}), ct)))), (fe, ({==}, {==})))))))

def over.has(o: B.Says, +z: X.Fixed, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +r: Fl.Val, has: {o == B.Says.has{} : B.Says}, +gv: Ov.Gives(z, s, r), +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs),
  +code: Ln.Code, sv: On.Served(X.Fixed.b(z), X.Fixed.host(z), code, w2, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), lk: X.One.like(False{}, b, Mm.Buffers.settle(w2), u), cd: X.Coded(z, u), cm: X.Came(False{}, c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u),
  +lv: Live(c), x: X.Middle(False{}, b, Then(c, Ov.Steps(z, s, xs, r)), X.Less(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts))), n1), z, Ov.Said(r), Ov.Then(s, xs, r), xs, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  match o has wh few ct:
    case B.Says.has{} _ +w +f +cn:
      over.at(z, c, t, n, us, asked, k, j, s, xs, r, gv, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, w2, w, fi, f, counts.then(left, c, z, s, xs, r, lv, gv, cn), code, sv, lk, cd, cm, x)
    case B.Says.gives{+y} no _ _ _:
      not.gives(X.Dispatched(z, X.Pos{X.Place.first{B.Says.gives{y}, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{B.Says.gives{y}, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)), y, no)
    case B.Says.wants{} no _ _ _:
      not.wants(X.Dispatched(z, X.Pos{X.Place.first{B.Says.wants{}, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{B.Says.wants{}, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)), no)

def over(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs),
  sv: Xw.Served(z, order, ts, gs, xs, qs, bs, w2), lk: X.One.like(False{}, b, Mm.Buffers.settle(w2), u), cd: X.Coded(z, u), cm: X.Came(False{}, c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u),
  +r: Fl.Val, +has: {o == B.Says.has{} : B.Says}, +gv: Ov.Gives(z, s, r), h: Live(c) & X.Middle(False{}, b, Then(c, Ov.Steps(z, s, xs, r)), X.Less(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts))), n1), z, Ov.Said(r), Ov.Then(s, xs, r), xs, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (+code, sv1) = sv
  (+lv, x) = h
  over.has(o, z, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, w2, r, has, gv, wh, fi, few, ct, code, sv1, lk, cd, cm, lv, x)

def ends(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs),
  sv: Xw.Served(z, order, ts, gs, xs, qs, bs, w2), lk: X.One.like(False{}, b, Mm.Buffers.settle(w2), u), cd: X.Coded(z, u), cm: X.Came(False{}, c, n1, Con{X.Hop.ran{O.Turns(ts), m, ws}, hs}, z, xs, qs, u),
  h: After(z, b, c, X.Less(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts))), n1), o, s, xs, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  match h:
    case Inl{x}:
      stays(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, w2, wh, fi, few, ct, sv, lk, cd, cm, x)
    case Inr{Tuple{+r, Tuple{Tuple{has, gv}, x}}}:
      over(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, w2, wh, fi, few, ct, sv, lk, cd, cm, r, has, gv, x)

def goes(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +r: Nat, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs), un: X.Under(c, X.Less(X.Way.steps(hs), n1), r),
  x: Either<(Sigma<Nat, j => Gc.Le(1n+j, r) & X.Ahead(False{}, b, j, z, o, s, xs, u)>), Either<({o == B.Says.has{} : B.Says} & X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, u)), Ov.Ended(z, b, o, s, xs, u)>>, h: O.Left(z, order, ts, gs, xs, qs, bs, b, c, n1, hs, m, ws, u)) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (+w2, (sv, (lk, (cd, (cm, go))))) = h
  ends(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, w2, wh, fi, few, ct, sv, lk, cd, cm, after(z, b, c, X.Way.steps(hs), 1n+Oe.Long(m, O.Turns(ts)), n1, r, o, s, xs, u, go, un, x))

def runs(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +b: Bool, +n1: Nat, +hs: X.Hops(), +m: Mm.Buffers, +wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +fi: X.Fixed.fine(z), +few: X.Pos.few(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}), +ct: X.Counts(left, X.Place.first{o, c}, z, s, xs), +zero: S.Control.is(O.Buf(bs, ts), 1, 0), +cd: X.Coded(z, m), +cm: X.Came(True{}, c, n1, hs, z, xs, qs, m), +lk: X.One.like(True{}, b, O.Buf(bs, ts), m),
  re: X.Rest.one(True{}, c, X.Less(X.Way.steps(hs), n1), z, xs, qs, m), h: Ran(z, b, c, X.Less(X.Way.steps(hs), n1), o, s, xs, 1n+O.Turns(ts), Md.Ready(m, O.Turns(ts)))) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  (+r, (un, (+ws, (+u, (+run, x))))) = h
  goes(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, ws, u, r, wh, fi, few, ct, un, x, O.goes(z, fi, order, ts, gs, xs, qs, bs, b, c, n1, hs, m, ws, u, zero, cd, cm, run, lk, re))

def sized(+z: X.Fixed, +m: Mm.Buffers, h: Pg.Fine(m, X.Fixed.most(z))) -> Ov.Sized(z, m):
  (_, ((+a, (+ea, (+pa, +la))), (+b, (+eb, (+pb, +lb))))) = h
  (((a, (ea, pa)), (b, (eb, pb))), (a, (b, ((ea, eb), (la, lb)))))

def sized.came(+z: X.Fixed, +c: Maybe<&2, Nat>, +n1: Nat, +hs: X.Hops(), +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +t: Nat, fi: X.Fixed.fine(z), cm: X.Came(True{}, c, n1, hs, z, xs, qs, m)) -> Ov.Sized(z, Md.Ready(m, t)):
  (_, (+hm, _)) = fi
  (_, w) = cm
  sized(z, Md.Ready(m, t), Pg.ready(m, t, X.Fixed.most(z), Pg.way(hs, True{}, z, m, xs, qs, hm, w)))

def once(o: B.Says, ends: Ov.Ends.law(), +z: X.Fixed, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +fi: X.Fixed.fine(z), wh: X.Where(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left})) -> Ov.Once(o, z, s, xs):
  match o wh:
    case B.Says.has{} w:
      _ => ends(z)(s)(xs)(Wk.turn.at(z, t, n, us, asked, k, j, s, xs, qs, (w, fi)))
    case B.Says.gives{+y} _:
      no => not.gives(Ov.Ends(z, s, xs), y, no)
    case B.Says.wants{} _:
      no => not.wants(Ov.Ends(z, s, xs), no)

def law.of(+z: X.Fixed, +o: B.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, uses: Uses.law(), ends: Ov.Ends.law(), rests: Rests.law(), h: X.Held(True{}, z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, On.Fresh(bs, Sv.Spirv.turn(ts)))) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  ((+m, (+b, (+lk, (+cd, (+n1, (+hs, (+cm, f))))))), (+wh, (+fi, ((+few, +zero), +ct)))) = h
  +t1 = O.Turns(ts)
  runs(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, b, n1, hs, m, wh, fi, few, ct, zero, cd, cm, lk, rests(True{})(c)(n1)(hs)(z)(xs)(qs)(m)(fi)(cm), ran(z, b, c, X.Less(X.Way.steps(hs), n1), o, s, xs, 1n+t1, Md.Ready(m, t1), U32.from_nat(t1), uses(z)(s)(Sn.legal(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, fi, wh)), Xc.there(z, Md.Ready(m, t1), fi, Wo.coded(z, m, t1, cd)), sized.came(z, c, n1, hs, xs, qs, m, t1, fi, cm), once(o, ends, z, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, fi, wh), Wo.fits(z, fi), Na.bits.le(t1), Wo.turns(bs, ts, b, m, lk), Wo.two(z, m, t1, fi, cd), f(t1)))

# LAW
def first(uses: Uses.law(), ends: Ov.Ends.law(), rests: Rests.law()) -> Jo.First.law():
  +z => +o => +c => +t => +n => +us => +asked => +k => +j => +s => +xs => +qs => +odd => +e => +w0 => +left => +order => +ts => +gs => +bs => h => law.of(z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, bs, uses, ends, rests, h)
