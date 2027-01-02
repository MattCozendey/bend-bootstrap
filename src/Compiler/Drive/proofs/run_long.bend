# Drive: from one right step to the end of a turn
# ===============================================
#
# Each block comes to the next one (block.next). Here is the whole run of a turn. What the
# program ends with, K ends with, and on the way it holds at most 8 words more; and when K
# ends, so does the program. That p is the program of a book and E has its templates
# (Whole) is data, so a proof can use it at every step.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./act_spec.bend as A
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_steps.bend as M
import ./run_pos.bend as Ps
import ./run_sane.bend as Sn
import ./prog_within.bend as W
import ./step_end.bend as Se
import ./step_next.bend as Sx
import ./run_prog_block.bend as Pb
import ./run_prog_has.bend as Ph
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/lin.bend as L
import ./prog_homes.bend as Pro

# The program of a book
# ---------------------

# p is the program of a book with some homes, and E has the templates of its blocks
def Whole(-p: Fs.Prog, -E: D.Env) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, Bk.Def>, ds => Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    K1.P3({p == Bp.Book.prog(n, ds, hs) : Fs.Prog}, {E == B.Book.env(n, ds, hs) : D.Env}, Bp.Homes.are_ok(n, ds, hs))>>>

def whole.closed(+p: Fs.Prog, +E: D.Env, w: Whole(p, E)) -> K1.Yes(Bp.Prog.is_closed(p, S.Env.names(E))):
  (+n, (+ds, (+hs, (ep, (ee, ok))))) = w
  -t1 = Bp.Book.prog(n, ds, hs)
  %Equal.sym(Fs.Prog, p, t1, ep) : K1.Yes(Bp.Prog.is_closed(_, S.Env.names(E)))
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : K1.Yes(Bp.Prog.is_closed(t1, S.Env.names(_)))
  K1.and.r(Bp.Homes.are_once(hs), Bp.Prog.is_closed(t1, Bd.Defs.of(ds)), ok)

def whole.has(+p: Fs.Prog, +E: D.Env, w: Whole(p, E)) -> S.Has(p, E):
  (+n, (+ds, (+hs, (ep, (ee, ok))))) = w
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(n, ds, hs), ep) : S.Has(_, E)
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : S.Has(Bp.Book.prog(n, ds, hs), _)
  B.book.has(n, ds, hs, ok)

def Blocky(-p: Fs.Prog, -E: D.Env) -> Type:
  @+f: Nt.Fn -> @+t: Dr.Tpl -> @+c: Fl.Code -> @h: {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>} -> @e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>} ->
    N.Block.right(p, E, f, t, c)

def whole.blocks(+p: Fs.Prog, +E: D.Env, w: Whole(p, E)) -> Blocky(p, E):
  (+n, (+ds, (+hs, (ep, (ee, ok0))))) = w
  +ok = {ok0 : Bp.Homes.are_ok(n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(n, ds, hs), ep) : Blocky(_, E)
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : Blocky(Bp.Book.prog(n, ds, hs), _)
  f => t => c => h => e => B.book.block(n, ds, hs, ok, f, t, c, h, e)

# Homes
# -----

# the step r names only what the program has
def In(r: Fl.Step, -E: D.Env, -p: Fs.Prog) -> Data:
  match r:
    case Fl.Step.next{t}:
      S.Within(t, S.Env.names(E), p)
    case Fl.Step.done{v}:
      K1.Yes(Bp.Homes.within(Bp.Val.homes(v, Nil{}), S.Env.names(E), S.Prog.parts(p)))
    case _:
      Unit

def in.step(+p: Fs.Prog, +E: D.Env, w: Whole(p, E), +s: Fl.State, h: S.Within(s, S.Env.names(E), p)) -> In(Fl.State.step(Fs.Prog.blocks(p), s), E, p):
  +t2 = S.Prog.parts(p)
  +t1 = S.Env.names(E)
  {\{Fl.Step.next: _ => e2 => (%e2 : S.Step.within(_, t1, p); S.step.within(p, t1, whole.closed(p, E, w), s, h)); \{Fl.Step.done: v => e2 => (%Equal.sym(Bool, Bp.Homes.within(Bp.Val.homes(v, Nil{}), t1, t2), Pro.Val.in(v, t1, t2) && True{}, Pro.val.in(v, Nil{}, t1, t2)) : K1.Yes(_); K1.and.i(Pro.Val.in(v, t1, t2), True{}, (%e2 : W.Step.in(_, t1, t2); W.step.in(Fs.Prog.blocks(p), s, t1, t2, W.blocks.in(p, t1, whole.closed(p, E, w)), (%Pro.state.in(s, t1, t2) : K1.Yes(_); h))), {==})); \{Fl.Step.stuck: e2 => Unit{}; \{Fl.Step.wrong: e2 => Unit{}; \{}}}}} : @r2: Fl.Step -> @e2: {Fl.State.step(Fs.Prog.blocks(p), s) == r2 : Fl.Step} -> In(r2, E, p)}(Fl.State.step(Fs.Prog.blocks(p), s), {==})

def in.run(j: Nat, r: Fl.Step, +p: Fs.Prog, +E: D.Env, +w: Whole(p, E), h: In(r, E, p)) -> In(Fl.State.run(j, Fs.Prog.blocks(p), r), E, p):
  match j r:
    case 0n _:
      h
    case 1n+i Fl.Step.next{+s}:
      in.run(i, Fl.State.step(Fs.Prog.blocks(p), s), p, E, w, in.step(p, E, w, s, h))
    case 1n+_ Fl.Step.done{_}:
      h
    case 1n+_ Fl.Step.stuck{}:
      h
    case 1n+_ Fl.Step.wrong{}:
      h

# Places
# ------

# the state s is the start of a block of the rank q, or a value that runs, and K is there
# after n steps
def Here(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat) -> Data:
  K1.Alt(S.Starts.at(s, p, x, n, q), S.Evals.at(s, x, n))

# the same after m steps, later than a block of the rank q that started after n steps
def Found(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Nat, r => K1.P3(M.On(n, m, q, r), T.Le(r, 8n), Here(s, p, x, m, r))>>

def starts.rank(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -m: Nat, +r: Nat, h: S.Starts.at(s, p, x, m, r)) -> T.Le(r, 8n):
  (+f, (+t, (c, (env, (fs, (kf, (_, (_, (e, _))))))))) = h
  %Equal.sym(Nat, r, N.Rank.of(f, t), e) : T.Le(_, 8n)
  M.rank.le(f, t)

def found.of(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, +n: Nat, +q: Nat, h: S.Step.right(Fl.Step.next{s}, p, x, n, q)) -> Found(s, p, x, n, q):
  (+m, (+r, (+l, (b, k)))) = h
  By.bool(b, b2 => @k2: K1.Data.if(b2, S.Starts.at(s, p, x, m, r), S.Evals.at(s, x, m)) -> Found(s, p, x, n, q), k2 => (+h2 = {k2 : S.Starts.at(s, p, x, m, r)}; (m, (r, (M.on.of(n, m, q, r, l), (starts.rank(s, p, x, m, r, h2), (True{}, h2)))))), k2 => (m, (0n, (M.on.zero(n, m, q, r, M.on.of(n, m, q, r, l)), (K1.le.of_zero(8n), (False{}, k2))))))(k)

# from each place the program goes on to the next one
def here.goes(+p: Fs.Prog, +x: R.Cx, +w: Whole(p, R.Cx.env(x)), +real: N.Real(x), +s: Fl.State, +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +n: Nat, +q: Nat, h: Here(s, p, x, n, q)) -> S.Reaches(p, x, n, q, s):
  (b, k) = h
  By.bool(b, b2 => @h2: K1.Data.if(b2, S.Starts.at(s, p, x, n, q), S.Evals.at(s, x, n)) -> S.Reaches(p, x, n, q, s), h2 => {\{Tuple: +f => \{Tuple: +t => \{Tuple: +c => \{Tuple: +env => \{Tuple: +fs => \{Tuple: +kf => \{Tuple: +es => \{Tuple: eb => \{Tuple: eq => beg0 => (+beg = {beg0 : N.Begins(f, t, x, n, env, fs, kf)}; %Equal.sym(Nat, q, N.Rank.of(f, t), eq) : S.Reaches(p, x, n, _, s); %Equal.sym(Fl.State, s, Fl.State{c, env, fs}, es) : S.Reaches(p, x, n, N.Rank.of(f, t), _); S.block.next(p, x, whole.closed(p, R.Cx.env(x), w), whole.has(p, R.Cx.env(x), w), real, f, t, c, whole.blocks(p, R.Cx.env(x), w, f, t, c, eb, {\{Tuple: e => _ => e; \{}} : @h22: N.Begins(f, t, x, n, env, fs, kf) -> {D.Spec.at(R.Cx.env(x), f) == Some{t} : Maybe<&2, Dr.Tpl>}}(beg)), n, env, fs, kf, beg, (%es : S.Within(_, S.Env.names(R.Cx.env(x)), p); i))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: S.Starts.at(s, p, x, n, q) -> S.Reaches(p, x, n, q, s)}(h2), +h2 => (0n, (Fl.State.step(Fs.Prog.blocks(p), s), ({==}, (Rk.ever.max(x, Fs.State.words(s), 0n, B.evals.words(x, s, n, h2), Rk.ever.zero(x)), {\{Fl.Step.next: _ => \{Tuple: +m => \{Tuple: +t2 => \{Tuple: l => k2 => (m, (t2, ({\{True: _ => h2 => {==}; \{False: \{True: h2 => K1.ff(K1.Yes(Nat.is_lt(t2, q)), h2); \{False: h2 => K1.ff(K1.Yes(False{}), h2); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @h2: K1.Yes(Bool.or(a2, Bool.and(b2, False{}))) -> K1.Yes(Bool.or(a2, Bool.and(b2, Nat.is_lt(t2, q))))}(Nat.is_lt(n, m), Nat.is_eq(n, m), (%By.nat(t2, r2 => K1.No(Nat.is_lt(r2, 0n)), {==}, _ => {==}) : K1.Yes(Bool.or(Nat.is_lt(n, m), Bool.and(Nat.is_eq(n, m), _))); l)), k2))); \{}}; \{}}; \{}}; \{Fl.Step.done: _ => h23 => h23; \{Fl.Step.stuck: h23 => h23; \{Fl.Step.wrong: h23 => h23; \{}}}}} : @r2: Fl.Step -> @h23: S.Step.right(r2, p, x, n, 0n) -> S.Step.right(r2, p, x, n, q)}(Fl.State.step(Fs.Prog.blocks(p), s), S.eval.step(p, x, whole.has(p, R.Cx.env(x), w), real, s, i, n, h2)))))))(k)

# Any number of steps
# -------------------

# j steps after the step r the program is at a step that is right. On the way it holds at
# most 8 words more than K did
def Soon(-j: Nat, -r: Fl.Step, -p: Fs.Prog, -x: R.Cx) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, Nat, q => K1.P2(R.Ever(x, Fs.Run.words(j, Fs.Prog.blocks(p), r)), S.Step.right(Fl.State.run(j, Fs.Prog.blocks(p), r), p, x, n, q))>>

# the step r is no end, or the one that K comes to
def Final(r: Fl.Step, -p: Fs.Prog, -x: R.Cx) -> Data:
  match r:
    case Fl.Step.next{_}:
      Unit
    case r0:
      K1.P2(S.Step.right(r0, p, x, 0n, 0n), In(r0, R.Cx.env(x), p))

def final.end(+r: Fl.Step, +j: Nat, +p: Fs.Prog, -x: R.Cx, e: K1.No(Rk.is_next(r)), i: In(r, R.Cx.env(x), p), h: Soon(j, r, p, x)) -> Final(r, p, x):
  (+n, (+q, (_, k))) = h
  {\{Fl.Step.next: _ => h2 => i2 => Unit{}; \{Fl.Step.done: _ => h2 => i2 => (h2, i2); \{Fl.Step.stuck: h2 => i2 => (h2, i2); \{Fl.Step.wrong: h2 => i2 => (h2, i2); \{}}}}} : @r2: Fl.Step -> @h2: S.Step.right(r2, p, x, n, q) -> @i2: In(r2, R.Cx.env(x), p) -> Final(r2, p, x)}(r, (%M.run.end(j, Fs.Prog.blocks(p), r, e) : S.Step.right(_, p, x, n, q); k), i)

def final.now(r: Fl.Step, +j: Nat, +p: Fs.Prog, -x: R.Cx, i: In(r, R.Cx.env(x), p), h: Soon(j, r, p, x)) -> Final(r, p, x):
  match r:
    case Fl.Step.next{_}:
      Unit{}
    case Fl.Step.done{+v}:
      final.end(r, j, p, x, {==}, i, h)
    case Fl.Step.stuck{}:
      final.end(r, j, p, x, {==}, i, h)
    case Fl.Step.wrong{}:
      final.end(r, j, p, x, {==}, i, h)

# the next step that is right comes after a step or more
def Ahead(-s: Fl.State, -p: Fs.Prog, -x: R.Cx) -> Data:
  Sigma<&2, &2, Nat, j => Soon(1n+j, Fl.Step.next{s}, p, x)>

def words.join(-A: Data, +x: R.Cx, +a: Nat, +b: Nat, w: R.Ever(x, a), h: K1.P2(A, R.Ever(x, b))) -> K1.P2(A, R.Ever(x, Nat.max(a, b))):
  (f, v) = h
  (f, Rk.ever.max(x, a, b, w, v))

# m steps after r: the program is still running, or it has come to the end of K; and it
# holds at most 8 words more than K did
def sound.go(m: Nat, r: Fl.Step, +j: Nat, +p: Fs.Prog, +x: R.Cx, +w: Whole(p, R.Cx.env(x)), +real: N.Real(x), +i: In(r, R.Cx.env(x), p), h: Soon(j, r, p, x)) ->
  K1.P2(Final(Fl.State.run(m, Fs.Prog.blocks(p), r), p, x), R.Ever(x, Fs.Run.words(m, Fs.Prog.blocks(p), r))):
  match m r:
    case 0n +r0:
      (final.now(r0, j, p, x, i, h), Rk.ever.zero(x))
    case 1n+(+m0) Fl.Step.next{+s}:
      -t2 = Ahead(s, p, x)
      +t1 = Fs.Prog.blocks(p)
      +bs = t1
      +s2 = Fl.State.step(bs, s)
      {\{Tuple: +j4 => +g2 => words.join(Final(Fl.State.run(m0, bs, s2), p, x), x, Fs.State.words(s), Fs.Run.words(m0, bs, s2), {\{Tuple: _ => \{Tuple: _ => \{Tuple: w4 => _ => (+b2 = Fs.Run.words(j4, t1, Fl.State.step(t1, s)); Rk.ever.le(x, Fs.State.words(s), Nat.max(Fs.State.words(s), b2), A1.max.l(Fs.State.words(s), b2), w4)); \{}}; \{}}; \{}} : @h6: Soon(1n+j4, Fl.Step.next{s}, p, x) -> R.Ever(x, Fs.State.words(s))}(g2), sound.go(m0, s2, j4, p, x, w, real, in.step(p, R.Cx.env(x), w, s, i), {\{Tuple: n2 => \{Tuple: q2 => \{Tuple: w3 => k3 => (+b = Fs.Run.words(j4, t1, Fl.State.step(t1, s)); (n2, (q2, (Rk.ever.le(x, b, Nat.max(Fs.State.words(s), b), A1.max.r(Fs.State.words(s), b), w3), k3)))); \{}}; \{}}; \{}} : @h5: Soon(1n+j4, Fl.Step.next{s}, p, x) -> Soon(j4, Fl.State.step(t1, s), p, x)}(g2))); \{}} : @h7: t2 -> K1.P2(Final(Fl.State.run(m0, bs, s2), p, x), R.Ever(x, Nat.max(Fs.State.words(s), Fs.Run.words(m0, bs, s2))))}(By.nat(j, j2 => @h2: Soon(j2, Fl.Step.next{s}, p, x) -> t2, h2 => {\{Tuple: +n => \{Tuple: +q => \{Tuple: _ => k => {\{Tuple: +m2 => \{Tuple: +r2 => \{Tuple: _ => \{Tuple: _ => h3 => {\{Tuple: +j3 => \{Tuple: r02 => \{Tuple: e => \{Tuple: w2 => k2 => (j3, (m2, (r2, (w2, (%Equal.sym(Fl.Step, Fl.State.run(1n+j3, t1, Fl.Step.next{s}), r02, e) : S.Step.right(_, p, x, m2, r2); k2))))); \{}}; \{}}; \{}}; \{}} : @h22: S.Reaches(p, x, m2, r2, s) -> t2}(here.goes(p, x, w, real, s, i, m2, r2, h3)); \{}}; \{}}; \{}}; \{}} : @f2: Found(s, p, x, n, q) -> t2}(found.of(s, p, x, n, q, k)); \{}}; \{}}; \{}} : @h4: Soon(0n, Fl.Step.next{s}, p, x) -> t2}(h2), j0 => h2 => (j0, h2))(h))
    case 1n+_ Fl.Step.done{+v}:
      (final.now(r, j, p, x, i, h), Rk.ever.zero(x))
    case 1n+_ Fl.Step.stuck{}:
      (final.now(r, j, p, x, i, h), Rk.ever.zero(x))
    case 1n+_ Fl.Step.wrong{}:
      (final.now(r, j, p, x, i, h), Rk.ever.zero(x))

def here.next(-s: Fl.State, -p: Fs.Prog, +x: R.Cx, +n: Nat, -q: Nat, real: N.Real(x), h: Here(s, p, x, n, q)) -> K1.Yes(M.k.is_next(R.Cx.at(x, n))):
  (b, k) = h
  match b:
    case True{}:
      (+f, (+t, (c, (+env, (fs, (+kf, (_, (_, (_, a))))))))) = k
      (_, (_, (a3, _))) = a
      (a2, _) = a3
      +t4 = D.Fn.gets(R.Cx.env(x), f)
      +t1 = D.Env.defs(R.Cx.env(x))
      {\{True: _ => h22 => e2 => {==}; \{False: \{True: h22 => e2 => K1.ft(K1.Yes(False{}), e2); \{False: h22 => e2 => h22; \{}}}; \{}}} : @a22: Bool -> @b2: Bool -> @h22: K1.Yes(Bool.or(a22, b2)) -> @e2: K1.No(b2) -> K1.Yes(a22)}(M.k.is_next(R.Cx.at(x, n)), R.Step.is_wrong(R.Cx.at(x, n)), (%a2 : Ps.Nx(_); {\{Dr.Tpl: +w => +b => +t2 => _ => By.maybe(Cd.Val, D.Val.den(R.Cx.env(x), env), ys => Ps.Nx(D.Tpl.pos.of(ys, D.Fit.start(t4, w), b, t2, t1, env, kf)), Unit{}, +xs => By.bool(Bool.and(D.Vals.fit(D.Fit.start(t4, w), xs), D.Tab.fits(False{}, t2, env)), ok => Ps.Nx(D.Step.when(ok, u => D.Body.pos(b, t1, D.Tab.eval(t1, t2, D.Rho.of(xs)), kf))), Ps.body.nx(b, t1, D.Tab.eval(t1, t2, D.Rho.of(xs)), kf), Unit{})); \{}} : @t3: Dr.Tpl -> Ps.Nx(D.Tpl.pos.if(t4, t3, R.Cx.env(x), env, kf))}(t)), ({\{Tuple: e => _ => e; \{}} : @h2: A.Sane(x, n) -> R.Fine(x, n)}(S.run.sane(x, real, n))))
    case False{}:
      (v, (+u, (fs, (+kf, (_, (_, (_, (_, a)))))))) = k
      %Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{u, Cd.Val.nil{}}, kf}}, a) : K1.Yes(M.k.is_next(_))
      {==}

# When K has ended
# ----------------

# K has ended after N steps
def Over(-x: R.Cx, -N: Nat) -> Data:
  K1.No(M.k.is_next(R.Cx.at(x, N)))

def over.stays(x: R.Cx, +N: Nat, +m: Nat, +o: Over(x, N), l: T.Le(N, m)) -> Over(x, m):
  match x:
    case R.Cx{+E, +s0, _, _, _, _}:
      %Equal.sym(Cd.Step, Cd.State.run(m, D.Env.defs(E), s0), Cd.State.run(N, D.Env.defs(E), s0), M.k.stays(N, m, D.Env.defs(E), s0, o, l)) : K1.No(M.k.is_next(_))
      o

# the run from the step r on ends
def Ends(-r: Fl.Step, -p: Fs.Prog) -> Data:
  Sigma<&2, &2, Nat, m => K1.No(Rk.is_next(Fl.State.run(m, Fs.Prog.blocks(p), r)))>

# the block that starts in s comes to the step r2, later than a block of the rank t that
# started after m steps
def Next(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -m: Nat, -t: Nat) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Nat, t2 => Sigma<&2, &2, Nat, j => Sigma<&2, &2, Fl.Step, r2 =>
    K1.P4(M.On(m, m2, t, t2), T.Le(t2, 8n), {Fl.State.run(1n+j, Fs.Prog.blocks(p), Fl.Step.next{s}) == r2 : Fl.Step}, S.Step.right(r2, p, x, m2, t2))>>>>

# each right step from which K has less than d steps to go ends
def Less(d: Nat, -p: Fs.Prog, -x: R.Cx, -N: Nat) -> Type:
  match d:
    case 0n:
      Unit
    case 1n+d0:
      @+r: Fl.Step -> @+n: Nat -> @+q: Nat -> @+i: In(r, R.Cx.env(x), p) -> @h: S.Step.right(r, p, x, n, q) -> @l: T.Le(N, Nat.add(n, d0)) -> @+k: T.Le(q, 8n) -> Ends(r, p)

# r: a step that is right, where K is after m steps, later than a block of the rank q that
# started after n steps (side: further on). b: more than the rank q
def ends.go(b: Nat, side: Bool, +r: Fl.Step, +n: Nat, +q: Nat, +m: Nat, +t: Nat, +d: Nat, +p: Fs.Prog, +x: R.Cx, +w: Whole(p, R.Cx.env(x)), +real: N.Real(x), +N: Nat, less: Less(d, p, x, N), +o: Over(x, N),
  +a: K1.Data.if(side, T.Le(1n+n, m), K1.P2({n == m : Nat}, T.Le(1n+t, q))), +lt: T.Le(t, 8n), +i: In(r, R.Cx.env(x), p), +h: S.Step.right(r, p, x, m, t), l: T.Le(N, Nat.add(n, d)), kb: T.Le(q, b)) -> Ends(r, p):
  match b side r:
    case _ _ Fl.Step.done{_}:
      (0n, {==})
    case _ _ Fl.Step.stuck{}:
      (0n, {==})
    case _ _ Fl.Step.wrong{}:
      (0n, {==})
    case _ True{} Fl.Step.next{+s}:
      -t1 = Ends(Fl.Step.next{s}, p)
      By.nat(d, d2 => @less2: Less(d2, p, x, N) -> @l2: T.Le(N, Nat.add(n, d2)) -> t1, less2 => l2 => {\{Tuple: +m4 => \{Tuple: +r3 => \{Tuple: a4 => \{Tuple: _ => h22 => By.bool(M.k.is_next(R.Cx.at(x, m4)), b2 => @t3: K1.Yes(b2) -> @f2: K1.No(b2) -> t1, t3 => f2 => K1.ft(t1, f2), t3 => f2 => K1.ff(t1, t3))(here.next(s, p, x, m4, r3, real, h22))(over.stays(x, N, m4, o, K1.le.trans(N, m, m4, K1.le.trans(N, n, m, A1.le.to(N, Nat.add(n, 0n), n, l2, K1.add.zero(n)), K1.trans.succ(n, m, a)), M.on.le(m, m4, t, r3, a4)))); \{}}; \{}}; \{}}; \{}} : @f3: Found(s, p, x, m, t) -> t1}(found.of(s, p, x, m, t, h)), +d0 => less2 => l2 => less2(Fl.Step.next{s}, m, t, i, h, K1.le.trans(N, 1n+Nat.add(n, d0), Nat.add(m, d0), A1.le.to(N, Nat.add(n, 1n+d0), 1n+Nat.add(n, d0), l2, K1.add.succ(n, d0)), L.le.sum(1n+n, m, d0, d0, a, K1.le.refl(d0))), lt))(less)(l)
    case 0n False{} Fl.Step.next{_}:
      (_, a2) = a
      K1.ff(Ends(r, p), K1.le.trans(1n+t, q, 0n, a2, kb))
    case 1n+(+b0) False{} Fl.Step.next{+s}:
      (e1, a2) = a
      {\{Tuple: m23 => \{Tuple: t23 => \{Tuple: +j3 => \{Tuple: +r23 => \{Tuple: \{Tuple: side3 => o3 => \{Tuple: l4 => \{Tuple: +e3 => g2 => {\{Tuple: +m3 => k => (+bs = Fs.Prog.blocks(p); (Nat.add(1n+j3, m3), (%Equal.sym(Fl.Step, Fl.State.run(Nat.add(1n+j3, m3), bs, r), Fl.State.run(m3, bs, Fl.State.run(1n+j3, bs, r)), M.run.add(1n+j3, m3, bs, r)) : K1.No(Rk.is_next(_)); (%Equal.sym(Fl.Step, Fl.State.run(1n+j3, bs, r), r23, e3) : K1.No(Rk.is_next(Fl.State.run(m3, bs, _))); k)))); \{}} : @h2: Ends(r23, p) -> Ends(r, p)}(ends.go(b0, side3, r23, m, t, m23, t23, d, p, x, w, real, N, less, o, o3, l4, (%e3 : In(_, R.Cx.env(x), p); in.run(1n+j3, r, p, R.Cx.env(x), w, i)), g2, (%e1 : T.Le(N, Nat.add(_, d)); l), K1.le.trans(1n+t, q, 1n+b0, a2, kb))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h4: Next(s, p, x, m, t) -> Ends(r, p)}({\{Tuple: +m22 => \{Tuple: +t22 => \{Tuple: o2 => \{Tuple: l3 => h3 => {\{Tuple: j2 => \{Tuple: r22 => \{Tuple: e2 => \{Tuple: _ => k2 => (m22, (t22, (j2, (r22, (o2, (l3, (e2, k2))))))); \{}}; \{}}; \{}}; \{}} : @h23: S.Reaches(p, x, m22, t22, s) -> Next(s, p, x, m, t)}(here.goes(p, x, w, real, s, i, m22, t22, h3)); \{}}; \{}}; \{}}; \{}} : @f22: Found(s, p, x, m, t) -> Next(s, p, x, m, t)}(found.of(s, p, x, m, t, h)))

def ends.all(d: Nat, +p: Fs.Prog, +x: R.Cx, +w: Whole(p, R.Cx.env(x)), +real: N.Real(x), +N: Nat, +o: Over(x, N)) -> Less(1n+d, p, x, N):
  match d:
    case 0n:
      r => n => q => +i => h => l => +k => ends.go(9n, False{}, r, n, 1n+q, n, q, 0n, p, x, w, real, N, Unit{}, o, ({==}, K1.le.refl(1n+q)), k, i, h, l, k)
    case 1n+(+d0):
      r => n => q => i => h => l => +k => ends.go(9n, False{}, r, n, 1n+q, n, q, 1n+d0, p, x, w, real, N, ends.all(d0, p, x, w, real, N, o), o, ({==}, K1.le.refl(1n+q)), k, i, h, l, k)
