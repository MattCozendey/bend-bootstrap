# A step of the lanes, for the steps of the program and the jobs
# ==============================================================
#
# For the progress of the lanes (handover/progress.txt, parts Own and Work). Inv(a, o, t, most): the program has o steps left, t is a table of the jobs of a, and both weigh no more than most steps. FACT forward: after a step of
# lanes_went.bend that is not the way back, it is so again. When the program did a step, o fell. Else the table weighs no more, and less when a job did a step (must) or is gone.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/left.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_table.bend as T
import ./lanes_went.bend as W
import ./lanes_costs.bend as C
import ./lanes_fold.bend as F

# The program
# -----------

def Any(+bs: C.Bs(), +s: Fl.Step, +k: Nat) -> Data:
  Sigma<&2, &2, Nat, d => K.P2(T.Le(d, k), L.Left(bs, Nil{}, s, d))>

def any.up(+bs: C.Bs(), +s: Fl.Step, +k: Nat, h: Any(bs, s, k)) -> Any(bs, s, 1n+k):
  (+d, (l, x)) = h
  (d, (K.le.succ(d, k, l), x))

def done.no(-G: Type, +s: Fl.Step, z: {W.Step.is_done(s) == False{} : Bool}, h: Sigma<&2, &2, Fl.Val, y => {s == Fl.Step.ret([], y, Nil{}) : Fl.Step}>) -> G:
  (+y, e) = h
  K.ft(G, (%e : {W.Step.is_done(_) == False{} : Bool}; z))

# after n steps
def any(n: Nat, k: Nat, s: Fl.Step, +bs: C.Bs(), h: L.Left(bs, Nil{}, s, k)) -> Any(bs, Fl.State.run(n, bs, s), k):
  match n k s:
    case 0n +k0 +s0:
      (k0, (K.le.refl(k0), h))
    case 1n+(+m) 1n+(+j) Fl.Step.next{+t}:
      (_, l) = h
      any.up(bs, Fl.State.run(m, bs, Fl.State.step(bs, t)), j, any(m, j, Fl.State.step(bs, t), bs, l))
    case 1n+(+m) 0n Fl.Step.done{+v}:
      (0n, ({==}, h))
    case 1n+(+m) 0n Fl.Step.next{+t}:
      (+y, e) = h
      K.ff(Any(bs, Fl.State.run(1n+m, bs, Fl.Step.next{t}), 0n), Equal.cong(Fl.Step, Bool, z => W.Step.is_done(z), Fl.Step.next{t}, Fl.Step.done{y}, e))
    case 1n+(+m) 0n Fl.Step.stuck{}:
      (+y, e) = h
      K.ff(Any(bs, Fl.State.run(1n+m, bs, Fl.Step.stuck{}), 0n), Equal.cong(Fl.Step, Bool, z => W.Step.is_done(z), Fl.Step.stuck{}, Fl.Step.done{y}, e))
    case 1n+(+m) 0n Fl.Step.wrong{}:
      (+y, e) = h
      K.ff(Any(bs, Fl.State.run(1n+m, bs, Fl.Step.wrong{}), 0n), Equal.cong(Fl.Step, Bool, z => W.Step.is_done(z), Fl.Step.wrong{}, Fl.Step.done{y}, e))
    case 1n+(+m) 1n+(+j) Fl.Step.done{+v}:
      K.ff(Any(bs, Fl.State.run(1n+m, bs, Fl.Step.done{v}), 1n+j), h)
    case 1n+(+m) 1n+(+j) Fl.Step.stuck{}:
      K.ff(Any(bs, Fl.State.run(1n+m, bs, Fl.Step.stuck{}), 1n+j), h)
    case 1n+(+m) 1n+(+j) Fl.Step.wrong{}:
      K.ff(Any(bs, Fl.State.run(1n+m, bs, Fl.Step.wrong{}), 1n+j), h)

# d steps are left of o after n steps
def Fewer(+n: Nat, +d: Nat, +o: Nat) -> Data:
  Either<&2, &2, T.Le(1n+d, o), K.P2({n == 0n : Nat}, {d == o : Nat})>

def Root(+bs: C.Bs(), +s: Fl.Step, +n: Nat, +o: Nat) -> Data:
  Sigma<&2, &2, Nat, d => K.P2(Fewer(n, d, o), L.Left(bs, Nil{}, s, d))>

def root.less(+bs: C.Bs(), +s: Fl.Step, +n: Nat, +k: Nat, h: Any(bs, s, k)) -> Root(bs, s, n, 1n+k):
  (+d, (l, x)) = h
  (d, (Inl{l}, x))

def root(n: Nat, k: Nat, s: Fl.Step, +bs: C.Bs(), z: Gc.Alt({n == 0n : Nat}, {W.Step.is_done(s) == False{} : Bool}), h: L.Left(bs, Nil{}, s, k)) -> Root(bs, Fl.State.run(n, bs, s), n, k):
  match n k s z:
    case 0n +k0 +s0 _:
      (k0, (Inr{({==}, {==})}, h))
    case 1n+(+m) 1n+(+j) Fl.Step.next{+t} _:
      (_, l) = h
      root.less(bs, Fl.State.run(m, bs, Fl.State.step(bs, t)), 1n+m, j, any(m, j, Fl.State.step(bs, t), bs, l))
    case 1n+(+m) 0n +s0 Inr{x}:
      done.no(Root(bs, Fl.State.run(1n+m, bs, s0), 1n+m, 0n), s0, x, h)
    case 1n+(+m) 0n +s0 Inl{x}:
      K.ft(Root(bs, Fl.State.run(1n+m, bs, s0), 1n+m, 0n), Equal.cong(Nat, Bool, y => Nat.is_lt(0n, y), 1n+m, 0n, x))
    case 1n+(+m) 1n+(+j) Fl.Step.done{+v} _:
      K.ff(Root(bs, Fl.State.run(1n+m, bs, Fl.Step.done{v}), 1n+m, 1n+j), h)
    case 1n+(+m) 1n+(+j) Fl.Step.stuck{} _:
      K.ff(Root(bs, Fl.State.run(1n+m, bs, Fl.Step.stuck{}), 1n+m, 1n+j), h)
    case 1n+(+m) 1n+(+j) Fl.Step.wrong{} _:
      K.ff(Root(bs, Fl.State.run(1n+m, bs, Fl.Step.wrong{}), 1n+m, 1n+j), h)

# The program at p: w is its cost
def Main(+bs: C.Bs(), +p: S.Point, +w: Nat) -> Data:
  Sigma<&2, &2, Nat, c => K.P2({w == C.Costs(p, c) : Nat}, L.Left(bs, Nil{}, S.Point.step(bs, p), c))>

def down.of(+n: Nat, +d: Nat, +o: Nat, h: Fewer(n, d, o)) -> C.Down(n, d, o):
  match h:
    case Inl{l}:
      Inr{l}
    case Inr{x}:
      Inl{x}

def fewer.of(+n: Nat, +d: Nat, +o: Nat, h: C.Down(n, d, o)) -> Fewer(n, d, o):
  match h:
    case Inl{x}:
      Inr{x}
    case Inr{l}:
      Inl{l}

# All
# ---

def Cat(+xs: W.Names(), +ys: W.Names()) -> W.Names():
  List.append(&2, S.Named, xs, ys)

# the weights: w of the program, and the table t
def Under(+o: Nat, +t: T.Rows(), +most: Nat) -> Data:
  T.Le(Nat.add(T.Weight(o), T.Sum(t)), T.Weight(C.Limit(most)))

# what came of o and t, where the first task did n steps
def Fell(+must: Bool, +n: Nat, +d: Nat, +o: Nat, +t2: T.Rows(), +t: T.Rows(), +ids: F.Ids()) -> Data:
  Either<&2, &2, T.Le(1n+d, o), K.P2({n == 0n : Nat}, K.P2({d == o : Nat}, K.P2(T.Keep(t, ids, t2), T.Le(Nat.add(F.Bit(must), T.Sum(t2)), T.Sum(t)))))>

# the program is at q with the offers es, and the others are us
def Out(+must: Bool, +bs: C.Bs(), +q: S.Point, +es: List<&2, S.Entry>, +us: W.Tasks(), +had: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat) -> Data:
  Sigma<&2, &2, Nat, d => Sigma<&2, &2, T.Rows(), t2 => K.P2(Main(bs, q, d), K.P2(F.Jobs.in(us, bs, t2), K.P2(C.Named.in(Cat(W.Entries.free(es, had), W.Tasks.free(us, had)), bs, t2), K.P2(Under(d, t2, most), Fell(must, n, d, o, t2, t, S.Tasks.owns(us))))))>>

def row.all(own: Maybe<&2, S.Own>, +bs: C.Bs(), +p: S.Point, +t: T.Rows(), +u: T.Rows(), h: F.Row.of(own, bs, p, t), k: T.All.in(t, u)) -> F.Row.of(own, bs, p, u):
  match own:
    case None{}:
      h
    case Some{S.Own{+id, +o, +fs}}:
      F.row.keep(id, o, fs, bs, p, t, Nil{}, u, h, T.all.keep(t, Nil{}, u, k), {==})

def jobs.all(us: W.Tasks(), +bs: C.Bs(), +t: T.Rows(), +u: T.Rows(), h: F.Jobs.in(us, bs, t), +k: T.All.in(t, u)) -> F.Jobs.in(us, bs, u):
  match us:
    case Nil{}:
      Unit{}
    case Con{S.Task{+own, _, +p, _}, +rest}:
      (a, b) = h
      (row.all(own, bs, p, t, u, a, k), jobs.all(rest, bs, t, u, b, k))

def bit.off(must: Bool, +a: Nat, +b: Nat, h: T.Le(Nat.add(F.Bit(must), a), b)) -> T.Le(a, b):
  match must:
    case True{}:
      K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)
    case False{}:
      h

def sums(+wd: Nat, +ls: Nat, +t1: Nat, +wo: Nat, +t: Nat, h: T.Le(1n+Nat.add(ls, wd), wo), k: T.Le(t1, t)) -> T.Le(Nat.add(wd, Nat.add(ls, t1)), Nat.add(wo, t)):
  %K.add.assoc(wd, ls, t1) : T.Le(_, Nat.add(wo, t))
  %K.add.comm(ls, wd) : T.Le(Nat.add(_, t1), Nat.add(wo, t))
  K.le.trans(Nat.add(Nat.add(ls, wd), t1), 1n+Nat.add(Nat.add(ls, wd), t1), Nat.add(wo, t), K.le.succ(Nat.add(Nat.add(ls, wd), t1), Nat.add(Nat.add(ls, wd), t1), K.le.refl(Nat.add(Nat.add(ls, wd), t1))), B.le.add2(1n+Nat.add(ls, wd), t1, wo, t, h, k))

# the program did a step, and ls are the rows of its new offers
def out.new(+must: Bool, +bs: C.Bs(), +q: S.Point, +es: List<&2, S.Entry>, +us: W.Tasks(), +had: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +d: Nat, +t1: T.Rows(), +l: T.Le(1n+d, o), x: Main(bs, q, d), j: F.Jobs.in(us, bs, t1),
  f: C.Named.in(W.Tasks.free(us, had), bs, t1), le: T.Le(Nat.add(F.Bit(must), T.Sum(t1)), T.Sum(t)), un: Under(o, t, most), w: C.News(W.Entries.free(es, had), bs, 8n, d)) -> Out(must, bs, q, es, us, had, o, t, n, most):
  (+ls, (fw, i)) = w
  +t2 = {T.On(ls, t1) : T.Rows()}
  +k1 = {T.in.behind(t1, t1, ls, T.in.all(t1)) : T.All.in(t1, T.On(ls, t1))}
  (d, (t2, (x, (jobs.all(us, bs, t1, t2, j, k1), (F.named.on(W.Entries.free(es, had), W.Tasks.free(us, had), bs, t2, F.named.all(W.Entries.free(es, had), bs, ls, t2, i, T.in.front(ls, ls, t1, T.in.all(ls))), F.named.all(W.Tasks.free(us, had), bs, t1, t2, f, k1)),
    (K.le.trans(Nat.add(T.Weight(d), T.Sum(t2)), Nat.add(T.Weight(o), T.Sum(t)), T.Weight(C.Limit(most)), (%Equal.sym(Nat, T.Sum(T.On(ls, t1)), Nat.add(T.Sum(ls), T.Sum(t1)), T.sum.on(ls, t1)) : T.Le(Nat.add(T.Weight(d), _), Nat.add(T.Weight(o), T.Sum(t)));
      sums(T.Weight(d), T.Sum(ls), T.Sum(t1), T.Weight(o), T.Sum(t), T.weight.new(d, o, T.Sum(ls), l, T.few.sum(ls, 8n, d, fw)), bit.off(must, T.Sum(t1), T.Sum(t), le))), un), Inl{l}))))))

def fewer.le(+n: Nat, +d: Nat, +o: Nat, h: Fewer(n, d, o)) -> T.Le(d, o):
  match h:
    case Inl{l}:
      K.le.trans(d, 1n+d, o, K.le.succ(d, d, K.le.refl(d)), l)
    case Inr{x}:
      (_, e) = x
      (%e : T.Le(d, _); K.le.refl(d))

def fell.of(+must: Bool, +n: Nat, +d: Nat, +o: Nat, +t2: T.Rows(), +t: T.Rows(), +ids: F.Ids(), k: T.Keep(t, ids, t2), h: Fewer(n, d, o), l: T.Le(Nat.add(F.Bit(must), T.Sum(t2)), T.Sum(t))) -> Fell(must, n, d, o, t2, t, ids):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      (z, e) = x
      Inr{(z, (e, (k, l)))}

# its offers are old ones
def out.old(+must: Bool, +bs: C.Bs(), +q: S.Point, +es: List<&2, S.Entry>, +us: W.Tasks(), +had: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +d: Nat, +t1: T.Rows(), +l: Fewer(n, d, o), x: Main(bs, q, d), j: F.Jobs.in(us, bs, t1),
  f: C.Named.in(W.Tasks.free(us, had), bs, t1), +le: T.Le(Nat.add(F.Bit(must), T.Sum(t1)), T.Sum(t)), un: Under(o, t, most), k: T.Keep(t, S.Tasks.owns(us), t1), i: C.Named.in(W.Entries.free(es, had), bs, t1)) -> Out(must, bs, q, es, us, had, o, t, n, most):
  (d, (t1, (x, (j, (F.named.on(W.Entries.free(es, had), W.Tasks.free(us, had), bs, t1, i, f),
    (K.le.trans(Nat.add(T.Weight(d), T.Sum(t1)), Nat.add(T.Weight(o), T.Sum(t)), T.Weight(C.Limit(most)), B.le.add2(T.Weight(d), T.Sum(t1), T.Weight(o), T.Sum(t), T.weight.le(d, o, fewer.le(n, d, o, l)), bit.off(must, T.Sum(t1), T.Sum(t), le)), un), fell.of(must, n, d, o, t1, t, S.Tasks.owns(us), k, l, le)))))))

# it fell, and its offers are new
def out.step(+must: Bool, +bs: C.Bs(), +p: S.Point, +q: S.Point, +hd: S.Hand, +es: List<&2, S.Entry>, +us: W.Tasks(), +had: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +c: Nat, +eo: {o == C.Costs(p, c) : Nat}, fa: C.Falls(p, q, n), tn: W.Task.new(bs, S.Task{None{}, hd, q, es}), un: Under(o, t, most),
  r: Root(bs, S.Point.step(bs, q), n, c), h: F.Folded(must, us, bs, had, t)) -> Out(must, bs, q, es, us, had, o, t, n, most):
  (_, (l8, op)) = tn
  (+d, (l, +x)) = r
  (+t1, (j, (f, (_, le)))) = h
  out.new(must, bs, q, es, us, had, o, t, n, most, C.Costs(q, d), t1, (%Equal.sym(Nat, o, C.Costs(p, c), eo) : T.Le(1n+C.Costs(q, d), _); C.costs.falls(p, q, n, d, c, down.of(n, d, c, l), fa)), (d, ({==}, x)), j, f, le, un,
    C.news.up(W.Entries.free(es, had), bs, 8n, q, d, C.news(es, 8n, bs, had, Nil{}, q, d, Unit{}, x, l8, op)))

# the first task was at p with the offers ys, and had c steps left
def out.of(+must: Bool, +bs: C.Bs(), +p: S.Point, +q: S.Point, +hd: S.Hand, +es: List<&2, S.Entry>, +us: W.Tasks(), +had: F.Ids(), +post: F.Ids(), +eh: {had == F.Cat(S.Tasks.owns(us), post) : F.Ids()}, +ys: W.Names(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +c: Nat, +eo: {o == C.Costs(p, c) : Nat},
  w: F.Offers(bs, None{}, hd, p, q, es, had, ys, n), i: C.Named.in(ys, bs, t), un: Under(o, t, most), r: Root(bs, S.Point.step(bs, q), n, c), h: F.Folded(must, us, bs, had, t)) -> Out(must, bs, q, es, us, had, o, t, n, most):
  match w:
    case Inl{Tuple{ln, tn}}:
      out.step(must, bs, p, q, hd, es, us, had, o, t, n, most, c, eo, Inl{ln}, tn, un, r, h)
    case Inr{Tuple{_, Inr{Tuple{l, tn}}}}:
      out.step(must, bs, p, q, hd, es, us, had, o, t, n, most, c, eo, Inr{l}, tn, un, r, h)
    case Inr{Tuple{z, Inl{Tuple{lp, a}}}}:
      (+d, (l, +x)) = r
      (+t1, (j, (f, (+k, le)))) = h
      out.old(must, bs, q, es, us, had, o, t, n, most, C.Costs(q, d), t1, (%Equal.sym(Nat, o, C.Costs(p, c), eo) : Fewer(n, C.Costs(q, d), _); fewer.of(n, C.Costs(q, d), C.Costs(p, c), C.costs.stays(p, q, n, d, c, z, lp, down.of(n, d, c, l)))), (d, ({==}, x)), j, f, le, un, k, F.named.keep(W.Entries.free(es, had), bs, t, S.Tasks.owns(us), t1, F.named.some(W.Entries.free(es, had), bs, t, ys, i, a), k,
        K.p2.snd(F.Frees(W.Entries.free(es, had), Nil{}), F.Frees(W.Entries.free(es, had), S.Tasks.owns(us)), F.frees.part(W.Entries.free(es, had), had, Nil{}, S.Tasks.owns(us), post, eh, F.entries.frees(es, had)))))

# The whole
# ---------

def Root.in(ts: W.Tasks(), +bs: C.Bs(), +o: Nat) -> Data:
  match ts:
    case Con{S.Task{None{}, _, +p, _}, _}:
      Main(bs, p, o)
    case _:
      {False{} == True{} : Bool}

def Inv(+bs: C.Bs(), +a: S.All, +la: F.Ids(), +o: Nat, +t: T.Rows(), +most: Nat) -> Data:
  K.P2(Root.in(N.All.tasks(a), bs, o), K.P2(F.Jobs.in(S.Tasks.rest(N.All.tasks(a)), bs, t), K.P2(C.Named.in(W.Free(a, la), bs, t), Under(o, t, most))))

# what a step makes of it
def After(+must: Bool, +bs: C.Bs(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat) -> Data:
  Sigma<&2, &2, Nat, d => Sigma<&2, &2, T.Rows(), t2 => K.P2(Inv(bs, b, lb, d, t2, most), Fell(must, n, d, o, t2, t, S.Tasks.owns(S.Tasks.rest(N.All.tasks(b)))))>>

def after.of(+must: Bool, +bs: C.Bs(), +h: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +us: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, x: Out(must, bs, q, es, us, W.Had(S.All{Con{S.Task{None{}, h, q, es}, us}, ss, ck}, lb), o, t, n, most)) ->
  After(must, bs, S.All{Con{S.Task{None{}, h, q, es}, us}, ss, ck}, lb, o, t, n, most):
  (+d, (+t2, (a, (b, (c, (e, f)))))) = x
  (d, (t2, ((a, (b, (c, e))), f)))

def Steps(+must: Bool, +bs: C.Bs(), +a: S.All, +la: F.Ids(), +b: S.All, +lb: F.Ids(), +n: Nat) -> Data:
  K.P2(W.Root.went(N.All.tasks(a), N.All.tasks(b), bs, W.Had(a, la), W.Had(b, lb), n), K.P2(K.P2(S.All.once(b), W.Jobs.went(S.Tasks.rest(N.All.tasks(b)), bs, S.Tasks.rest(N.All.tasks(a)), W.Free(a, la), W.Had(a, la), W.Had(b, lb))),
    F.Must(must, S.Tasks.rest(N.All.tasks(b)), bs, S.Tasks.rest(N.All.tasks(a)), W.Free(a, la), W.Had(a, la), W.Had(b, lb))))

def forward.of(+must: Bool, +bs: C.Bs(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +rs: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +h1: S.Hand, +q: S.Point, +es1: List<&2, S.Entry>, +us: W.Tasks(), +ss1: List<&2, S.Said>, +ck1: Maybe<&2, Ss.Call>, +la: F.Ids(), +lb: F.Ids(),
  +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, x: Inv(bs, S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, la, o, t, most), y: Steps(must, bs, S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, la, S.All{Con{S.Task{None{}, h1, q, es1}, us}, ss1, ck1}, lb, n)) ->
  After(must, bs, S.All{Con{S.Task{None{}, h1, q, es1}, us}, ss1, ck1}, lb, o, t, n, most):
  ((+c, (+eo, le)), (j, (+f, un))) = x
  ((z, (_, (go, w))), (((_, (hp, (_, (on, _)))), g), m)) = y
  +had = {W.Had(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, la) : F.Ids()}
  +had1 = {W.Had(S.All{Con{S.Task{None{}, h1, q, es1}, us}, ss1, ck1}, lb) : F.Ids()}
  +two = {F.named.left(W.Entries.free(es, had), W.Tasks.free(rs, had), bs, t, f) : K.P2(C.Named.in(W.Entries.free(es, had), bs, t), C.Named.in(W.Tasks.free(rs, had), bs, t))}
  after.of(must, bs, h1, q, es1, us, ss1, ck1, lb, o, t, n, most, out.of(must, bs, p, q, h1, es1, us, had1, F.Cat(S.Said.ids(ss1), lb), {==}, W.Entries.free(es, had), o, t, n, most, c, eo, w, K.p2.fst(C.Named.in(W.Entries.free(es, had), bs, t), C.Named.in(W.Tasks.free(rs, had), bs, t), two), un,
    (%go : Root(bs, _, n, c); root(n, c, S.Point.step(bs, p), bs, z, le)),
    F.fold(us, must, bs, rs, W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, la), had, had1, t, Nil{}, F.Cat(S.Said.ids(ss1), lb), t, {==}, F.Cat(S.Tasks.owns(us), S.Said.ids(ss1)), S.Said.ids(ss1), {==}, on, hp, g, m, T.keep.all(t, Nil{}), j, K.p2.snd(C.Named.in(W.Entries.free(es, had), bs, t), C.Named.in(W.Tasks.free(rs, had), bs, t), two), f)))

def lead.no(-G: Type, h: S.Hand, +own: S.Own, +q: S.Point, +es: List<&2, S.Entry>, +us: W.Tasks(), l: S.Tasks.lead(Con{S.Task{Some{own}, h, q, es}, us})) -> G:
  match h:
    case S.Hand.runs{_}:
      Empty.absurd(G, l)
    case S.Hand.parks{}:
      Empty.absurd(G, l)
    case S.Hand.leaves{_}:
      Empty.absurd(G, l)
    case S.Hand.left{}:
      Empty.absurd(G, l)

# FACT
def forward(+must: Bool, +bs: C.Bs(), a: S.All, b: S.All, +la: F.Ids(), +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, x: Inv(bs, a, la, o, t, most), y: Steps(must, bs, a, la, b, lb, n)) -> After(must, bs, b, lb, o, t, n, most):
  match a b:
    case S.All{Con{S.Task{None{}, +h, +p, +es}, +rs}, +ss, +ck} S.All{Con{S.Task{None{}, +h1, +q, +es1}, +us}, +ss1, +ck1}:
      forward.of(must, bs, h, p, es, rs, ss, ck, h1, q, es1, us, ss1, ck1, la, lb, o, t, n, most, x, y)
    case S.All{Con{S.Task{Some{_}, _, _, _}, _}, _, _} +b0:
      (z, _) = x
      K.ff(After(must, bs, b0, lb, o, t, n, most), z)
    case S.All{Nil{}, _, _} +b0:
      (z, _) = x
      K.ff(After(must, bs, b0, lb, o, t, n, most), z)
    case S.All{Con{S.Task{None{}, _, _, _}, _}, _, _} S.All{Nil{}, +ss1, +ck1}:
      (z, _) = y
      K.ff(After(must, bs, S.All{Nil{}, ss1, ck1}, lb, o, t, n, most), z)
    case S.All{Con{S.Task{None{}, _, _, _}, _}, _, _} S.All{Con{S.Task{Some{+w}, +h1, +q, +es1}, +us}, +ss1, +ck1}:
      (_, (((l, _), _), _)) = y
      lead.no(After(must, bs, S.All{Con{S.Task{Some{w}, h1, q, es1}, us}, ss1, ck1}, lb, o, t, n, most), h1, w, q, es1, us, l)
