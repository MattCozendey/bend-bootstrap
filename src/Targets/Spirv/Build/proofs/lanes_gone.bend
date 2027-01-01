# A step of the lanes with progress in the jobs
# =============================================
#
# For the progress of the lanes (handover/progress.txt, part Work). W.Jobs.fell says that a job did a step, or that one is there no more. FACT fell: in both cases the table weighs less, when the program did no step.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_table.bend as T
import ./lanes_went.bend as W
import ./lanes_costs.bend as C
import ./lanes_fold.bend as F
import ./lanes_forward.bend as Fo

# Without the row id
# ------------------

def no.one(+i: Nat, +j: Nat, h: {Nat.is_eq(j, i) == False{} : Bool}) -> T.No(Con{j, Nil{}}, i):
  F.no.join(Nat.is_eq(i, j), False{}, (%F.eq.back(j, i) : {_ == False{} : Bool}; h), {==})

def row.drop.of(+i: Nat, +o: S.Offer, +fs: C.Fs(), +rest: W.Tasks(), +p: S.Point, +bs: C.Bs(), +t: T.Rows(), +u: T.Rows(), +id: Nat, r: F.Row.of(Some{S.Own{i, o, fs}}, bs, p, t), k: T.Keep(t, Con{id, Nil{}}, u), n: K.P2({Nat.is_eq(id, i) == False{} : Bool}, T.No(S.Tasks.owns(rest), id))) ->
  K.P2(F.Row.of(Some{S.Own{i, o, fs}}, bs, p, u), T.No(S.Tasks.owns(rest), id)):
  (a, b) = n
  (F.row.keep(i, o, fs, bs, p, t, Con{id, Nil{}}, u, r, k, no.one(i, id, a)), b)

def row.drop(own: Maybe<&2, S.Own>, +rest: W.Tasks(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +bs: C.Bs(), +t: T.Rows(), +u: T.Rows(), +id: Nat, r: F.Row.of(own, bs, p, t), k: T.Keep(t, Con{id, Nil{}}, u), n: T.No(S.Tasks.owns(Con{S.Task{own, h, p, es}, rest}), id)) ->
  K.P2(F.Row.of(own, bs, p, u), T.No(S.Tasks.owns(rest), id)):
  match own:
    case None{}:
      K.ff(K.P2(F.Row.of(None{}, bs, p, u), T.No(S.Tasks.owns(rest), id)), r)
    case Some{S.Own{+i, +o, +fs}}:
      row.drop.of(i, o, fs, rest, p, bs, t, u, id, r, k, F.or.no(Nat.is_eq(id, i), S.Nats.has(S.Tasks.owns(rest), id), n))

def jobs.drop.con(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +rest: W.Tasks(), +bs: C.Bs(), +u: T.Rows(), +id: Nat, x: K.P2(F.Row.of(own, bs, p, u), T.No(S.Tasks.owns(rest), id)), ih: T.No(S.Tasks.owns(rest), id) -> F.Jobs.in(rest, bs, u)) ->
  F.Jobs.in(Con{S.Task{own, hd, p, es}, rest}, bs, u):
  (r, n) = x
  (r, ih(n))

def jobs.drop(us: W.Tasks(), +bs: C.Bs(), +t: T.Rows(), +u: T.Rows(), +id: Nat, h: F.Jobs.in(us, bs, t), +k: T.Keep(t, Con{id, Nil{}}, u), n: T.No(S.Tasks.owns(us), id)) -> F.Jobs.in(us, bs, u):
  match us:
    case Nil{}:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest}:
      (a, b) = h
      jobs.drop.con(own, hd, p, es, rest, bs, u, id, row.drop(own, rest, hd, p, es, bs, t, u, id, a, k, n), m => jobs.drop(rest, bs, t, u, id, b, k, m))

def frees.one.con(+i: Nat, +o: S.Offer, +rest: W.Names(), +id: Nat, n: K.P2({Nat.is_eq(id, i) == False{} : Bool}, T.No(W.Named.ids(rest), id)), ih: T.No(W.Named.ids(rest), id) -> F.Frees(rest, Con{id, Nil{}})) -> F.Frees(Con{S.Named{i, o}, rest}, Con{id, Nil{}}):
  (a, b) = n
  (no.one(i, id, a), ih(b))

def frees.one(xs: W.Names(), +id: Nat, n: T.No(W.Named.ids(xs), id)) -> F.Frees(xs, Con{id, Nil{}}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{S.Named{+i, +o}, +rest}:
      frees.one.con(i, o, rest, id, F.or.no(Nat.is_eq(id, i), S.Nats.has(W.Named.ids(rest), id), n), m => frees.one(rest, id, m))

# The row of a number
# -------------------

def Has(+t: T.Rows(), +id: Nat) -> Data:
  Sigma<&2, &2, Nat, c => T.In(t, T.Row{id, c})>

def eq.nat(+i: Nat, +j: Nat, +t: T.Rows(), +c: Nat, e: {Nat.is_eq(i, j) == True{} : Bool}, x: T.In(t, T.Row{j, c})) -> Has(t, i):
  (c, (%Equal.sym(Nat, i, j, K.eq.nat(i, j, e)) : T.In(t, T.Row{_, c}); x))

def or.yes(a: Bool, -b: Bool, -G: Type, q: {Bool.or(a, b) == True{} : Bool}, f: {a == True{} : Bool} -> G, g: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(q)

def row.has(+i: Nat, +o: S.Offer, +fs: C.Fs(), +bs: C.Bs(), +p: S.Point, +t: T.Rows(), +id: Nat, r: F.Row.of(Some{S.Own{i, o, fs}}, bs, p, t), e: {Nat.is_eq(id, i) == True{} : Bool}) -> Has(t, id):
  (+c, (x, _)) = r
  eq.nat(id, i, t, c, e, x)

def jobs.has(us: W.Tasks(), +bs: C.Bs(), +t: T.Rows(), +id: Nat, h: F.Jobs.in(us, bs, t), q: {S.Nats.has(S.Tasks.owns(us), id) == True{} : Bool}) -> Has(t, id):
  match us:
    case Nil{}:
      K.ff(Has(t, id), q)
    case Con{S.Task{Some{S.Own{+i, +o, +fs}}, +hd, +p, +es}, +rest}:
      (+a, +b) = h
      or.yes(Nat.is_eq(id, i), S.Nats.has(S.Tasks.owns(rest), id), Has(t, id), q, e => row.has(i, o, fs, bs, p, t, id, a, e), e => jobs.has(rest, bs, t, id, b, e))
    case Con{S.Task{None{}, +hd, +p, +es}, +rest}:
      (a, _) = h
      K.ff(Has(t, id), a)

def name.has(+i: Nat, +o: S.Offer, +bs: C.Bs(), +t: T.Rows(), +id: Nat, r: Sigma<&2, &2, Nat, c => K.P2(T.In(t, T.Row{i, c}), C.Offer.costs(bs, o, c))>, e: {Nat.is_eq(id, i) == True{} : Bool}) -> Has(t, id):
  (+c, (x, _)) = r
  eq.nat(id, i, t, c, e, x)

def names.has(xs: W.Names(), +bs: C.Bs(), +t: T.Rows(), +id: Nat, h: C.Named.in(xs, bs, t), q: {S.Nats.has(W.Named.ids(xs), id) == True{} : Bool}) -> Has(t, id):
  match xs:
    case Nil{}:
      K.ff(Has(t, id), q)
    case Con{S.Named{+i, +o}, +rest}:
      (+a, +b) = h
      or.yes(Nat.is_eq(id, i), S.Nats.has(W.Named.ids(rest), id), Has(t, id), q, e => name.has(i, o, bs, t, id, a, e), e => names.has(rest, bs, t, id, b, e))

def has.on(+xs: F.Ids(), +ys: F.Ids(), +id: Nat, h: {S.Nats.has(F.Cat(xs, ys), id) == True{} : Bool}) -> {Bool.or(S.Nats.has(xs, id), S.Nats.has(ys, id)) == True{} : Bool}:
  %T.has.on(xs, ys, id) : {_ == True{} : Bool}
  h

# A job that is gone
# ------------------

# as Fo.After, without the rows that stay
def Did(+must: Bool, +bs: C.Bs(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat) -> Data:
  Sigma<&2, &2, Nat, d => Sigma<&2, &2, T.Rows(), t2 => K.P2(Fo.Inv(bs, b, lb, d, t2, most), Either<&2, &2, T.Le(1n+d, o), K.P2({n == 0n : Nat}, K.P2({d == o : Nat}, T.Le(Nat.add(F.Bit(must), T.Sum(t2)), T.Sum(t))))>)>>

def did.fell(+must: Bool, +bs: C.Bs(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +d: Nat, +t2: T.Rows(), i: Fo.Inv(bs, b, lb, d, t2, most), f: Fo.Fell(must, n, d, o, t2, t, S.Tasks.owns(S.Tasks.rest(N.All.tasks(b))))) -> Did(must, bs, b, lb, o, t, n, most):
  match f:
    case Inl{l}:
      (d, (t2, (i, Inl{l})))
    case Inr{x}:
      (z, (e, (_, l))) = x
      (d, (t2, (i, Inr{(z, (e, l))})))

def did.of(+must: Bool, +bs: C.Bs(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, h: Fo.After(must, bs, b, lb, o, t, n, most)) -> Did(must, bs, b, lb, o, t, n, most):
  (+d, (+t2, (i, f))) = h
  did.fell(must, bs, b, lb, o, t, n, most, d, t2, i, f)

def row.at(a: S.All, +la: F.Ids(), +bs: C.Bs(), +o: Nat, +t: T.Rows(), +most: Nat, +id: Nat, i: Fo.Inv(bs, a, la, o, t, most), q: {S.Nats.has(W.Jobs.ids(a, la), id) == True{} : Bool}) -> Has(t, id):
  match a:
    case S.All{Con{S.Task{None{}, +h, +p, +es}, +rs}, +ss, +ck}:
      (_, (+j, (+f, _))) = i
      or.yes(S.Nats.has(S.Tasks.owns(rs), id), S.Nats.has(W.Named.ids(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, la)), id), Has(t, id), has.on(S.Tasks.owns(rs), W.Named.ids(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, la)), id, q),
        e => jobs.has(rs, bs, t, id, j, e), e => names.has(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, la), bs, t, id, f, e))
    case S.All{Con{S.Task{Some{_}, _, _, _}, _}, _, _}:
      (z, _) = i
      K.ff(Has(t, id), z)
    case S.All{Nil{}, _, _}:
      (z, _) = i
      K.ff(Has(t, id), z)

# b without the row id
def drop.of(+bs: C.Bs(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +rs: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l0: F.Ids(), +d: Nat, +t: T.Rows(), +u: T.Rows(), +most: Nat, +id: Nat, i: Fo.Inv(bs, S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, l0, d, t, most), +k: T.Keep(t, Con{id, Nil{}}, u), l: T.Le(T.Sum(u), T.Sum(t)),
  n: K.P2(T.No(S.Tasks.owns(rs), id), T.No(W.Named.ids(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, l0)), id))) -> Fo.Inv(bs, S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, l0, d, u, most):
  (r, (j, (f, un))) = i
  (a, b) = n
  (r, (jobs.drop(rs, bs, t, u, id, j, k, a), (F.named.keep(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, l0), bs, t, Con{id, Nil{}}, u, f, k, frees.one(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, l0), id, b)),
    K.le.trans(Nat.add(T.Weight(d), T.Sum(u)), Nat.add(T.Weight(d), T.Sum(t)), T.Weight(C.Limit(most)), K.le.mono(T.Weight(d), T.Sum(u), T.Sum(t), l), un))))

def drop(b: S.All, +lb: F.Ids(), +bs: C.Bs(), +d: Nat, +t: T.Rows(), +u: T.Rows(), +most: Nat, +id: Nat, i: Fo.Inv(bs, b, lb, d, t, most), k: T.Keep(t, Con{id, Nil{}}, u), l: T.Le(T.Sum(u), T.Sum(t)), n: T.No(W.Jobs.ids(b, lb), id)) -> Fo.Inv(bs, b, lb, d, u, most):
  match b:
    case S.All{Con{S.Task{None{}, +h, +p, +es}, +rs}, +ss, +ck}:
      drop.of(bs, h, p, es, rs, ss, ck, lb, d, t, u, most, id, i, k, l, F.no.on(S.Tasks.owns(rs), W.Named.ids(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, lb)), id, n))
    case S.All{Con{S.Task{Some{+w}, +h, +p, +es}, +rs}, +ss, +ck}:
      (z, _) = i
      K.ff(Fo.Inv(bs, S.All{Con{S.Task{Some{w}, h, p, es}, rs}, ss, ck}, lb, d, u, most), z)
    case S.All{Nil{}, +ss, +ck}:
      (z, _) = i
      K.ff(Fo.Inv(bs, S.All{Nil{}, ss, ck}, lb, d, u, most), z)

def owns.no(b: S.All, +lb: F.Ids(), +bs: C.Bs(), +d: Nat, +t: T.Rows(), +most: Nat, +id: Nat, i: Fo.Inv(bs, b, lb, d, t, most), n: T.No(W.Jobs.ids(b, lb), id)) -> T.No(S.Tasks.owns(S.Tasks.rest(N.All.tasks(b))), id):
  match b:
    case S.All{Con{S.Task{None{}, +h, +p, +es}, +rs}, +ss, +ck}:
      K.p2.fst(T.No(S.Tasks.owns(rs), id), T.No(W.Named.ids(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, lb)), id), F.no.on(S.Tasks.owns(rs), W.Named.ids(W.Free(S.All{Con{S.Task{None{}, h, p, es}, rs}, ss, ck}, lb)), id, n))
    case S.All{Con{S.Task{Some{+w}, +h, +p, +es}, +rs}, +ss, +ck}:
      (z, _) = i
      K.ff(T.No(S.Tasks.owns(rs), id), z)
    case S.All{Nil{}, +ss, +ck}:
      {==}

def gone.cut(+bs: C.Bs(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +id: Nat, +d: Nat, +t2: T.Rows(), i: Fo.Inv(bs, b, lb, d, t2, most), no: T.No(W.Jobs.ids(b, lb), id), z: {n == 0n : Nat}, e: {d == o : Nat}, +l: T.Le(T.Sum(t2), T.Sum(t)), w: T.Swapped(t2, id, Nil{}, 1n)) ->
  Did(True{}, bs, b, lb, o, t, n, most):
  (+t3, (_, (k, +l3))) = w
  (d, (t3, (drop(b, lb, bs, d, t2, t3, most, id, i, k, K.le.trans(T.Sum(t3), 1n+T.Sum(t3), T.Sum(t2), K.le.succ(T.Sum(t3), T.Sum(t3), K.le.refl(T.Sum(t3))), l3), no), Inr{(z, (e, K.le.trans(1n+T.Sum(t3), T.Sum(t2), T.Sum(t), l3, l)))})))

def gone.row(+bs: C.Bs(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +id: Nat, +d: Nat, +t2: T.Rows(), +i: Fo.Inv(bs, b, lb, d, t2, most), +no: T.No(W.Jobs.ids(b, lb), id), z: {n == 0n : Nat}, e: {d == o : Nat}, l: T.Le(T.Sum(t2), T.Sum(t)), k: T.Keep(t, S.Tasks.owns(S.Tasks.rest(N.All.tasks(b))), t2), r: Has(t, id)) ->
  Did(True{}, bs, b, lb, o, t, n, most):
  (+c, x) = r
  gone.cut(bs, b, lb, o, t, n, most, id, d, t2, i, no, z, e, l, T.dropped(t2, id, c, T.kept(t, S.Tasks.owns(S.Tasks.rest(N.All.tasks(b))), t2, id, c, x, k, owns.no(b, lb, bs, d, t2, most, id, i, no))))

def gone.fell(+bs: C.Bs(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +id: Nat, +d: Nat, +t2: T.Rows(), i: Fo.Inv(bs, b, lb, d, t2, most), no: T.No(W.Jobs.ids(b, lb), id), r: Has(t, id), f: Fo.Fell(False{}, n, d, o, t2, t, S.Tasks.owns(S.Tasks.rest(N.All.tasks(b))))) -> Did(True{}, bs, b, lb, o, t, n, most):
  match f:
    case Inl{l}:
      (d, (t2, (i, Inl{l})))
    case Inr{x}:
      (z, (e, (k, l))) = x
      gone.row(bs, b, lb, o, t, n, most, id, d, t2, i, no, z, e, l, k, r)

def gone(+bs: C.Bs(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +id: Nat, no: T.No(W.Jobs.ids(b, lb), id), r: Has(t, id), h: Fo.After(False{}, bs, b, lb, o, t, n, most)) -> Did(True{}, bs, b, lb, o, t, n, most):
  (+d, (+t2, (i, f))) = h
  gone.fell(bs, b, lb, o, t, n, most, id, d, t2, i, no, r, f)

def Went(+bs: C.Bs(), +a: S.All, +la: F.Ids(), +b: S.All, +lb: F.Ids(), +n: Nat) -> Data:
  K.P2(W.Root.went(N.All.tasks(a), N.All.tasks(b), bs, W.Had(a, la), W.Had(b, lb), n), K.P2(S.All.once(b), W.Jobs.went(S.Tasks.rest(N.All.tasks(b)), bs, S.Tasks.rest(N.All.tasks(a)), W.Free(a, la), W.Had(a, la), W.Had(b, lb))))

def steps(+must: Bool, +bs: C.Bs(), +a: S.All, +la: F.Ids(), +b: S.All, +lb: F.Ids(), +n: Nat, h: Went(bs, a, la, b, lb, n), m: F.Must(must, S.Tasks.rest(N.All.tasks(b)), bs, S.Tasks.rest(N.All.tasks(a)), W.Free(a, la), W.Had(a, la), W.Had(b, lb))) -> Fo.Steps(must, bs, a, la, b, lb, n):
  (r, j) = h
  (r, (j, m))

def fell(+bs: C.Bs(), +a: S.All, +la: F.Ids(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, +i: Fo.Inv(bs, a, la, o, t, most), h: Went(bs, a, la, b, lb, n), f: W.Jobs.fell(bs, a, la, b, lb)) -> Did(True{}, bs, b, lb, o, t, n, most):
  match f:
    case Inl{x}:
      (+id, (y, no)) = x
      gone(bs, b, lb, o, t, n, most, id, no, row.at(a, la, bs, o, t, most, id, i, y), Fo.forward(False{}, bs, a, b, la, lb, o, t, n, most, i, steps(False{}, bs, a, la, b, lb, n, h, Unit{})))
    case Inr{x}:
      (+t0, (+u, (+m, (l, ((fr, iu), w))))) = x
      did.of(True{}, bs, b, lb, o, t, n, most, Fo.forward(True{}, bs, a, b, la, lb, o, t, n, most, i, steps(True{}, bs, a, la, b, lb, n, h, (u, (iu, (t0, (m, (l, (fr, w)))))))))

# FACT
def same(+bs: C.Bs(), +a: S.All, +la: F.Ids(), +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, i: Fo.Inv(bs, a, la, o, t, most), h: Went(bs, a, la, b, lb, n)) -> Did(False{}, bs, b, lb, o, t, n, most):
  did.of(False{}, bs, b, lb, o, t, n, most, Fo.forward(False{}, bs, a, b, la, lb, o, t, n, most, i, steps(False{}, bs, a, la, b, lb, n, h, Unit{})))
