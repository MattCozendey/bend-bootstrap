# Build: what the plain objects of a book take
# ============================================
#
# Four sums over the three sides of each def: the bytes of the functions (m + 7 for each one),
# how many there are, how many labels they name, and the names of the homes. Each one is
# bounded by the nodes of the book in its data form (../../Flat/proofs/spec.bend).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../Names/impl.bend as Nm
import ../../../Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/impl.bend as Nt
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/few.bend as Fe
import ../../../Flat/proofs/plain_each.bend as Pe
import ../../Flat/proofs/few_object.bend as Fo
import ../../../Flat/proofs/weight_term.bend as Te
import ../../Flat/proofs/weight_def.bend as Wd
import ../../../Flat/proofs/whole_plain.bend as Wp
import ../../../Drive/proofs/call_defs.bend as Cf
import ../../Link/impl.bend as Lk
import ../../Link/proofs/object.bend as Oj
import ../../../Build/impl.bend as Bd
import ../../../Build/proofs/whole.bend as Bw
import ./status_code.bend as Sc
import ./status_objs.bend as So
import ./plain_walk.bend as Wa
import ../../Flat/proofs/plain.bend as Pla
import ../../Flat/proofs/whole_plain.bend as Who
import ../../../../Shared/shared.bend as Sd

# Measures
# --------

def Load(d: Bk.Def, o: Ob.Obj) -> Nat:
  Pla.Obj.load(o)

def Funs(d: Bk.Def, o: Ob.Obj) -> Nat:
  Lk.Obj.count(o)

def Labs(d: Bk.Def, o: Ob.Obj) -> Nat:
  Sc.count.labels(o)

# what a home adds to the names (plain_names.bend)
def Long(d: Bk.Def, o: Ob.Obj) -> Nat:
  12n+List.length(&2, Word(8n), Bd.Def.name(d))

# One def
# -------

# the nodes of the def k with the body v, without its type
def Least(+l: Nat, +v: Bk.Term) -> Nat:
  Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(3n, Pg.Form.size.term(v))), 3n))

def table.same(t: Nm.Trie<Ob.Place>) -> {Sc.Trie.count(Ob.Place, t) == Pla.Table.size(t) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, _, _, +lo, +hi}:
      -t1 = Nat.add(Sc.Trie.count(Ob.Place, lo), Sc.Trie.count(Ob.Place, hi))
      %table.same(lo) : {1n+t1 == 1n+Nat.add(_, Pla.Table.size(hi)) : Nat}
      %table.same(hi) : {1n+t1 == 1n+Nat.add(Sc.Trie.count(Ob.Place, lo), _) : Nat}
      {==}

def labs.is(+o: Ob.Obj) -> {Sc.count.labels(o) == Fo.Weight.labs(Pla.Obj.weight(o)) : Nat}:
  %Equal.sym(Nat, Fo.Weight.labs(Pla.Obj.weight(o)), Pla.Table.size(Lk.Obj.labels(o)), Fo.labs.table(o)) : {Sc.count.labels(o) == _ : Nat}
  table.same(Lk.Obj.labels(o))

def put.len(fs: List<&2, Nt.Fun>) -> {List.length(&2, Em.Body, Oj.Funs.put(fs)) == List.length(&2, Nt.Fun, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %put.len(rest) : {1n+List.length(&2, Em.Body, Oj.Funs.put(rest)) == 1n+_ : Nat}
      {==}

def count.is(+fs: List<&2, Nt.Fun>) -> {Lk.Obj.count(Ob.Obj.of(fs)) == Fo.Weight.funs(Pla.Obj.weight(Ob.Obj.of(fs))) : Nat}:
  -t1 = List.length(&2, Nt.Fun, fs)
  %Equal.sym(Nat, Fo.Weight.funs(Pla.Obj.weight(Ob.Obj.of(fs))), t1, Fo.funs(fs)) : {Lk.Obj.count(Ob.Obj.of(fs)) == _ : Nat}
  (+e = {Ob.Obj.empty() : Ob.Obj}; +ps = Oj.Funs.put(fs); -t2 = List.length(&2, Ob.Body, Oj.Obj.bs(Oj.adds(ps, e))); Equal.trans(Nat, Lk.Obj.count(Ob.Obj.of(fs)), List.length(&2, Ob.Body, Oj.Obj.bs(Ob.Obj.of(fs))), t1, {\{Ob.Obj: _ => _ => _ => _ => {==}; \{}} : @o2: Ob.Obj -> {Lk.Obj.count(o2) == List.length(&2, Ob.Body, Oj.Obj.bs(o2)) : Nat}}(Ob.Obj.of(fs)), (%Equal.sym(Ob.Obj, Ob.Obj.funs(fs, e), Oj.adds(ps, e), Oj.funs(fs, e)) : {List.length(&2, Ob.Body, Oj.Obj.bs(_)) == t1 : Nat}; (%put.len(fs) : {t2 == _ : Nat}; %K.add.zero(List.length(&2, Em.Body, ps)) : {t2 == _ : Nat}; So.adds.count(ps, e)))))

def few.to(a: Pl.Weight, b: Pl.Weight, c: Pl.Weight, +n: Nat, +h: K.Yes(Pl.Weight.is_few(Pl.Weight.add(a, Pl.Weight.add(b, c)), n))) ->
  K.P2(K.Yes(Nat.is_le(Nat.mul(2n, Nat.add(Fo.Weight.funs(a), Nat.add(Fo.Weight.funs(b), Fo.Weight.funs(c)))), n)), K.Yes(Nat.is_le(Nat.mul(4n, Nat.add(Fo.Weight.labs(a), Nat.add(Fo.Weight.labs(b), Fo.Weight.labs(c)))), n))):
  match a b c:
    case Pl.Weight{+f1, _, +l1} Pl.Weight{+f2, _, +l2} Pl.Weight{+f3, _, +l3}:
      -t1 = Nat.is_le(Nat.mul(4n, Nat.add(l1, Nat.add(l2, l3))), n)
      (K.and.l(Nat.is_le(Nat.mul(2n, Nat.add(f1, Nat.add(f2, f3))), n), t1, h), K.and.r(Nat.is_le(Nat.mul(2n, Nat.add(f1, Nat.add(f2, f3))), n), t1, h))

def Weigh(+all: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +v: Bk.Term) -> Pl.Weight:
  Pla.Obj.weight(Wa.Obj(all, s, Cf.core(k, v)))

def Yes.labs(-all: List<&2, Bk.Def>, -k: Wa.Key(), -v: Bk.Term) -> Data:
  K.Yes(Nat.is_le(Nat.mul(4n, Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Sd.Name.len(k), v)))


def Yes.funs(-all: List<&2, Bk.Def>, -k: Wa.Key(), -v: Bk.Term) -> Data:
  K.Yes(Nat.is_le(Nat.mul(2n, Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Sd.Name.len(k), v)))


def Both(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Data:
  K.P2(Yes.funs(all, k, v),
    Yes.labs(all, k, v))

def both(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Both(all, k, v):
  +t4 = Nv.Sigs.of(all)
  +t3: Nt.Side = Nt.Side.value{}
  +t2 = Wa.Tab(Nt.Side.tree{}, all, k, v)
  +t1 = Wa.Tab(Nt.Side.call{}, all, k, v)
  +fd = Bw.Book.found(all)
  +cd = Wp.Def.with(fd, Cf.code.of(all, k, v))
  +args = Pl.Def.args(Cf.core(k, v))
  few.to(Weigh(all, Nt.Side.call{}, k, v), Weigh(all, t3, k, v), Weigh(all, Nt.Side.tree{}, k, v), Least(Sd.Name.len(k), v),
    Fe.funs.few(Wp.Blocks(fd, Nt.Side.call{}, t4, t1, Cf.core(k, v)), Wp.Blocks(fd, t3, t4, Wa.Tab(t3, all, k, v), Cf.core(k, v)), Wp.Blocks(fd, Nt.Side.tree{}, t4, t2, Cf.core(k, v)), Least(Sd.Name.len(k), v),
      Pe.side(Nt.Side.call{}, t1, args, cd), Pe.side(t3, Wa.Tab(t3, all, k, v), args, cd), Pe.side(Nt.Side.tree{}, t2, args, cd),
      Who.few.any(fd, Nv.Term.is_fun(v), Nv.Term.arity(v), t4, t1, t2, k, v, Least(Sd.Name.len(k), v), L.le([Pg.Form.size.term(v), Sd.Name.len(k)], Nil{}, L.P{L.C{21n}, L.V{0n}}, L.P{L.C{15n}, L.P{L.P{L.M{72n, L.V{1n}}, L.P{L.C{3n}, L.V{0n}}}, L.C{3n}}}, {==}))))

# A book
# ------

def load.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> K.Yes(Nat.is_le(Wa.Defs(~Load, all, ds), Nat.mul(64n, Pg.Form.size.defs(ds)))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +t2 = Wa.Tab(Nt.Side.tree{}, all, k, v)
      +t1 = Wa.Tab(Nt.Side.call{}, all, k, v)
      L.le([Wa.Three(~Load, all, Cf.core(k, v)), Sd.Name.len(k), Pg.Form.size.term(v), Wa.Defs(~Load, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [L.F{L.V{0n}, L.M{64n, L.P{L.C{15n}, L.P{L.P{L.M{72n, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}, L.C{3n}}}}}, L.F{L.V{3n}, L.M{64n, L.V{4n}}}, L.W{64n, L.C{3n}, L.V{5n}}], L.P{L.V{0n}, L.V{3n}}, L.M{64n, L.P{L.C{5n}, L.P{L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.P{L.C{3n}, L.M{72n, L.V{1n}}}, L.P{L.V{5n}, L.V{2n}}}}}, L.V{4n}}}}, ((+fd = Bw.Book.found(all); +cd = Wp.Def.with(fd, Cf.code.of(all, k, v)); +args = Pl.Def.args(Cf.core(k, v)); Wd.funs.load(Wp.Blocks(fd, Nt.Side.call{}, Nv.Sigs.of(all), t1, Cf.core(k, v)), Wp.Blocks(fd, Nt.Side.value{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.value{}, all, k, v), Cf.core(k, v)), Wp.Blocks(fd, Nt.Side.tree{}, Nv.Sigs.of(all), t2, Cf.core(k, v)), Nat.mul(64n, Least(Sd.Name.len(k), v)), Pe.side(Nt.Side.call{}, t1, args, cd), Pe.side(Nt.Side.value{}, Wa.Tab(Nt.Side.value{}, all, k, v), args, cd), Pe.side(Nt.Side.tree{}, t2, args, cd), Who.total.le(fd, Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(all), t1, t2, k, Bk.Term.Efq{}, v))), (load.all(rest, all), (Te.size.three(T), {==}))))

def funs.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> K.Yes(Nat.is_le(Nat.mul(2n, Wa.Defs(~Funs, all, ds)), Pg.Form.size.defs(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      L.le([Wa.Three(~Funs, all, Cf.core(k, v)), Sd.Name.len(k), Pg.Form.size.term(v), Wa.Defs(~Funs, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [L.F{L.M{2n, L.V{0n}}, L.P{L.C{15n}, L.P{L.P{L.M{72n, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}, L.C{3n}}}}, L.F{L.M{2n, L.V{3n}}, L.V{4n}}, L.F{L.C{3n}, L.V{5n}}], L.M{2n, L.P{L.V{0n}, L.V{3n}}}, L.P{L.C{5n}, L.P{L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.P{L.C{3n}, L.M{72n, L.V{1n}}}, L.P{L.V{5n}, L.V{2n}}}}}, L.V{4n}}}, (L.le([Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v)), Least(Sd.Name.len(k), v), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v)))], [L.F{L.M{2n, L.p.V()}, L.V{3n}}, L.W{2n, L.V{4n}, L.V{0n}}, L.W{2n, L.V{5n}, L.V{1n}}, L.W{2n, L.V{6n}, L.V{2n}}], L.M{2n, L.p.V5()}, L.V{3n}, (K.p2.fst(Yes.funs(all, k, v), Yes.labs(all, k, v), both(all, k, v)), (L.eq.le(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), count.is(Sl.Home.funs(Wa.Blocks(all, Nt.Side.call{}, Cf.core(k, v))))), (L.eq.le(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), count.is(Sl.Home.funs(Wa.Blocks(all, Nt.Side.value{}, Cf.core(k, v))))), (L.eq.le(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v)), count.is(Sl.Home.funs(Wa.Blocks(all, Nt.Side.tree{}, Cf.core(k, v))))), {==}))))), (funs.all(rest, all), (Te.size.three(T), {==}))))

def labs.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> K.Yes(Nat.is_le(Nat.mul(4n, Wa.Defs(~Labs, all, ds)), Pg.Form.size.defs(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +t3 = Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v))
      +t2 = Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))
      +t1 = Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))
      L.le([Wa.Three(~Labs, all, Cf.core(k, v)), Sd.Name.len(k), Pg.Form.size.term(v), Wa.Defs(~Labs, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [L.F{L.M{4n, L.V{0n}}, L.P{L.C{15n}, L.P{L.P{L.M{72n, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}, L.C{3n}}}}, L.F{L.M{4n, L.V{3n}}, L.V{4n}}, L.F{L.C{3n}, L.V{5n}}], L.M{4n, L.P{L.V{0n}, L.V{3n}}}, L.P{L.C{5n}, L.P{L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.P{L.C{3n}, L.M{72n, L.V{1n}}}, L.P{L.V{5n}, L.V{2n}}}}}, L.V{4n}}}, (L.le([Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v)), Least(Sd.Name.len(k), v), Labs(Cf.core(k, v), t2), Labs(Cf.core(k, v), t1), Labs(Cf.core(k, v), t3)], [L.F{L.M{4n, L.p.V()}, L.V{3n}}, L.W{4n, L.V{4n}, L.V{0n}}, L.W{4n, L.V{5n}, L.V{1n}}, L.W{4n, L.V{6n}, L.V{2n}}], L.M{4n, L.p.V5()}, L.V{3n}, (K.p2.snd(Yes.funs(all, k, v), Yes.labs(all, k, v), both(all, k, v)), (L.eq.le(Labs(Cf.core(k, v), t2), Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), labs.is(t2)), (L.eq.le(Labs(Cf.core(k, v), t1), Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), labs.is(t1)), (L.eq.le(Labs(Cf.core(k, v), t3), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v)), labs.is(t3)), {==}))))), (labs.all(rest, all), (Te.size.three(T), {==}))))

def long.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> K.Yes(Nat.is_le(Wa.Defs(~Long, all, ds), Nat.mul(2n, Pg.Form.size.defs(ds)))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      L.le([Wa.Three(~Long, all, Cf.core(k, v)), Sd.Name.len(k), Pg.Form.size.term(v), Wa.Defs(~Long, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [L.F{L.V{0n}, L.M{2n, L.P{L.C{15n}, L.P{L.P{L.M{72n, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}, L.C{3n}}}}}, L.F{L.V{3n}, L.M{2n, L.V{4n}}}, L.W{2n, L.C{3n}, L.V{5n}}], L.P{L.V{0n}, L.V{3n}}, L.M{2n, L.P{L.C{5n}, L.P{L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.P{L.C{3n}, L.M{72n, L.V{1n}}}, L.P{L.V{5n}, L.V{2n}}}}}, L.V{4n}}}}, (L.le([Sd.Name.len(k), Pg.Form.size.term(v)], Nil{}, L.P{L.P{L.C{12n}, L.V{0n}}, L.P{L.P{L.C{12n}, L.V{0n}}, L.P{L.C{12n}, L.V{0n}}}}, L.M{2n, L.P{L.C{15n}, L.P{L.P{L.M{72n, L.V{0n}}, L.P{L.C{3n}, L.V{1n}}}, L.C{3n}}}}, {==}), (long.all(rest, all), (Te.size.three(T), {==}))))
