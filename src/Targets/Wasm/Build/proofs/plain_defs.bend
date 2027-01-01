# Build: what the plain objects of a book take
# ============================================
#
# Four sums over the three sides of each def: the bytes of the functions (m + 7 for each one),
# how many there are, how many labels they name, and the names of the homes. Each one is
# bounded by the nodes of the book in its data form (../../Flat/proofs/spec.bend).

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/few.bend as Fe
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ../../../../Compiler/Flat/proofs/few_sums.bend as Fs
import ../../Flat/proofs/few_object.bend as Fo
import ../../../../Compiler/Flat/proofs/weight_term.bend as Te
import ../../Flat/proofs/weight_def.bend as Wd
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Wp
import ../../../../Compiler/Drive/proofs/call_defs.bend as Cf
import ../../Link/impl.bend as Lk
import ../../Link/proofs/object.bend as Oj
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/proofs/whole.bend as Bw
import ./status_code.bend as Sc
import ./status_objs.bend as So
import ./plain_walk.bend as Wa
import ../../Flat/proofs/plain.bend as Pla
import ../../Flat/proofs/whole_plain.bend as Who
import ../../../../Shared/proofs/nums.bend as Nu

# Measures
# --------

def Load(d: Bk.Def, o: Ob.Obj) -> Nat:
  Pla.Obj.load(o)

def Funs(d: Bk.Def, o: Ob.Obj) -> Nat:
  Lk.Obj.count(o)

def Labs(d: Bk.Def, o: Ob.Obj) -> Nat:
  Sc.Trie.count(Ob.Place, Lk.Obj.labels(o))

# what a home adds to the names (plain_names.bend)
def Long(d: Bk.Def, o: Ob.Obj) -> Nat:
  12n+List.length(&2, Word(8n), Bd.Def.name(d))

# One def
# -------

# the nodes of the def k with the body v, without its type
def Least(+l: Nat, +v: Bk.Term) -> Nat:
  Nat.add(15n, Nat.add(Nat.add(Nat.mul(Nu.n72(), l), Nat.add(3n, Pg.Form.size.term(v))), 3n))

def Len(+k: Wa.Key()) -> Nat:
  List.length(&2, Word(8n), k)

def load(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> {Nat.is_le(Wa.Three(~Load, all, Cf.core(k, v)), Nat.mul(Nu.n64(), Least(Len(k), v))) == True{} : Bool}:
  +fd = Bw.Book.found(all)
  +cd = Wp.Def.with(fd, Nv.Def.code(Nv.Sigs.of(all), Cf.core(k, v)))
  +args = Pl.Def.args(Cf.core(k, v))
  Wd.funs.load(Wp.Blocks(fd, Nt.Side.call{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Cf.core(k, v)), Wp.Blocks(fd, Nt.Side.value{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.value{}, all, k, v), Cf.core(k, v)), Wp.Blocks(fd, Nt.Side.tree{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.tree{}, all, k, v), Cf.core(k, v)), Nat.mul(Nu.n64(), Least(Len(k), v)),
    Pe.side(~Tune.limits(), Nt.Side.call{}, Wa.Tab(Nt.Side.call{}, all, k, v), args, cd), Pe.side(~Tune.limits(), Nt.Side.value{}, Wa.Tab(Nt.Side.value{}, all, k, v), args, cd), Pe.side(~Tune.limits(), Nt.Side.tree{}, Wa.Tab(Nt.Side.tree{}, all, k, v), args, cd),
    Who.total.le(fd, Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Wa.Tab(Nt.Side.tree{}, all, k, v), k, Bk.Term.Efq{}, v))

def table.same(t: Nm.Trie<Ob.Place>) -> {Sc.Trie.count(Ob.Place, t) == Pla.Table.size(t) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, _, _, +lo, +hi}:
      %table.same(lo) : {1n+Nat.add(Sc.Trie.count(Ob.Place, lo), Sc.Trie.count(Ob.Place, hi)) == 1n+Nat.add(_, Pla.Table.size(hi)) : Nat}
      %table.same(hi) : {1n+Nat.add(Sc.Trie.count(Ob.Place, lo), Sc.Trie.count(Ob.Place, hi)) == 1n+Nat.add(Sc.Trie.count(Ob.Place, lo), _) : Nat}
      {==}

def labs.is(+o: Ob.Obj) -> {Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)) == Fo.Weight.labs(Pla.Obj.weight(o)) : Nat}:
  Equal.trans(Nat, Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Pla.Table.size(Lk.Obj.labels(o)), Fo.Weight.labs(Pla.Obj.weight(o)), table.same(Lk.Obj.labels(o)), Equal.sym(Nat, Fo.Weight.labs(Pla.Obj.weight(o)), Pla.Table.size(Lk.Obj.labels(o)), Fo.labs.table(o)))

def put.len(fs: List<&2, Nt.Fun>) -> {List.length(&2, Em.Body, Oj.Funs.put(fs)) == List.length(&2, Nt.Fun, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Em.Body, Oj.Funs.put(rest)), List.length(&2, Nt.Fun, rest), put.len(rest))

def count.bs(o: Ob.Obj) -> {Lk.Obj.count(o) == List.length(&2, Ob.Body, Oj.Obj.bs(o)) : Nat}:
  match o:
    case Ob.Obj{_, _, _, _}:
      {==}

def count.of(+fs: List<&2, Nt.Fun>) -> {Lk.Obj.count(Ob.Obj.of(fs)) == List.length(&2, Nt.Fun, fs) : Nat}:
  +e = {Ob.Obj.empty() : Ob.Obj}
  +ps = Oj.Funs.put(fs)
  Equal.trans(Nat, Lk.Obj.count(Ob.Obj.of(fs)), List.length(&2, Ob.Body, Oj.Obj.bs(Ob.Obj.of(fs))), List.length(&2, Nt.Fun, fs), count.bs(Ob.Obj.of(fs)),
    (%Equal.sym(Ob.Obj, Ob.Obj.funs(fs, e), Oj.adds(ps, e), Oj.funs(fs, e)) : {List.length(&2, Ob.Body, Oj.Obj.bs(_)) == List.length(&2, Nt.Fun, fs) : Nat};
      Equal.trans(Nat, List.length(&2, Ob.Body, Oj.Obj.bs(Oj.adds(ps, e))), Nat.add(List.length(&2, Em.Body, ps), 0n), List.length(&2, Nt.Fun, fs), So.adds.count(ps, e),
        Equal.trans(Nat, Nat.add(List.length(&2, Em.Body, ps), 0n), List.length(&2, Em.Body, ps), List.length(&2, Nt.Fun, fs), K.add.zero(List.length(&2, Em.Body, ps)), put.len(fs)))))

def count.is(+fs: List<&2, Nt.Fun>) -> {Lk.Obj.count(Ob.Obj.of(fs)) == Fo.Weight.funs(Pla.Obj.weight(Ob.Obj.of(fs))) : Nat}:
  Equal.trans(Nat, Lk.Obj.count(Ob.Obj.of(fs)), List.length(&2, Nt.Fun, fs), Fo.Weight.funs(Pla.Obj.weight(Ob.Obj.of(fs))), count.of(fs), Equal.sym(Nat, Fo.Weight.funs(Pla.Obj.weight(Ob.Obj.of(fs))), List.length(&2, Nt.Fun, fs), Fo.funs(fs)))

def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.is_le(a, b) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  K.le.refl(a)

def few.to(a: Pl.Weight, b: Pl.Weight, c: Pl.Weight, +n: Nat, +h: {Pl.Weight.is_few(Pl.Weight.add(a, Pl.Weight.add(b, c)), n) == True{} : Bool}) ->
  K.P2({Nat.is_le(Nat.mul(2n, Nat.add(Fo.Weight.funs(a), Nat.add(Fo.Weight.funs(b), Fo.Weight.funs(c)))), n) == True{} : Bool}, {Nat.is_le(Nat.mul(4n, Nat.add(Fo.Weight.labs(a), Nat.add(Fo.Weight.labs(b), Fo.Weight.labs(c)))), n) == True{} : Bool}):
  match a b c:
    case Pl.Weight{+f1, _, +l1} Pl.Weight{+f2, _, +l2} Pl.Weight{+f3, _, +l3}:
      (K.and.l(Nat.is_le(Nat.mul(2n, Nat.add(f1, Nat.add(f2, f3))), n), Nat.is_le(Nat.mul(4n, Nat.add(l1, Nat.add(l2, l3))), n), h), K.and.r(Nat.is_le(Nat.mul(2n, Nat.add(f1, Nat.add(f2, f3))), n), Nat.is_le(Nat.mul(4n, Nat.add(l1, Nat.add(l2, l3))), n), h))

def Weigh(+all: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +v: Bk.Term) -> Pl.Weight:
  Pla.Obj.weight(Wa.Obj(all, s, Cf.core(k, v)))

def Both(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Data:
  K.P2({Nat.is_le(Nat.mul(2n, Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)) == True{} : Bool},
    {Nat.is_le(Nat.mul(4n, Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)) == True{} : Bool})

def both(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Both(all, k, v):
  +fd = Bw.Book.found(all)
  +cd = Wp.Def.with(fd, Nv.Def.code(Nv.Sigs.of(all), Cf.core(k, v)))
  +args = Pl.Def.args(Cf.core(k, v))
  few.to(Weigh(all, Nt.Side.call{}, k, v), Weigh(all, Nt.Side.value{}, k, v), Weigh(all, Nt.Side.tree{}, k, v), Least(Len(k), v),
    Fe.funs.few(Wp.Blocks(fd, Nt.Side.call{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Cf.core(k, v)), Wp.Blocks(fd, Nt.Side.value{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.value{}, all, k, v), Cf.core(k, v)), Wp.Blocks(fd, Nt.Side.tree{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.tree{}, all, k, v), Cf.core(k, v)), Least(Len(k), v),
      Pe.side(~Tune.limits(), Nt.Side.call{}, Wa.Tab(Nt.Side.call{}, all, k, v), args, cd), Pe.side(~Tune.limits(), Nt.Side.value{}, Wa.Tab(Nt.Side.value{}, all, k, v), args, cd), Pe.side(~Tune.limits(), Nt.Side.tree{}, Wa.Tab(Nt.Side.tree{}, all, k, v), args, cd),
      Who.few.any(fd, Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Wa.Tab(Nt.Side.tree{}, all, k, v), k, v, Least(Len(k), v), Li.lin([Pg.Form.size.term(v), Len(k)], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n21()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Li.Ex.k{3n}}}, {==}, {==}))))

def funs(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> {Nat.is_le(Nat.mul(2n, Wa.Three(~Funs, all, Cf.core(k, v))), Least(Len(k), v)) == True{} : Bool}:
  Li.lin([Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v)), Least(Len(k), v), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v)))], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{6n}, Li.Ex.v{2n}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Ex.v{3n}, {==}, (K.p2.fst({Nat.is_le(Nat.mul(2n, Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)) == True{} : Bool}, {Nat.is_le(Nat.mul(4n, Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)) == True{} : Bool}, both(all, k, v)), (le.eq(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), count.is(Sl.Home.funs(~Tune.limits(), Wa.Blocks(all, Nt.Side.call{}, Cf.core(k, v))))), (le.eq(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), count.is(Sl.Home.funs(~Tune.limits(), Wa.Blocks(all, Nt.Side.value{}, Cf.core(k, v))))), (le.eq(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v)), count.is(Sl.Home.funs(~Tune.limits(), Wa.Blocks(all, Nt.Side.tree{}, Cf.core(k, v))))), {==})))))

def labs(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> {Nat.is_le(Nat.mul(4n, Wa.Three(~Labs, all, Cf.core(k, v))), Least(Len(k), v)) == True{} : Bool}:
  Li.lin([Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v)), Least(Len(k), v), Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v)))], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Hy{4n, Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Hy{4n, Li.Ex.v{5n}, Li.Ex.v{1n}}, Li.Hy{4n, Li.Ex.v{6n}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Ex.v{3n}, {==}, (K.p2.snd({Nat.is_le(Nat.mul(2n, Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)) == True{} : Bool}, {Nat.is_le(Nat.mul(4n, Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)) == True{} : Bool}, both(all, k, v)), (le.eq(Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), labs.is(Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v)))), (le.eq(Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), labs.is(Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v)))), (le.eq(Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v))), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v)), labs.is(Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v)))), {==})))))

def long(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> {Nat.is_le(Wa.Three(~Long, all, Cf.core(k, v)), Nat.mul(2n, Least(Len(k), v))) == True{} : Bool}:
  Li.lin([Len(k), Pg.Form.size.term(v)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{0n}}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n72(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}, {==}, {==})

# A book
# ------

def load.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> {Nat.is_le(Wa.Defs(~Load, all, ds), Nat.mul(Nu.n64(), Pg.Form.size.defs(ds))) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Li.lin([Wa.Three(~Load, all, Cf.core(k, v)), Len(k), Pg.Form.size.term(v), Wa.Defs(~Load, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n64(), Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.mul{Nu.n64(), Li.Ex.v{4n}}}, Li.Hy{Nu.n64(), Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.mul{Nu.n64(), Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{4n}}}}, {==}, (load(all, k, v), (load.all(rest, all), (Te.size.three(T), {==}))))

def funs.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> {Nat.is_le(Nat.mul(2n, Wa.Defs(~Funs, all, ds)), Pg.Form.size.defs(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Li.lin([Wa.Three(~Funs, all, Cf.core(k, v)), Len(k), Pg.Form.size.term(v), Wa.Defs(~Funs, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{4n}}}, {==}, (funs(all, k, v), (funs.all(rest, all), (Te.size.three(T), {==}))))

def labs.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> {Nat.is_le(Nat.mul(4n, Wa.Defs(~Labs, all, ds)), Pg.Form.size.defs(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Li.lin([Wa.Three(~Labs, all, Cf.core(k, v)), Len(k), Pg.Form.size.term(v), Wa.Defs(~Labs, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{4n}}}, {==}, (labs(all, k, v), (labs.all(rest, all), (Te.size.three(T), {==}))))

def long.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> {Nat.is_le(Wa.Defs(~Long, all, ds), Nat.mul(2n, Pg.Form.size.defs(ds))) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Li.lin([Wa.Three(~Long, all, Cf.core(k, v)), Len(k), Pg.Form.size.term(v), Wa.Defs(~Long, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Hy{2n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{4n}}}}, {==}, (long(all, k, v), (long.all(rest, all), (Te.size.three(T), {==}))))
