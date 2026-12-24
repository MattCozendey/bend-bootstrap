# Build: what the plain objects of a book take
# ============================================
#
# Four sums over the three sides of each def: the bytes of the functions (m + 7 for each one),
# how many there are, how many labels they name, and the names of the homes. Each one is
# bounded by the nodes of the book in its data form (../../Flat/proofs/spec.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/few.bend as Fe
import ../../Flat/proofs/plain_each.bend as Pe
import ../../Flat/proofs/few_sums.bend as Fs
import ../../Flat/proofs/few_object.bend as Fo
import ../../Flat/proofs/weight_term.bend as Te
import ../../Flat/proofs/weight_def.bend as Wd
import ../../Drive/proofs/call_defs.bend as Cf
import ../../Link/impl.bend as Lk
import ../../Link/proofs/object.bend as Oj
import ../impl.bend as Bd
import ./status_code.bend as Sc
import ./status_objs.bend as So
import ./plain_walk.bend as Wa

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Measures
# --------

def Load(d: Bk.Def, o: Ob.Obj) -> Nat:
  Pl.Obj.load(o)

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
  Nat.add(15n, Nat.add(Nat.add(Nat.mul(72n, l), Nat.add(3n, Pg.Form.size.term(v))), 3n))

def Len(+k: Wa.Key()) -> Nat:
  List.length(&2, Word(8n), k)

def load(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Le(Wa.Three(~Load, all, Cf.core(k, v)), Nat.mul(128n, Nat.mul(64n, Least(Len(k), v)))):
  Wd.funs.load(Pl.Plain.blocks(Nt.Side.call{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Cf.core(k, v)), Pl.Plain.blocks(Nt.Side.value{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.value{}, all, k, v), Cf.core(k, v)), Pl.Plain.blocks(Nt.Side.tree{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.tree{}, all, k, v), Cf.core(k, v)), Nat.mul(64n, Least(Len(k), v)),
    Pe.plain(Nt.Side.call{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Cf.core(k, v)), Pe.plain(Nt.Side.value{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.value{}, all, k, v), Cf.core(k, v)), Pe.plain(Nt.Side.tree{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.tree{}, all, k, v), Cf.core(k, v)),
    Wd.total.le(Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Wa.Tab(Nt.Side.tree{}, all, k, v), k, Bk.Term.Efq{}, v))

def table.same(t: Nm.Trie<Ob.Place>) -> {Sc.Trie.count(Ob.Place, t) == Pl.Table.size(t) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, _, _, +lo, +hi}:
      %table.same(lo) : {1n+Nat.add(Sc.Trie.count(Ob.Place, lo), Sc.Trie.count(Ob.Place, hi)) == 1n+Nat.add(_, Pl.Table.size(hi)) : Nat}
      %table.same(hi) : {1n+Nat.add(Sc.Trie.count(Ob.Place, lo), Sc.Trie.count(Ob.Place, hi)) == 1n+Nat.add(Sc.Trie.count(Ob.Place, lo), _) : Nat}
      {==}

def labs.is(+o: Ob.Obj) -> {Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)) == Fo.Weight.labs(Pl.Obj.weight(o)) : Nat}:
  Equal.trans(Nat, Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Pl.Table.size(Lk.Obj.labels(o)), Fo.Weight.labs(Pl.Obj.weight(o)), table.same(Lk.Obj.labels(o)), Equal.sym(Nat, Fo.Weight.labs(Pl.Obj.weight(o)), Pl.Table.size(Lk.Obj.labels(o)), Fo.labs.table(o)))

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

def count.is(+fs: List<&2, Nt.Fun>) -> {Lk.Obj.count(Ob.Obj.of(fs)) == Fo.Weight.funs(Pl.Obj.weight(Ob.Obj.of(fs))) : Nat}:
  Equal.trans(Nat, Lk.Obj.count(Ob.Obj.of(fs)), List.length(&2, Nt.Fun, fs), Fo.Weight.funs(Pl.Obj.weight(Ob.Obj.of(fs))), count.of(fs), Equal.sym(Nat, Fo.Weight.funs(Pl.Obj.weight(Ob.Obj.of(fs))), List.length(&2, Nt.Fun, fs), Fo.funs(fs)))

def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> Le(a, b):
  %e : Le(a, _)
  K.le.refl(a)

def few.to(a: Pl.Weight, b: Pl.Weight, c: Pl.Weight, +n: Nat, +h: {Pl.Weight.is_few(Pl.Weight.add(a, Pl.Weight.add(b, c)), n) == True{} : Bool}) ->
  K.P2(Le(Nat.mul(2n, Nat.add(Fo.Weight.funs(a), Nat.add(Fo.Weight.funs(b), Fo.Weight.funs(c)))), n), Le(Nat.mul(4n, Nat.add(Fo.Weight.labs(a), Nat.add(Fo.Weight.labs(b), Fo.Weight.labs(c)))), n)):
  match a b c:
    case Pl.Weight{+f1, _, +l1} Pl.Weight{+f2, _, +l2} Pl.Weight{+f3, _, +l3}:
      (K.and.l(Nat.is_le(Nat.mul(2n, Nat.add(f1, Nat.add(f2, f3))), n), Nat.is_le(Nat.mul(4n, Nat.add(l1, Nat.add(l2, l3))), n), h), K.and.r(Nat.is_le(Nat.mul(2n, Nat.add(f1, Nat.add(f2, f3))), n), Nat.is_le(Nat.mul(4n, Nat.add(l1, Nat.add(l2, l3))), n), h))

def Weigh(+all: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +v: Bk.Term) -> Pl.Weight:
  Pl.Obj.weight(Wa.Obj(all, s, Cf.core(k, v)))

def Both(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Data:
  K.P2(Le(Nat.mul(2n, Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)),
    Le(Nat.mul(4n, Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)))

def both(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Both(all, k, v):
  few.to(Weigh(all, Nt.Side.call{}, k, v), Weigh(all, Nt.Side.value{}, k, v), Weigh(all, Nt.Side.tree{}, k, v), Least(Len(k), v),
    Fe.funs.few(Pl.Plain.blocks(Nt.Side.call{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Cf.core(k, v)), Pl.Plain.blocks(Nt.Side.value{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.value{}, all, k, v), Cf.core(k, v)), Pl.Plain.blocks(Nt.Side.tree{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.tree{}, all, k, v), Cf.core(k, v)), Least(Len(k), v),
      Pe.plain(Nt.Side.call{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Cf.core(k, v)), Pe.plain(Nt.Side.value{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.value{}, all, k, v), Cf.core(k, v)), Pe.plain(Nt.Side.tree{}, Nv.Sigs.of(all), Wa.Tab(Nt.Side.tree{}, all, k, v), Cf.core(k, v)),
      Fe.any(Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(all), Wa.Tab(Nt.Side.call{}, all, k, v), Wa.Tab(Nt.Side.tree{}, all, k, v), k, v, Least(Len(k), v), Li.lin([Pg.Form.size.term(v), Len(k)], Nil{}, Li.Ex.add{Li.Ex.k{21n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Li.Ex.k{3n}}}, {==}, {==}))))

def funs(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Le(Nat.mul(2n, Wa.Three(~Funs, all, Cf.core(k, v))), Least(Len(k), v)):
  Li.lin([Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v)), Least(Len(k), v), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v)))], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Hy{2n, Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Hy{2n, Li.Ex.v{5n}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{6n}, Li.Ex.v{2n}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Ex.v{3n}, {==}, (K.p2.fst(Le(Nat.mul(2n, Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)), Le(Nat.mul(4n, Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)), both(all, k, v)), (le.eq(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), count.is(Sl.Home.funs(Wa.Blocks(all, Nt.Side.call{}, Cf.core(k, v))))), (le.eq(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), count.is(Sl.Home.funs(Wa.Blocks(all, Nt.Side.value{}, Cf.core(k, v))))), (le.eq(Funs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v))), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v)), count.is(Sl.Home.funs(Wa.Blocks(all, Nt.Side.tree{}, Cf.core(k, v))))), {==})))))

def labs(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Le(Nat.mul(4n, Wa.Three(~Labs, all, Cf.core(k, v))), Least(Len(k), v)):
  Li.lin([Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v)), Least(Len(k), v), Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v)))], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Hy{4n, Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Hy{4n, Li.Ex.v{5n}, Li.Ex.v{1n}}, Li.Hy{4n, Li.Ex.v{6n}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Ex.v{3n}, {==}, (K.p2.snd(Le(Nat.mul(2n, Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.funs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.funs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)), Le(Nat.mul(4n, Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), Nat.add(Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v))))), Least(Len(k), v)), both(all, k, v)), (le.eq(Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v))), Fo.Weight.labs(Weigh(all, Nt.Side.call{}, k, v)), labs.is(Wa.Obj(all, Nt.Side.call{}, Cf.core(k, v)))), (le.eq(Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v))), Fo.Weight.labs(Weigh(all, Nt.Side.value{}, k, v)), labs.is(Wa.Obj(all, Nt.Side.value{}, Cf.core(k, v)))), (le.eq(Labs(Cf.core(k, v), Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v))), Fo.Weight.labs(Weigh(all, Nt.Side.tree{}, k, v)), labs.is(Wa.Obj(all, Nt.Side.tree{}, Cf.core(k, v)))), {==})))))

def long(+all: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Le(Wa.Three(~Long, all, Cf.core(k, v)), Nat.mul(2n, Least(Len(k), v))):
  Li.lin([Len(k), Pg.Form.size.term(v)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{0n}}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}, {==}, {==})

# A book
# ------

def mul.add(k: Nat, +a: Nat, +b: Nat) -> {Nat.add(Nat.mul(k, a), Nat.mul(k, b)) == Nat.mul(k, Nat.add(a, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %mul.add(j, a, b) :
        {Nat.add(Nat.add(a, Nat.mul(j, a)), Nat.add(b, Nat.mul(j, b))) == Nat.add(Nat.add(a, b), _) : Nat}
      +ma = Nat.mul(j, a)
      +mb = Nat.mul(j, b)
      Equal.trans(Nat, Nat.add(Nat.add(a, ma), Nat.add(b, mb)), Nat.add(a, Nat.add(ma, Nat.add(b, mb))), Nat.add(Nat.add(a, b), Nat.add(ma, mb)), K.add.assoc(a, ma, Nat.add(b, mb)),
        Equal.trans(Nat, Nat.add(a, Nat.add(ma, Nat.add(b, mb))), Nat.add(a, Nat.add(b, Nat.add(ma, mb))), Nat.add(Nat.add(a, b), Nat.add(ma, mb)),
          Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(ma, Nat.add(b, mb)), Nat.add(b, Nat.add(ma, mb)),
            Equal.trans(Nat, Nat.add(ma, Nat.add(b, mb)), Nat.add(Nat.add(ma, b), mb), Nat.add(b, Nat.add(ma, mb)), Equal.sym(Nat, Nat.add(Nat.add(ma, b), mb), Nat.add(ma, Nat.add(b, mb)), K.add.assoc(ma, b, mb)),
              Equal.trans(Nat, Nat.add(Nat.add(ma, b), mb), Nat.add(Nat.add(b, ma), mb), Nat.add(b, Nat.add(ma, mb)), Equal.cong(Nat, Nat, x => Nat.add(x, mb), Nat.add(ma, b), Nat.add(b, ma), K.add.comm(ma, b)), K.add.assoc(b, ma, mb)))),
          Equal.sym(Nat, Nat.add(Nat.add(a, b), Nat.add(ma, mb)), Nat.add(a, Nat.add(b, Nat.add(ma, mb))), K.add.assoc(a, b, Nat.add(ma, mb)))))

def le.two(+a: Nat, +b: Nat, +c: Nat, +d: Nat, ha: Le(a, b), hc: Le(c, d)) -> Le(Nat.add(a, c), Nat.add(b, d)):
  Li.lin([a, b, c, d], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (ha, (hc, {==})))

def mul.mono(k: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      {==}
    case 1n++j:
      le.two(a, b, Nat.mul(j, a), Nat.mul(j, b), h, mul.mono(j, a, b, h))

def load.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> Le(Wa.Defs(~Load, all, ds), Nat.mul(128n, Nat.mul(64n, Pg.Form.size.defs(ds)))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +pub}, +rest}:
      +a = Wa.Three(~Load, all, Cf.core(k, v))
      +b = Nat.mul(64n, Least(Len(k), v))
      +c = Wa.Defs(~Load, all, rest)
      +d = Nat.mul(64n, Pg.Form.size.defs(rest))
      +e = Nat.mul(64n, Pg.Form.size.defs(Con{Bk.Def{k, T, v, pub}, rest}))
      +s1 = le.two(a, Nat.mul(128n, b), c, Nat.mul(128n, d), load(all, k, v), load.all(rest, all))
      +s2 = {(%mul.add(128n, b, d) : Le(Nat.add(a, c), _); s1) : Le(Nat.add(a, c), Nat.mul(128n, Nat.add(b, d)))}
      +s3 = Li.lin([Len(k), Pg.Form.size.term(v), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}}}, Li.Ex.mul{64n, Li.Ex.v{2n}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.v{2n}}}}, {==}, (Te.size.three(T), {==}))
      K.le.trans(Nat.add(a, c), Nat.mul(128n, Nat.add(b, d)), Nat.mul(128n, e), s2, mul.mono(128n, Nat.add(b, d), e, s3))

def funs.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> Le(Nat.mul(2n, Wa.Defs(~Funs, all, ds)), Pg.Form.size.defs(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Li.lin([Wa.Three(~Funs, all, Cf.core(k, v)), Len(k), Pg.Form.size.term(v), Wa.Defs(~Funs, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{4n}}}, {==}, (funs(all, k, v), (funs.all(rest, all), (Te.size.three(T), {==}))))

def labs.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> Le(Nat.mul(4n, Wa.Defs(~Labs, all, ds)), Pg.Form.size.defs(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Li.lin([Wa.Three(~Labs, all, Cf.core(k, v)), Len(k), Pg.Form.size.term(v), Wa.Defs(~Labs, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{4n}}}, {==}, (labs(all, k, v), (labs.all(rest, all), (Te.size.three(T), {==}))))

def long.all(ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>) -> Le(Wa.Defs(~Long, all, ds), Nat.mul(2n, Pg.Form.size.defs(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Li.lin([Wa.Three(~Long, all, Cf.core(k, v)), Len(k), Pg.Form.size.term(v), Wa.Defs(~Long, all, rest), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}}, Li.Ex.k{3n}}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Hy{2n, Li.Ex.k{3n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{4n}}}}, {==}, (long(all, k, v), (long.all(rest, all), (Te.size.three(T), {==}))))

