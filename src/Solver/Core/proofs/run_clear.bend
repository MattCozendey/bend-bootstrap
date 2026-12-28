import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./laws.bend as Lp
import ./part_proof.bend as Pp
import ./solver_closed.bend as Cl
import ./solver_named.bend as Bo
import ./part_piece.bend as Pi
import ./edit_refs.bend as R
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_run.bend as Ru
import ./solver_whole.bend as Wh
import ./part_known.bend as Pk
import ./part_run.bend as Rc
import ./heads_typed.bend as Hd
import ./sealed.bend as Se
import ../shelf.bend as Sh

# What a run with refused defs proves
# ===================================
#
# A sure run of the book bs refused some defs. Names that hold all that their defs name, and of which none was refused,
# are a piece of bs.

def Defs() -> Data:
  List<&2, Bk.Def>

def Whys() -> Data:
  List<&2, V.Why>

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

def yes_no(-G: Type, -b: Bool, y: {b == True{} : Bool}, n: Not(b)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, y), n))

# The defs of the names have a 1
# ------------------------------

def meet_step(b: Bool, +n: R.Name(), +k: R.Name(), -rest: Whys(), +s: Nm.Trie<Bool>, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hs: {Y.Marks.has(k, s) == True{} : Bool}, +m: Not(Bool.or(Y.Marks.has(n, s), V.Whys.meet(rest, s))),
  h: {Bool.or(b, Ru.Whys.has(rest, k)) == True{} : Bool}, go: Not(V.Whys.meet(rest, s)) -> {Ru.Whys.has(rest, k) == True{} : Bool} -> Empty) -> Empty:
  match b:
    case True{}:
      yes_no(Empty, Y.Marks.has(n, s), (%Equal.sym(R.Name(), n, k, Np.name.eq(n, k, eb)) : {Y.Marks.has(_, s) == True{} : Bool}; hs), R.or_l(Y.Marks.has(n, s), V.Whys.meet(rest, s), m))
    case False{}:
      go(R.or_r(Y.Marks.has(n, s), V.Whys.meet(rest, s), m), h)

# no refused def has a name of s
def not_refused(why: Whys(), +k: R.Name(), +s: Nm.Trie<Bool>, +hs: {Y.Marks.has(k, s) == True{} : Bool}, m: Not(V.Whys.meet(why, s)), h: {Ru.Whys.has(why, k) == True{} : Bool}) -> Empty:
  match why:
    case Nil{}:
      K.ff(Empty, h)
    case Con{V.Why{_, +n, _}, +rest}:
      meet_step(Sd.Name.is_eq(n, k), n, k, rest, s, {==}, hs, m, h, m2 => h2 => not_refused(rest, k, s, hs, m2, h2))

def last_one(i: Nat, p: Nat, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, ne: Not(Nat.is_eq(i, p))) -> {Nat.is_lt(i, p) == True{} : Bool}:
  match i p:
    case 0n 0n:
      yes_no({Nat.is_lt(0n, 0n) == True{} : Bool}, True{}, {==}, ne)
    case 0n 1n+q:
      {==}
    case 1n+j 0n:
      K.lt.zero({Nat.is_lt(1n+j, 0n) == True{} : Bool}, j, h)
    case 1n+j 1n+q:
      last_one(j, q, h, ne)

def same_nat(i: Nat, p: Nat, h: {Nat.is_eq(i, p) == True{} : Bool}) -> {i == p : Nat}:
  match i p:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n+j 0n:
      K.ff({1n+j == 0n : Nat}, h)
    case 1n+j 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, j, q, same_nat(j, q, h))

def judged_step(b: Bool, -bs: Defs(), -old: Nm.Trie<Bool>, -why: Whys(), +p: Nat, +i: Nat, eb: {Nat.is_eq(i, p) == b : Bool}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, a: Ru.Judged<bs, old, why, p>, go: {Nat.is_lt(i, p) == True{} : Bool} -> Ru.Judged<bs, old, why, i>) -> Ru.Judged<bs, old, why, i>:
  match b:
    case True{}:
      %Equal.sym(Nat, i, p, same_nat(i, p, eb)) : Ru.Judged<bs, old, why, _>
      a
    case False{}:
      go(last_one(i, p, h, eb))

def judged_at(n: Nat, -bs: Defs(), -old: Nm.Trie<Bool>, -why: Whys(), js: Ru.AllJudged(bs, old, why, n), +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> Ru.Judged<bs, old, why, i>:
  match n js:
    case 0n _:
      K.lt.zero(Ru.Judged<bs, old, why, i>, i, h)
    case 1n++p Sp.And{a, b}:
      judged_step(Nat.is_eq(i, p), bs, old, why, p, i, {==}, h, a, h2 => judged_at(p, bs, old, why, b, i, h2))

def no_def(-d: Bk.Def, h: {None{} == Some{d} : Maybe<&2, Bk.Def>}) -> Empty:
  K.none.some(Bk.Def, Empty, d, h)

def name_of(m: Maybe<&2, Bk.Def>) -> R.Name():
  match m:
    case Some{d}:
      L.Def.name(d)
    case None{}:
      Nil{}

def name_same(-a: Bk.Def, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -bs: Defs(), -i: Nat, ga: {List.get(&2, Bk.Def, bs, i) == Some{a} : Maybe<&2, Bk.Def>}, gd: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> {L.Def.name(a) == k : R.Name()}:
  Equal.cong(Maybe<&2, Bk.Def>, R.Name(), m => name_of(m), Some{a}, Some{Bk.Def{k, T, v, o}}, Equal.trans(Maybe<&2, Bk.Def>, Some{a}, List.get(&2, Bk.Def, bs, i), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, bs, i), Some{a}, ga), gd))

def name_eq(-a: Bk.Def, -d: Bk.Def, h: {Some{a} == Some{d} : Maybe<&2, Bk.Def>}) -> {L.Def.name(d) == L.Def.name(a) : R.Name()}:
  Equal.sym(R.Name(), L.Def.name(a), L.Def.name(d), Equal.cong(Maybe<&2, Bk.Def>, R.Name(), m => name_of(m), Some{a}, Some{d}, h))

# The core accepted the def at the index i of the book ds: in the run of the part ps, or before it
type Fact<-ds: Defs(), -ps: R.Names(), -i: Nat> is Data:
  Fact.one{f: L.Found<D.Defs.keep(ds, ps), Pb.rank(ds, i, ps)>}
  Fact.old{x: Sp.Known<ds, i>}

def Fact.if(b: Bool, -ds: Defs(), -ps: R.Names(), -i: Nat) -> Data:
  match b:
    case True{}:
      Fact<ds, ps, i>
    case False{}:
      Unit

# each def of rest with a name of cs is accepted, where rest begins at the index i
def Facts(-ds: Defs(), -ps: R.Names(), +cs: R.Names(), +i: Nat, rest: Defs()) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      Sp.And<Fact.if(Th.Names.has(cs, k), ds, ps, i), Facts(ds, ps, cs, 1n+i, more)>

def known_true(b: Bool, -ds: Defs(), -j: Nat, e: {b == True{} : Bool}, x: Sp.Known.if(b, ds, j)) -> Sp.Known<ds, j>:
  match b:
    case True{}:
      x
    case False{}:
      K.ff(Sp.Known<ds, j>, e)

def knowns_get(-ds: Defs(), rest: Defs(), +ks: R.Names(), +j: Nat, xs: Sp.KnownsIn(ds, ks, j, rest), i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, at: {List.get(&2, Bk.Def, rest, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  +hk: {Th.Names.has(ks, k) == True{} : Bool}) -> Sp.Known<ds, Nat.add(i, j)>:
  match rest xs i:
    case Nil{} _ _:
      Empty.absurd(Sp.Known<ds, Nat.add(i, j)>, no_def(Bk.Def{k, T, v, o}, at))
    case Con{Bk.Def{+n, +T0, +v0, +o0}, _} Sp.And{x, _} 0n:
      known_true(Th.Names.has(ks, n), ds, j, (%name_eq(Bk.Def{n, T0, v0, o0}, Bk.Def{k, T, v, o}, at) : {Th.Names.has(ks, _) == True{} : Bool}; hk), x)
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +r} Sp.And{_, xs} 1n++p:
      %K.add.succ(p, j) : Sp.Known<ds, _>
      knowns_get(ds, r, ks, 1n+j, xs, p, k, T, v, o, at, hk)

def fact_of(+ds: Defs(), +ps: R.Names(), +old: R.Names(), +why: Whys(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +cs: R.Names(), hk: {Th.Names.has(cs, k) == True{} : Bool},
  +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, +at2: {List.get(&2, Bk.Def, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps)) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  m: Not(V.Whys.meet(why, V.Marks.of(cs))), xs: Sp.KnownsIn(ds, old, 0n, ds), x: Ru.Judged<D.Defs.keep(ds, ps), V.Marks.of(old), why, Pb.rank(ds, i, ps)>) -> Fact<ds, ps, i>:
  match x:
    case Ru.Judged.one{f}:
      Fact.one{f}
    case Ru.Judged.held{+a, get, h}:
      Fact.old{(%K.add.zero(i) : Sp.Known<ds, _>; knowns_get(ds, ds, old, 0n, xs, i, k, T, v, o, at,
        (%name_same(a, k, T, v, o, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps), get, at2) : {Th.Names.has(old, _) == True{} : Bool}; (%Ck.marks(old, L.Def.name(a)) : {_ == True{} : Bool}; h))))}
    case Ru.Judged.no{+a, get, h}:
      Empty.absurd(Fact<ds, ps, i>, not_refused(why, k, V.Marks.of(cs), (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(cs)), Th.Names.has(cs, k), Ck.marks(cs, k)) : {_ == True{} : Bool}; hk), m,
        (%name_same(a, k, T, v, o, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps), get, at2) : {Ru.Whys.has(why, _) == True{} : Bool}; h)))

# what a run of the part ps of the book ds tells, that was not asked for the defs old
def AllJudged(+ds: Defs(), +ps: R.Names(), +old: R.Names(), -why: Whys()) -> Data:
  Ru.AllJudged(D.Defs.keep(ds, ps), V.Marks.of(old), why, List.length(&2, Bk.Def, D.Defs.keep(ds, ps)))

def at_part(+ds: Defs(), +ps: R.Names(), +i: Nat, -d: Bk.Def, kp: {Pb.kept(ds, i, ps) == True{} : Bool}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}) -> {List.get(&2, Bk.Def, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps)) == Some{d} : Maybe<&2, Bk.Def>}:
  %Pk.get_sub(ds, i, ps, kp) : {_ == Some{d} : Maybe<&2, Bk.Def>}
  at

def fact_if(b: Bool, +ds: Defs(), +ps: R.Names(), +old: R.Names(), +why: Whys(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +cs: R.Names(), +eb: {Th.Names.has(cs, k) == b : Bool}, +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  +ek: {Pb.kept(ds, i, ps) == Th.Names.has(ps, k) : Bool}, +hp: {Th.Names.within(cs, ps) == True{} : Bool}, m: Not(V.Whys.meet(why, V.Marks.of(cs))), xs: Sp.KnownsIn(ds, old, 0n, ds), js: AllJudged(ds, ps, old, why)) -> Fact.if(b, ds, ps, i):
  match b:
    case True{}:
      +bs = D.Defs.keep(ds, ps)
      +at2 = at_part(ds, ps, i, Bk.Def{k, T, v, o}, Equal.trans(Bool, Pb.kept(ds, i, ps), Th.Names.has(ps, k), True{}, ek, Pk.within_has(cs, ps, k, hp, eb)), at)
      fact_of(ds, ps, old, why, i, k, T, v, o, cs, eb, at, at2, m, xs, judged_at(List.length(&2, Bk.Def, bs), bs, V.Marks.of(old), why, js, Pb.rank(ds, i, ps), Lp.get_lt(Bk.Def, bs, Pb.rank(ds, i, ps), Bk.Def{k, T, v, o}, at2)))
    case False{}:
      Unit{}

def facts(+ds: Defs(), rest: Defs(), +ps: R.Names(), +old: R.Names(), +i: Nat, +why: Whys(), +cs: R.Names(), +e: {Pa.drop(ds, i) == rest : Defs()}, +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +m: Not(V.Whys.meet(why, V.Marks.of(cs))),
  +xs: Sp.KnownsIn(ds, old, 0n, ds), +js: AllJudged(ds, ps, old, why)) -> Facts(ds, ps, cs, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      Sp.And{fact_if(Th.Names.has(cs, k), ds, ps, old, why, i, k, T, v, o, cs, {==}, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), Pa.kept_drop(ds, i, ps, k, T, v, o, r, e), hp, m, xs, js),
        facts(ds, r, ps, old, 1n+i, why, cs, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hp, m, xs, js)}

# Names that name nothing else are a piece when each of their defs is accepted
# ---------------------------------------------------------------------------

def same_heads(-a: Defs(), +b: Defs(), e: {b == a : Defs()}) -> Hd.Heads(a, b):
  %e : Hd.Heads(_, b)
  Pk.heads_refl(b)

# a run is one of defs as they are in the book
def run_seal(o: Bool, -bs: Defs(), -j: Nat, +T: Defs(), -o2: Bool, eb: {Se.Def.flag(bs, j) == o : Bool}, e2: {o2 == o : Bool}) -> Se.Seal<bs, j, T, T, o2>:
  match o:
    case True{}:
      Se.Seal.opaque{e2}
    case False{}:
      Se.Seal.both{eb, Pk.heads_refl(Se.Sealed(T))}

def fact_known(b: Bool, +ds: Defs(), +ps: R.Names(), +cs: R.Names(), +i: Nat, +ec: {Pb.kept(ds, i, cs) == b : Bool}, +hp: {Th.Names.within(cs, ps) == True{} : Bool}, ek: {b == True{} : Bool} -> {Pb.kept(ds, i, ps) == True{} : Bool}, +hw: Rc.Closed.in(ds, cs), x: Fact.if(b, ds, ps, i)) -> Sp.Known.if(b, ds, i):
  match b x:
    case False{} _:
      Unit{}
    case True{} Fact.old{x}:
      x
    case True{} Fact.one{f}:
      +bs = D.Defs.keep(ds, ps)
      +hs = ek({==})
      Sp.Known{bs, Pb.rank(ds, i, ps), cs, cs, f,
        (%Pk.kept_sub(ds, i, ps, cs, hs) : {_ == True{} : Bool}; ec), ec, Equal.sym(Nat, Pb.rank(ds, i, cs), Pb.rank(bs, Pb.rank(ds, i, ps), cs), Pk.rank_sub(ds, i, ps, cs, hp)),
        same_heads(D.Defs.keep(bs, cs), D.Defs.keep(ds, cs), Pk.keep_sub(ds, ps, cs, hp)),
        (%Pk.keep_sub(ds, ps, cs, hp) : {Sl.Defs.within(_, cs) == True{} : Bool}; hw),
        (%Pk.keep_sub(ds, ps, cs, hp) : Se.Seal<bs, Pb.rank(ds, i, ps), _, D.Defs.keep(ds, cs), Se.Def.flag(ds, i)>;
         run_seal(Se.Def.flag(ds, i), bs, Pb.rank(ds, i, ps), D.Defs.keep(ds, cs), Se.Def.flag(ds, i), Equal.sym(Bool, Se.Def.flag(ds, i), Se.Def.flag(bs, Pb.rank(ds, i, ps)), Pk.flag_sub(ds, i, ps, hs)), {==}))}

def facts_known(+ds: Defs(), rest: Defs(), +ps: R.Names(), +cs: R.Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +hw: Rc.Closed.in(ds, cs), xs: Facts(ds, ps, cs, i, rest)) -> Sp.KnownsIn(ds, cs, i, rest):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{x, xs}:
      +ek = Pa.kept_drop(ds, i, ps, k, T, v, o, r, e)
      Sp.And{fact_known(Th.Names.has(cs, k), ds, ps, cs, i, Pa.kept_drop(ds, i, cs, k, T, v, o, r, e), hp, h => Equal.trans(Bool, Pb.kept(ds, i, ps), Th.Names.has(ps, k), True{}, ek, Pk.within_has(cs, ps, k, hp, h)), hw, x),
        facts_known(ds, r, ps, cs, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hp, hw, xs)}

def facts_piece(+ds: Defs(), +ps: R.Names(), +cs: R.Names(), +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +hw: Rc.Closed.in(ds, cs), xs: Facts(ds, ps, cs, 0n, ds)) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  Pk.piece(ds, cs, hw, facts_known(ds, ds, ps, cs, 0n, Pa.drop_zero(ds), hp, hw, xs))

# They name nothing else
# ----------------------
#
# A def with a 1 names only defs that are there (ns), and the ones that are there are in cs.

def left_or(a: Bool, h: {Bool.or(a, Bool.not(True{})) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, h)

def known_in(+cs: R.Names(), +ns: R.Names(), +k: R.Name(), hn: {Th.Names.has(ns, k) == True{} : Bool}, h: {Cl.Name.is_closed(k, V.Marks.of(cs), V.Names.of(ns)) == True{} : Bool}) -> {Th.Names.has(cs, k) == True{} : Bool}:
  left_or(Th.Names.has(cs, k),
    (%hn : {Bool.or(Th.Names.has(cs, k), Bool.not(_)) == True{} : Bool}
      %Ck.marks(cs, k) : {Bool.or(_, Bool.not(Th.Names.has(ns, k))) == True{} : Bool}
      %Bo.named(ns, k) : {Bool.or(Y.Marks.has(k, V.Marks.of(cs)), Bool.not(_)) == True{} : Bool}
      h))

def both_within(t: Bk.Term, +cs: R.Names(), +ns: R.Names(), +n: R.Within(t, ns), +h: {Cl.Term.closed(t, V.Marks.of(cs), V.Names.of(ns)) == True{} : Bool}) -> R.Within(t, cs):
  match t:
    case Bk.Term.Ref{+k}:
      known_in(cs, ns, k, n, h)
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Sl.Term.within(x, cs), Sl.Term.within(T, cs), both_within(x, cs, ns, K.and.l(Sl.Term.within(x, ns), Sl.Term.within(T, ns), n), K.and.l(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(T, cs, ns, K.and.r(Sl.Term.within(x, ns), Sl.Term.within(T, ns), n), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Let{q, +v, +f}:
      K.and.i(Sl.Term.within(v, cs), Sl.Term.within(f, cs), both_within(v, cs, ns, K.and.l(Sl.Term.within(v, ns), Sl.Term.within(f, ns), n), K.and.l(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(f, cs, ns, K.and.r(Sl.Term.within(v, ns), Sl.Term.within(f, ns), n), K.and.r(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Typ{+g}:
      both_within(g, cs, ns, n, h)
    case Bk.Term.Min{+x, +y}:
      K.and.i(Sl.Term.within(x, cs), Sl.Term.within(y, cs), both_within(x, cs, ns, K.and.l(Sl.Term.within(x, ns), Sl.Term.within(y, ns), n), K.and.l(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(y, cs, ns, K.and.r(Sl.Term.within(x, ns), Sl.Term.within(y, ns), n), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.All{q, +A, +B}:
      K.and.i(Sl.Term.within(A, cs), Sl.Term.within(B, cs), both_within(A, cs, ns, K.and.l(Sl.Term.within(A, ns), Sl.Term.within(B, ns), n), K.and.l(Cl.Term.closed(A, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(B, cs, ns, K.and.r(Sl.Term.within(A, ns), Sl.Term.within(B, ns), n), K.and.r(Cl.Term.closed(A, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Lam{q, +f}:
      both_within(f, cs, ns, n, h)
    case Bk.Term.App{q, +f, +x}:
      K.and.i(Sl.Term.within(f, cs), Sl.Term.within(x, cs), both_within(f, cs, ns, K.and.l(Sl.Term.within(f, ns), Sl.Term.within(x, ns), n), K.and.l(Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(x, cs, ns, K.and.r(Sl.Term.within(f, ns), Sl.Term.within(x, ns), n), K.and.r(Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Sig{q, +A, +B}:
      K.and.i(Sl.Term.within(A, cs), Sl.Term.within(B, cs), both_within(A, cs, ns, K.and.l(Sl.Term.within(A, ns), Sl.Term.within(B, ns), n), K.and.l(Cl.Term.closed(A, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(B, cs, ns, K.and.r(Sl.Term.within(A, ns), Sl.Term.within(B, ns), n), K.and.r(Cl.Term.closed(A, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Tup{q, +x, +y}:
      K.and.i(Sl.Term.within(x, cs), Sl.Term.within(y, cs), both_within(x, cs, ns, K.and.l(Sl.Term.within(x, ns), Sl.Term.within(y, ns), n), K.and.l(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(y, cs, ns, K.and.r(Sl.Term.within(x, ns), Sl.Term.within(y, ns), n), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Prj{+g}:
      both_within(g, cs, ns, n, h)
    case Bk.Term.Mat{k, +g, +m}:
      K.and.i(Sl.Term.within(g, cs), Sl.Term.within(m, cs), both_within(g, cs, ns, K.and.l(Sl.Term.within(g, ns), Sl.Term.within(m, ns), n), K.and.l(Cl.Term.closed(g, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(m, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(m, cs, ns, K.and.r(Sl.Term.within(g, ns), Sl.Term.within(m, ns), n), K.and.r(Cl.Term.closed(g, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(m, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Eql{+x, +y, +T}:
      K.and.i(Bool.and(Sl.Term.within(x, cs), Sl.Term.within(y, cs)), Sl.Term.within(T, cs), K.and.i(Sl.Term.within(x, cs), Sl.Term.within(y, cs), both_within(x, cs, ns, K.and.l(Sl.Term.within(x, ns), Sl.Term.within(y, ns), K.and.l(Bool.and(Sl.Term.within(x, ns), Sl.Term.within(y, ns)), Sl.Term.within(T, ns), n)), K.and.l(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns))), h)), both_within(y, cs, ns, K.and.r(Sl.Term.within(x, ns), Sl.Term.within(y, ns), K.and.l(Bool.and(Sl.Term.within(x, ns), Sl.Term.within(y, ns)), Sl.Term.within(T, ns), n)), K.and.l(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns))), h)))), both_within(T, cs, ns, K.and.r(Bool.and(Sl.Term.within(x, ns), Sl.Term.within(y, ns)), Sl.Term.within(T, ns), n), K.and.r(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns))), h))))
    case Bk.Term.Rwt{+u, +Q, +f}:
      K.and.i(Bool.and(Sl.Term.within(u, cs), Sl.Term.within(Q, cs)), Sl.Term.within(f, cs), K.and.i(Sl.Term.within(u, cs), Sl.Term.within(Q, cs), both_within(u, cs, ns, K.and.l(Sl.Term.within(u, ns), Sl.Term.within(Q, ns), K.and.l(Bool.and(Sl.Term.within(u, ns), Sl.Term.within(Q, ns)), Sl.Term.within(f, ns), n)), K.and.l(Cl.Term.closed(u, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns))), h)), both_within(Q, cs, ns, K.and.r(Sl.Term.within(u, ns), Sl.Term.within(Q, ns), K.and.l(Bool.and(Sl.Term.within(u, ns), Sl.Term.within(Q, ns)), Sl.Term.within(f, ns), n)), K.and.l(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), K.and.r(Cl.Term.closed(u, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns))), h)))), both_within(f, cs, ns, K.and.r(Bool.and(Sl.Term.within(u, ns), Sl.Term.within(Q, ns)), Sl.Term.within(f, ns), n), K.and.r(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), K.and.r(Cl.Term.closed(u, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns))), h))))
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Enu{ks0}:
      {==}
    case Bk.Term.Lab{k0}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def def_of(m: Maybe<&2, Bk.Def>) -> Bk.Def:
  match m:
    case Some{d}:
      d
    case None{}:
      Bk.Def{Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}, False{}}

def def_at(-bs: Defs(), -i: Nat, -a: Bk.Def, -d: Bk.Def, ga: {List.get(&2, Bk.Def, bs, i) == Some{a} : Maybe<&2, Bk.Def>}, gd: {List.get(&2, Bk.Def, bs, i) == Some{d} : Maybe<&2, Bk.Def>}) -> {a == d : Bk.Def}:
  Equal.cong(Maybe<&2, Bk.Def>, Bk.Def, m => def_of(m), Some{a}, Some{d}, Equal.trans(Maybe<&2, Bk.Def>, Some{a}, List.get(&2, Bk.Def, bs, i), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, bs, i), Some{a}, ga), gd))

def good_typed(-bs: Defs(), -i: Nat, d: Bk.Def, g: D.Def.Good(bs, i, d)) -> Th.Def.Typed<bs, d>:
  match d g:
    case Bk.Def{_, _, _, _} Tuple{t, _}:
      t

# a def with a 1 names only defs of the book
def one_within(+bs: Defs(), +ns: R.Names(), +hn: {Th.Names.within(Sl.Defs.names(bs), ns) == True{} : Bool}, +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, at: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  g: L.Good<bs, i>) -> Sp.And<R.Within(T, ns), R.Within(v, ns)>:
  match g:
    case L.Good{+d, ga, g2, _}:
      R.def_within(bs, ns, hn, k, T, v, o, (%def_at(bs, i, d, Bk.Def{k, T, v, o}, ga, at) : Th.Def.Typed<bs, _>; good_typed(bs, i, d, g2)))

def names_in_step(b: Bool, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Defs(), +ns: R.Names(), ih: {Th.Names.within(Sl.Defs.names(a), ns) == True{} : Bool}) -> {Th.Names.within(Sl.Defs.names(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, a)), Con{k, ns}) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.and(Bool.or(_, Th.Names.has(ns, k)), Th.Names.within(Sl.Defs.names(a), Con{k, ns})) == True{} : Bool}
      Pb.within_more(Sl.Defs.names(a), ns, k, ih)
    case False{}:
      Pb.within_more(Sl.Defs.names(a), ns, k, ih)

def names_in(ds: Defs(), +ps: R.Names()) -> {Th.Names.within(Sl.Defs.names(D.Defs.keep(ds, ps)), Sl.Defs.names(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      names_in_step(Th.Names.has(ps, k), k, T, v, o, D.Defs.keep(r, ps), Sl.Defs.names(r), names_in(r, ps))

def same_names(+ds: Defs()) -> {Th.Names.within(Sl.Defs.names(ds), Sl.Defs.names(ds)) == True{} : Bool}:
  Pb.within_self(Sl.Defs.names(ds))

# a def that is accepted names only defs of the book
def fact_within(+ds: Defs(), +ps: R.Names(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, kp: {Pb.kept(ds, i, ps) == True{} : Bool}, x: Fact<ds, ps, i>) ->
  Sp.And<R.Within(T, Sl.Defs.names(ds)), R.Within(v, Sl.Defs.names(ds))>:
  match x:
    case Fact.one{f}:
      +bs = D.Defs.keep(ds, ps)
      one_within(bs, Sl.Defs.names(ds), names_in(ds, ps), Pb.rank(ds, i, ps), k, T, v, o, at_part(ds, ps, i, Bk.Def{k, T, v, o}, kp, at), Lp.Law.Def()(bs, Pb.rank(ds, i, ps), f))
    case Fact.old{x}:
      one_within(ds, Sl.Defs.names(ds), same_names(ds), i, k, T, v, o, at, Pk.known_fact(ds, i, x))

def Rests(-ds: Defs(), +cs: R.Names(), +more: Defs()) -> Data:
  {Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(Sl.Defs.names(ds))) == True{} : Bool}

def rest_within(b: Bool, +ds: Defs(), +ps: R.Names(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +more: Defs(), +cs: R.Names(), at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  kp: {b == True{} : Bool} -> {Pb.kept(ds, i, ps) == True{} : Bool}, f: Fact.if(b, ds, ps, i), +h: Rests(ds, cs, D.Defs.keep.if(b, Bk.Def{k, T, v, o}, more)),
  go: Rests(ds, cs, more) -> {Sl.Defs.within(more, cs) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, more), cs) == True{} : Bool}:
  match b:
    case True{}:
      +ns = Sl.Defs.names(ds)
      +l = K.and.r(Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns))), h)
      +x = fact_within(ds, ps, i, k, T, v, o, at, kp({==}), f)
      Pi.three(Sl.Term.within(T, cs), Sl.Term.within(v, cs), Sl.Defs.within(more, cs),
        Sp.And{
          both_within(T, cs, ns, E.And.l(R.Within(T, ns), R.Within(v, ns), x), K.and.l(Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns))), h)),
          both_within(v, cs, ns, E.And.r(R.Within(T, ns), R.Within(v, ns), x), K.and.l(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns)), l))},
        go(K.and.r(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns)), l)))
    case False{}:
      go(h)

def closed(+ds: Defs(), rest: Defs(), +ps: R.Names(), +i: Nat, +cs: R.Names(), +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +e: {Pa.drop(ds, i) == rest : Defs()}, fs: Facts(ds, ps, cs, i, rest), h: Rests(ds, cs, D.Defs.keep(rest, cs))) ->
  {Sl.Defs.within(D.Defs.keep(rest, cs), cs) == True{} : Bool}:
  match rest fs:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, +fr}:
      +ek = Pa.kept_drop(ds, i, ps, k, T, v, o, r, e)
      rest_within(Th.Names.has(cs, k), ds, ps, i, k, T, v, o, D.Defs.keep(r, cs), cs, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), h => Equal.trans(Bool, Pb.kept(ds, i, ps), Th.Names.has(ps, k), True{}, ek, Pk.within_has(cs, ps, k, hp, h)), f, h,
        h2 => closed(ds, r, ps, 1n+i, cs, hp, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), fr, h2))

# The clearing
# ------------

# a sure run of the part ps of the book ds, that was not asked for the defs old and refused no def of the names cs: these
# are a piece
def cleared(+ds: Defs(), +ps: R.Names(), +old: R.Names(), +why: Whys(), +cs: R.Names(), +hp: {Th.Names.within(cs, ps) == True{} : Bool}, hc: Rests(ds, cs, D.Defs.keep(ds, cs)),
  +m: Not(V.Whys.meet(why, V.Marks.of(cs))), +xs: Sp.KnownsIn(ds, old, 0n, ds), h: Ru.Heard.Ok(D.Defs.keep(ds, ps), V.Marks.of(old), V.Heard{why, True{}})) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  match h:
    case Ru.Heard.Of{_, ec}:
      +fs = facts(ds, ds, ps, old, 0n, why, cs, Pa.drop_zero(ds), hp, m, xs, ec)
      facts_piece(ds, ps, cs, hp, closed(ds, ds, ps, 0n, cs, hp, Pa.drop_zero(ds), fs, hc), fs)

# What a failed run of the solver proves
# --------------------------------------

def Failed.p(f: V.Failed) -> V.Part:
  match f:
    case V.Failed{V.Job{_, p, _, _, _, _}, _, _}:
      p

def marked_s(p: V.Part, m: Sp.Part.Marked(p)) -> {Ru.Part.s(p) == V.Marks.of(Sp.Part.ks(p)) : Nm.Trie<Bool>}:
  match p:
    case V.Part{_, _}:
      m

def in_marks(p: V.Part, old: V.Part, mo: Sp.Part.Marked(old), h: {Y.Names.in(V.Part.ks(p), V.Part.s(old)) == True{} : Bool}) -> {Y.Names.in(Sp.Part.ks(p), V.Marks.of(Sp.Part.ks(old))) == True{} : Bool}:
  match p old:
    case V.Part{+ks, _} V.Part{_, _}:
      %mo : {Y.Names.in(ks, _) == True{} : Bool}
      h

def heard_if(all: Bool, +p: V.Part, +old: V.Part, +step: Nat, +ds: Defs(), +x: Sh.Shelf, +eb: {V.Part.book(p, x) == D.Defs.keep(ds, Sp.Part.ks(p)) : Defs()}, mo: Sp.Part.Marked(old), ea: {Y.Names.in(V.Part.ks(p), V.Part.s(old)) == all : Bool}) ->
  Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), V.Job.heard.if(all, p, old, step, x)):
  match all:
    case True{}:
      +bs = D.Defs.keep(ds, Sp.Part.ks(p))
      Ru.held_all(bs, bs, V.Marks.of(Sp.Part.ks(old)), Sp.Part.ks(p), 0n, in_marks(p, old, mo, ea), Pi.keep_names(ds, Sp.Part.ks(p)), Ru.start(bs, V.Marks.of(Sp.Part.ks(old))))
    case False{}:
      %eb : Ru.Heard.Ok(_, V.Marks.of(Sp.Part.ks(old)), V.Part.heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x), old))
      %marked_s(old, mo) : Ru.Heard.Ok(V.Part.book(p, x), _, V.Part.heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x), old))
      Ru.part_heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x), old, Wh.whole_read(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x)))

# what a job of the part ps heard. eb: the shelf gives the defs of the part
def job_heard(-asked: R.Names(), +p: V.Part, +old: V.Part, +step: Nat, -choices: List<&2, Sl.Choice>, -fit: Bool, +ds: Defs(), +x: Sh.Shelf, -y: V.Heard, eb: {V.Part.book(p, x) == D.Defs.keep(ds, Sp.Part.ks(p)) : Defs()}, mo: Sp.Part.Marked(old),
  h: {V.Job.heard(V.Job{asked, p, old, step, choices, fit}, x) == y : V.Heard}) -> Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), y):
  %h : Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), _)
  heard_if(Y.Names.in(V.Part.ks(p), V.Part.s(old)), p, old, step, ds, x, eb, mo, {==})

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> Not(b):
  match b:
    case True{}:
      K.ff(Not(True{}), h)
    case False{}:
      {==}

def cleared_if(sure: Bool, +ds: Defs(), +ps: R.Names(), +old: R.Names(), +why: Whys(), +cs: R.Names(), hp: {Th.Names.within(cs, ps) == True{} : Bool}, hc: Rests(ds, cs, D.Defs.keep(ds, cs)),
  hs: {sure == True{} : Bool}, m: Not(V.Whys.meet(why, V.Marks.of(cs))), xs: Sp.KnownsIn(ds, old, 0n, ds), h: Ru.Heard.Ok(D.Defs.keep(ds, ps), V.Marks.of(old), V.Heard{why, sure})) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  match sure:
    case True{}:
      cleared(ds, ps, old, why, cs, hp, hc, m, xs, h)
    case False{}:
      K.ff(Sp.Piece<cs, D.Defs.keep(ds, cs)>, hs)

def sure_of(h: V.Heard) -> Bool:
  match h:
    case V.Heard{_, sure}:
      sure

# a sure run is not one of the core that stays: what it heard is fresh
def heard_true(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +j: V.Job, +why: Whys(), +sure: Bool, hs: {sure == True{} : Bool}, h: Sp.Heard.Of<i, w, x, j, V.Heard{why, sure}>) -> {V.Job.heard(j, x) == V.Heard{why, sure} : V.Heard}:
  match h:
    case Sp.Heard.fresh{e}:
      e
    case Sp.Heard.kept{+bs, _, _, e, _, _, _}:
      K.ff({V.Job.heard(j, x) == V.Heard{why, sure} : V.Heard}, Equal.trans(Bool, False{}, sure, True{}, Equal.cong(V.Heard, Bool, y => sure_of(y), V.Heard{Sp.Heard.why(V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{})), False{}}, V.Heard{why, sure}, e), hs))

# the failed run clears the names cs, which hold all that they rest on: they are a piece of the filled book
def failed_piece(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, f: V.Failed, +ks: R.Names(), +cs: R.Names(), eb: {V.Part.book(Failed.p(f), x) == D.Defs.keep(D.Instance.fill(i, w), Sp.Part.ks(Failed.p(f))) : Defs()},
  hp: {Th.Names.within(cs, Sp.Part.ks(Failed.p(f))) == True{} : Bool}, hc: Rests(D.Instance.fill(i, w), cs, D.Defs.keep(D.Instance.fill(i, w), cs)), h: Sp.Failed.Ok(i, w, x, f), +e: {V.Failed.clears(f, ks, V.Part.of(cs)) == True{} : Bool}) -> Sp.Piece<cs, D.Defs.keep(D.Instance.fill(i, w), cs)>:
  match f h:
    case V.Failed{V.Job{+asked, +p, +old, +step, +ch, +fit}, +why, +sure} Sp.And{Sp.And{_, Sp.And{Sp.And{mo, _}, Sp.And{_, xs}}}, eh}:
      +ds = D.Instance.fill(i, w)
      +r = K.and.r(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e)
      cleared_if(sure, ds, Sp.Part.ks(p), Sp.Part.ks(old), why, cs, hp, hc, K.and.l(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e),
        not_true(V.Whys.meet(why, V.Marks.of(cs)), K.and.r(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs))), r)), xs,
        job_heard(asked, p, old, step, ch, fit, ds, x, V.Heard{why, sure}, eb, mo, heard_true(i, w, x, V.Job{asked, p, old, step, ch, fit}, why, sure, K.and.l(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e), eh)))
