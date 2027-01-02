import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/kit.bend as K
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
import ../../../Shared/proofs/split.bend as By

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

# no refused def has a name of s
def not_refused(why: Whys(), +k: R.Name(), +s: Nm.Trie<Bool>, +hs: {Y.Marks.has(k, s) == True{} : Bool}, +m: Not(V.Whys.meet(why, s)), h: {Ru.Whys.has(why, k) == True{} : Bool}) -> Empty:
  match why:
    case Nil{}:
      K.ff(Empty, h)
    case Con{V.Why{_, +n, _}, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), b => @h3: {Bool.or(b, Ru.Whys.has(rest, k)) == True{} : Bool} -> Empty, eb => h3 => yes_no(Empty, Y.Marks.has(n, s), (%Equal.sym(R.Name(), n, k, Np.name.eq(n, k, eb)) : {Y.Marks.has(_, s) == True{} : Bool}; hs), R.or_l(Y.Marks.has(n, s), V.Whys.meet(rest, s), m)), eb => h3 => not_refused(rest, k, s, hs, R.or_r(Y.Marks.has(n, s), V.Whys.meet(rest, s), m), h3))(h)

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

def judged_at(n: Nat, -bs: Defs(), -old: Nm.Trie<Bool>, -why: Whys(), js: Ru.AllJudged(bs, old, why, n), +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> Ru.Judged<bs, old, why, i>:
  match n js:
    case 0n _:
      K.lt.zero(Ru.Judged<bs, old, why, i>, i, h)
    case 1n++p Sp.And{a, b}:
      By.bool.of(Nat.is_eq(i, p), b2 => Ru.Judged<bs, old, why, i>, eb => (%Equal.sym(Nat, i, p, same_nat(i, p, eb)) : Ru.Judged<bs, old, why, _>; a), eb => judged_at(p, bs, old, why, b, i, last_one(i, p, h, eb)))

def name_of(m: Maybe<&2, Bk.Def>) -> R.Name():
  match m:
    case Some{d}:
      L.Def.name(d)
    case None{}:
      Nil{}

def name_same(-a: Bk.Def, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -bs: Defs(), -i: Nat, ga: {List.get(&2, Bk.Def, bs, i) == Some{a} : Maybe<&2, Bk.Def>}, gd: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> {L.Def.name(a) == k : R.Name()}:
  Equal.cong(Maybe<&2, Bk.Def>, R.Name(), m => name_of(m), Some{a}, Some{Bk.Def{k, T, v, o}}, Equal.trans(Maybe<&2, Bk.Def>, Some{a}, List.get(&2, Bk.Def, bs, i), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, bs, i), Some{a}, ga), gd))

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

def knowns_get(-ds: Defs(), rest: Defs(), +ks: R.Names(), +j: Nat, xs: Sp.KnownsIn(ds, ks, j, rest), i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, at: {List.get(&2, Bk.Def, rest, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  +hk: {Th.Names.has(ks, k) == True{} : Bool}) -> Sp.Known<ds, Nat.add(i, j)>:
  match rest xs i:
    case Nil{} _ _:
      Empty.absurd(Sp.Known<ds, Nat.add(i, j)>, K.none.some(Bk.Def, Empty, Bk.Def{k, T, v, o}, at))
    case Con{Bk.Def{+n, +T0, +v0, +o0}, _} Sp.And{x, _} 0n:
      By.bool(Th.Names.has(ks, n), b => @e: {b == True{} : Bool} -> @x2: Sp.Known.if(b, ds, j) -> Sp.Known<ds, j>, e => x2 => x2, e => x2 => K.ff(Sp.Known<ds, j>, e))((%Equal.sym(R.Name(), L.Def.name(Bk.Def{n, T0, v0, o0}), L.Def.name(Bk.Def{k, T, v, o}), Equal.cong(Maybe<&2, Bk.Def>, R.Name(), m => name_of(m), Some{Bk.Def{n, T0, v0, o0}}, Some{Bk.Def{k, T, v, o}}, at)) : {Th.Names.has(ks, _) == True{} : Bool}; hk))(x)
    case Con{Bk.Def{_, +T0, _, _}, +r} Sp.And{_, xs} 1n++p:
      %K.add.succ(p, j) : Sp.Known<ds, _>
      knowns_get(ds, r, ks, 1n+j, xs, p, k, T, v, o, at, hk)

# what a run of the part ps of the book ds tells, that was not asked for the defs old
def AllJudged(+ds: Defs(), +ps: R.Names(), +old: R.Names(), -why: Whys()) -> Data:
  Ru.AllJudged(D.Defs.keep(ds, ps), V.Marks.of(old), why, List.length(&2, Bk.Def, D.Defs.keep(ds, ps)))

def at_part(+ds: Defs(), +ps: R.Names(), +i: Nat, -d: Bk.Def, kp: {Pb.kept(ds, i, ps) == True{} : Bool}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}) -> {List.get(&2, Bk.Def, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps)) == Some{d} : Maybe<&2, Bk.Def>}:
  %Pk.get_sub(ds, i, ps, kp) : {_ == Some{d} : Maybe<&2, Bk.Def>}
  at

def facts(+ds: Defs(), rest: Defs(), +ps: R.Names(), +old: R.Names(), +i: Nat, +why: Whys(), +cs: R.Names(), +e: {Pa.drop(ds, i) == rest : Defs()}, +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +m: Not(V.Whys.meet(why, V.Marks.of(cs))),
  +xs: Sp.KnownsIn(ds, old, 0n, ds), +js: AllJudged(ds, ps, old, why)) -> Facts(ds, ps, cs, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      Sp.And{By.bool.of(Th.Names.has(cs, k), b => Fact.if(b, ds, ps, i), +eb => (+bs = D.Defs.keep(ds, ps); +at2 = at_part(ds, ps, i, Bk.Def{k, T, v, o}, Equal.trans(Bool, Pb.kept(ds, i, ps), Th.Names.has(ps, k), True{}, Pa.kept_drop(ds, i, ps, k, T, v, o, r, e), Pk.within_has(cs, ps, k, hp, eb)), Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e)); {\{Ru.Judged.one: f => Fact.one{f}; \{Ru.Judged.held: +a => get => h => Fact.old{(%K.add.zero(i) : Sp.Known<ds, _>; knowns_get(ds, ds, old, 0n, xs, i, k, T, v, o, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), (%name_same(a, k, T, v, o, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps), get, at2) : {Th.Names.has(old, _) == True{} : Bool}; (%Ck.marks(old, L.Def.name(a)) : {_ == True{} : Bool}; h))))}; \{Ru.Judged.no: +a => get => h => Empty.absurd(Fact<ds, ps, i>, not_refused(why, k, V.Marks.of(cs), (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(cs)), Th.Names.has(cs, k), Ck.marks(cs, k)) : {_ == True{} : Bool}; eb), m, (%name_same(a, k, T, v, o, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps), get, at2) : {Ru.Whys.has(why, _) == True{} : Bool}; h))); \{}}}} : @x2: Ru.Judged<D.Defs.keep(ds, ps), V.Marks.of(old), why, Pb.rank(ds, i, ps)> -> Fact<ds, ps, i>}(judged_at(List.length(&2, Bk.Def, bs), bs, V.Marks.of(old), why, js, Pb.rank(ds, i, ps), Lp.get_lt(Bk.Def, bs, Pb.rank(ds, i, ps), Bk.Def{k, T, v, o}, at2)))), +eb => Unit{}),
        facts(ds, r, ps, old, 1n+i, why, cs, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hp, m, xs, js)}

def facts_known(+ds: Defs(), rest: Defs(), +ps: R.Names(), +cs: R.Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +hw: Rc.Closed.in(ds, cs), xs: Facts(ds, ps, cs, i, rest)) -> Sp.KnownsIn(ds, cs, i, rest):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{x, xs}:
      +ek = Pa.kept_drop(ds, i, ps, k, T, v, o, r, e)
      Sp.And{{\{False: +ec2 => ek2 => _ => Unit{}; \{True: +ec2 => ek2 => \{Fact.old: x2 => x2; \{Fact.one: f => (+bs = D.Defs.keep(ds, ps); +hs = ek2({==}); Sp.Known{bs, Pb.rank(ds, i, ps), cs, cs, f, (%Pk.kept_sub(ds, i, ps, cs, hs) : {_ == True{} : Bool}; ec2), ec2, Equal.sym(Nat, Pb.rank(ds, i, cs), Pb.rank(bs, Pb.rank(ds, i, ps), cs), Pk.rank_sub(ds, i, ps, cs, hp)), (%Pk.keep_sub(ds, ps, cs, hp) : Hd.Heads(_, D.Defs.keep(ds, cs)); Pk.heads_refl(D.Defs.keep(ds, cs))), (%Pk.keep_sub(ds, ps, cs, hp) : {Sl.Defs.within(_, cs) == True{} : Bool}; hw), (%Pk.keep_sub(ds, ps, cs, hp) : Se.Seal<bs, Pb.rank(ds, i, ps), _, D.Defs.keep(ds, cs), Se.Def.flag(ds, i)>; By.bool.of(Se.Def.flag(ds, i), o2 => @eb: {Se.Def.flag(bs, Pb.rank(ds, i, ps)) == o2 : Bool} -> Se.Seal<bs, Pb.rank(ds, i, ps), D.Defs.keep(ds, cs), D.Defs.keep(ds, cs), Se.Def.flag(ds, i)>, e2 => eb => Se.Seal.opaque{e2}, e2 => eb => Se.Seal.both{eb, Pk.heads_refl(Se.Sealed(D.Defs.keep(ds, cs)))})(Equal.sym(Bool, Se.Def.flag(ds, i), Se.Def.flag(bs, Pb.rank(ds, i, ps)), Pk.flag_sub(ds, i, ps, hs))))}); \{}}}; \{}}} : @b2: Bool -> @+ec2: {Pb.kept(ds, i, cs) == b2 : Bool} -> @ek2: ({b2 == True{} : Bool} -> {Pb.kept(ds, i, ps) == True{} : Bool}) -> @x3: Fact.if(b2, ds, ps, i) -> Sp.Known.if(b2, ds, i)}(Th.Names.has(cs, k), Pa.kept_drop(ds, i, cs, k, T, v, o, r, e), h => Equal.trans(Bool, Pb.kept(ds, i, ps), Th.Names.has(ps, k), True{}, ek, Pk.within_has(cs, ps, k, hp, h)), x),
        facts_known(ds, r, ps, cs, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hp, hw, xs)}

def facts_piece(+ds: Defs(), +ps: R.Names(), +cs: R.Names(), +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +hw: Rc.Closed.in(ds, cs), xs: Facts(ds, ps, cs, 0n, ds)) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  Pk.piece(ds, cs, hw, facts_known(ds, ds, ps, cs, 0n, Pa.drop_zero(ds), hp, hw, xs))

def both_within(t: Bk.Term, +cs: R.Names(), +ns: R.Names(), +n: R.Within(t, ns), +h: {Cl.Term.closed(t, V.Marks.of(cs), V.Names.of(ns)) == True{} : Bool}) -> R.Within(t, cs):
  match t:
    case Bk.Term.Ref{+k}:
      By.bool(Th.Names.has(cs, k), a => @h2: {Bool.or(a, Bool.not(True{})) == True{} : Bool} -> {a == True{} : Bool}, h2 => {==}, h2 => K.ff({False{} == True{} : Bool}, h2))((%n : {Bool.or(Th.Names.has(cs, k), Bool.not(_)) == True{} : Bool} %Ck.marks(cs, k) : {Bool.or(_, Bool.not(Th.Names.has(ns, k))) == True{} : Bool} %Bo.named(ns, k) : {Bool.or(Y.Marks.has(k, V.Marks.of(cs)), Bool.not(_)) == True{} : Bool} h))
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Sl.Term.within(x, cs), Sl.Term.within(T, cs), both_within(x, cs, ns, K.and.l(Sl.Term.within(x, ns), Sl.Term.within(T, ns), n), K.and.l(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(T, cs, ns, K.and.r(Sl.Term.within(x, ns), Sl.Term.within(T, ns), n), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Let{_, +v, +f}:
      K.and.i(Sl.Term.within(v, cs), Sl.Term.within(f, cs), both_within(v, cs, ns, K.and.l(Sl.Term.within(v, ns), Sl.Term.within(f, ns), n), K.and.l(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(f, cs, ns, K.and.r(Sl.Term.within(v, ns), Sl.Term.within(f, ns), n), K.and.r(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Typ{+g}:
      both_within(g, cs, ns, n, h)
    case Bk.Term.Min{+x, +y}:
      K.and.i(Sl.Term.within(x, cs), Sl.Term.within(y, cs), both_within(x, cs, ns, K.and.l(Sl.Term.within(x, ns), Sl.Term.within(y, ns), n), K.and.l(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(y, cs, ns, K.and.r(Sl.Term.within(x, ns), Sl.Term.within(y, ns), n), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.All{_, +A, +B}:
      K.and.i(Sl.Term.within(A, cs), Sl.Term.within(B, cs), both_within(A, cs, ns, K.and.l(Sl.Term.within(A, ns), Sl.Term.within(B, ns), n), K.and.l(Cl.Term.closed(A, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(B, cs, ns, K.and.r(Sl.Term.within(A, ns), Sl.Term.within(B, ns), n), K.and.r(Cl.Term.closed(A, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Lam{_, +f}:
      both_within(f, cs, ns, n, h)
    case Bk.Term.App{_, +f, +x}:
      K.and.i(Sl.Term.within(f, cs), Sl.Term.within(x, cs), both_within(f, cs, ns, K.and.l(Sl.Term.within(f, ns), Sl.Term.within(x, ns), n), K.and.l(Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(x, cs, ns, K.and.r(Sl.Term.within(f, ns), Sl.Term.within(x, ns), n), K.and.r(Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Sig{_, +A, +B}:
      K.and.i(Sl.Term.within(A, cs), Sl.Term.within(B, cs), both_within(A, cs, ns, K.and.l(Sl.Term.within(A, ns), Sl.Term.within(B, ns), n), K.and.l(Cl.Term.closed(A, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(B, cs, ns, K.and.r(Sl.Term.within(A, ns), Sl.Term.within(B, ns), n), K.and.r(Cl.Term.closed(A, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Tup{_, +x, +y}:
      K.and.i(Sl.Term.within(x, cs), Sl.Term.within(y, cs), both_within(x, cs, ns, K.and.l(Sl.Term.within(x, ns), Sl.Term.within(y, ns), n), K.and.l(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(y, cs, ns, K.and.r(Sl.Term.within(x, ns), Sl.Term.within(y, ns), n), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Prj{+g}:
      both_within(g, cs, ns, n, h)
    case Bk.Term.Mat{_, +g, +m}:
      K.and.i(Sl.Term.within(g, cs), Sl.Term.within(m, cs), both_within(g, cs, ns, K.and.l(Sl.Term.within(g, ns), Sl.Term.within(m, ns), n), K.and.l(Cl.Term.closed(g, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(m, V.Marks.of(cs), V.Names.of(ns)), h)), both_within(m, cs, ns, K.and.r(Sl.Term.within(g, ns), Sl.Term.within(m, ns), n), K.and.r(Cl.Term.closed(g, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(m, V.Marks.of(cs), V.Names.of(ns)), h)))
    case Bk.Term.Eql{+x, +y, +T}:
      K.and.i(Bool.and(Sl.Term.within(x, cs), Sl.Term.within(y, cs)), Sl.Term.within(T, cs), K.and.i(Sl.Term.within(x, cs), Sl.Term.within(y, cs), both_within(x, cs, ns, K.and.l(Sl.Term.within(x, ns), Sl.Term.within(y, ns), K.and.l(Bool.and(Sl.Term.within(x, ns), Sl.Term.within(y, ns)), Sl.Term.within(T, ns), n)), K.and.l(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns))), h)), both_within(y, cs, ns, K.and.r(Sl.Term.within(x, ns), Sl.Term.within(y, ns), K.and.l(Bool.and(Sl.Term.within(x, ns), Sl.Term.within(y, ns)), Sl.Term.within(T, ns), n)), K.and.l(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns))), h)))), both_within(T, cs, ns, K.and.r(Bool.and(Sl.Term.within(x, ns), Sl.Term.within(y, ns)), Sl.Term.within(T, ns), n), K.and.r(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), K.and.r(Cl.Term.closed(x, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(y, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns))), h))))
    case Bk.Term.Rwt{+u, +Q, +f}:
      K.and.i(Bool.and(Sl.Term.within(u, cs), Sl.Term.within(Q, cs)), Sl.Term.within(f, cs), K.and.i(Sl.Term.within(u, cs), Sl.Term.within(Q, cs), both_within(u, cs, ns, K.and.l(Sl.Term.within(u, ns), Sl.Term.within(Q, ns), K.and.l(Bool.and(Sl.Term.within(u, ns), Sl.Term.within(Q, ns)), Sl.Term.within(f, ns), n)), K.and.l(Cl.Term.closed(u, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns))), h)), both_within(Q, cs, ns, K.and.r(Sl.Term.within(u, ns), Sl.Term.within(Q, ns), K.and.l(Bool.and(Sl.Term.within(u, ns), Sl.Term.within(Q, ns)), Sl.Term.within(f, ns), n)), K.and.l(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), K.and.r(Cl.Term.closed(u, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns))), h)))), both_within(f, cs, ns, K.and.r(Bool.and(Sl.Term.within(u, ns), Sl.Term.within(Q, ns)), Sl.Term.within(f, ns), n), K.and.r(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns)), K.and.r(Cl.Term.closed(u, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(Q, V.Marks.of(cs), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(cs), V.Names.of(ns))), h))))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# a def with a 1 names only defs of the book
def one_within(+bs: Defs(), +ns: R.Names(), +hn: {Th.Names.within(Sl.Defs.names(bs), ns) == True{} : Bool}, +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, at: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  g: L.Good<bs, i>) -> Sp.And<R.Within(T, ns), R.Within(v, ns)>:
  match g:
    case L.Good{+d, ga, g2, _}:
      R.def_within(bs, ns, hn, k, T, v, o, (%Equal.cong(Maybe<&2, Bk.Def>, Bk.Def, m => By.maybe(Bk.Def, m, m2 => Bk.Def, Bk.Def{Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}, False{}}, d2 => d2), Some{d}, Some{Bk.Def{k, T, v, o}}, Equal.trans(Maybe<&2, Bk.Def>, Some{d}, List.get(&2, Bk.Def, bs, i), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, bs, i), Some{d}, ga), at)) : Th.Def.Typed<bs, _>; {\{Bk.Def: _ => _ => _ => _ => \{Tuple: t => _ => t; \{}}; \{}} : @d3: Bk.Def -> @g3: D.Def.Good(bs, i, d3) -> Th.Def.Typed<bs, d3>}(d, g2)))

def names_in(ds: Defs(), +ps: R.Names()) -> {Th.Names.within(Sl.Defs.names(D.Defs.keep(ds, ps)), Sl.Defs.names(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      By.bool(Th.Names.has(ps, k), b => {Th.Names.within(Sl.Defs.names(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps))), Con{k, Sl.Defs.names(r)}) == True{} : Bool}, (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.and(Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)), Th.Names.within(Sl.Defs.names(D.Defs.keep(r, ps)), Con{k, Sl.Defs.names(r)})) == True{} : Bool}; Pb.within_more(Sl.Defs.names(D.Defs.keep(r, ps)), Sl.Defs.names(r), k, names_in(r, ps))), Pb.within_more(Sl.Defs.names(D.Defs.keep(r, ps)), Sl.Defs.names(r), k, names_in(r, ps)))

# a def that is accepted names only defs of the book
def fact_within(+ds: Defs(), +ps: R.Names(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, kp: {Pb.kept(ds, i, ps) == True{} : Bool}, x: Fact<ds, ps, i>) ->
  Sp.And<R.Within(T, Sl.Defs.names(ds)), R.Within(v, Sl.Defs.names(ds))>:
  match x:
    case Fact.one{f}:
      +bs = D.Defs.keep(ds, ps)
      one_within(bs, Sl.Defs.names(ds), names_in(ds, ps), Pb.rank(ds, i, ps), k, T, v, o, at_part(ds, ps, i, Bk.Def{k, T, v, o}, kp, at), Lp.Law.Def()(bs, Pb.rank(ds, i, ps), f))
    case Fact.old{x}:
      one_within(ds, Sl.Defs.names(ds), Pb.within_self(Sl.Defs.names(ds)), i, k, T, v, o, at, Pk.known_fact(ds, i, x))

def Rests(-ds: Defs(), +cs: R.Names(), +more: Defs()) -> Data:
  {Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(Sl.Defs.names(ds))) == True{} : Bool}

def closed(+ds: Defs(), rest: Defs(), +ps: R.Names(), +i: Nat, +cs: R.Names(), +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +e: {Pa.drop(ds, i) == rest : Defs()}, fs: Facts(ds, ps, cs, i, rest), +h: Rests(ds, cs, D.Defs.keep(rest, cs))) ->
  {Sl.Defs.within(D.Defs.keep(rest, cs), cs) == True{} : Bool}:
  match rest fs:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, +fr}:
      +ek = Pa.kept_drop(ds, i, ps, k, T, v, o, r, e)
      By.bool(Th.Names.has(cs, k), b => @kp: ({b == True{} : Bool} -> {Pb.kept(ds, i, ps) == True{} : Bool}) -> @f2: Fact.if(b, ds, ps, i) -> @+h3: Rests(ds, cs, D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs))) -> {Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)), cs) == True{} : Bool}, kp => f2 => +h3 => (+ns = Sl.Defs.names(ds); +l = K.and.r(Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(D.Defs.keep(r, cs), V.Marks.of(cs), V.Names.of(ns))), h3); +x = fact_within(ds, ps, i, k, T, v, o, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), kp({==}), f2); Pi.three(Sl.Term.within(T, cs), Sl.Term.within(v, cs), Sl.Defs.within(D.Defs.keep(r, cs), cs), Sp.And{ both_within(T, cs, ns, E.And.l(R.Within(T, ns), R.Within(v, ns), x), K.and.l(Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(D.Defs.keep(r, cs), V.Marks.of(cs), V.Names.of(ns))), h3)), both_within(v, cs, ns, E.And.r(R.Within(T, ns), R.Within(v, ns), x), K.and.l(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(D.Defs.keep(r, cs), V.Marks.of(cs), V.Names.of(ns)), l))}, closed(ds, r, ps, 1n+i, cs, hp, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), fr, K.and.r(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(D.Defs.keep(r, cs), V.Marks.of(cs), V.Names.of(ns)), l)))), kp => f2 => +h3 => closed(ds, r, ps, 1n+i, cs, hp, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), fr, h3))(h => Equal.trans(Bool, Pb.kept(ds, i, ps), Th.Names.has(ps, k), True{}, ek, Pk.within_has(cs, ps, k, hp, h)))(f)(h)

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

def in_marks(p: V.Part, old: V.Part, mo: Sp.Part.Marked(old), h: {Y.Names.in(V.Part.ks(p), V.Part.s(old)) == True{} : Bool}) -> {Y.Names.in(Sp.Part.ks(p), V.Marks.of(Sp.Part.ks(old))) == True{} : Bool}:
  match p old:
    case V.Part{+ks, _} V.Part{_, _}:
      %mo : {Y.Names.in(ks, _) == True{} : Bool}
      h

# what a job of the part ps heard. eb: the shelf gives the defs of the part
def job_heard(-asked: R.Names(), +p: V.Part, +old: V.Part, +step: Nat, -choices: List<&2, Sl.Choice>, -fit: Bool, +ds: Defs(), +x: Sh.Shelf, -y: V.Heard, eb: {V.Part.book(p, x) == D.Defs.keep(ds, Sp.Part.ks(p)) : Defs()}, +mo: Sp.Part.Marked(old),
  h: {V.Job.heard(V.Job{asked, p, old, step, choices, fit}, x) == y : V.Heard}) -> Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), y):
  %h : Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), _)
  By.bool.of(Y.Names.in(V.Part.ks(p), V.Part.s(old)), all => Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), V.Job.heard.if(all, p, old, step, x)), ea => (+bs = D.Defs.keep(ds, Sp.Part.ks(p)); Ru.held_all(bs, bs, V.Marks.of(Sp.Part.ks(old)), Sp.Part.ks(p), 0n, in_marks(p, old, mo, ea), Pi.keep_names(ds, Sp.Part.ks(p)), Ru.start(bs, V.Marks.of(Sp.Part.ks(old))))), ea => (%eb : Ru.Heard.Ok(_, V.Marks.of(Sp.Part.ks(old)), V.Part.heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x), old)); %{\{V.Part: _ => _ => m2 => m2; \{}} : @p2: V.Part -> @m2: Sp.Part.Marked(p2) -> {Ru.Part.s(p2) == V.Marks.of(Sp.Part.ks(p2)) : Nm.Trie<Bool>}}(old, mo) : Ru.Heard.Ok(V.Part.book(p, x), _, V.Part.heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x), old)); Ru.part_heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x), old, Wh.whole_read(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x)))))

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> Not(b):
  match b:
    case True{}:
      K.ff(Not(b), h)
    case False{}:
      {==}

# a sure run is not one of the core that stays: what it heard is fresh
def heard_true(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +j: V.Job, +why: Whys(), +sure: Bool, hs: {sure == True{} : Bool}, h: Sp.Heard.Of<i, w, x, j, V.Heard{why, sure}>) -> {V.Job.heard(j, x) == V.Heard{why, sure} : V.Heard}:
  match h:
    case Sp.Heard.fresh{e}:
      e
    case Sp.Heard.kept{+bs, _, _, e, _, _, _}:
      K.ff({V.Job.heard(j, x) == V.Heard{why, sure} : V.Heard}, Equal.trans(Bool, False{}, sure, True{}, Equal.cong(V.Heard, Bool, y => {\{V.Heard: _ => sure2 => sure2; \{}} : @h2: V.Heard -> Bool}(y), V.Heard{Sp.Heard.why(V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{})), False{}}, V.Heard{why, sure}, e), hs))

# the failed run clears the names cs, which hold all that they rest on: they are a piece of the filled book
def failed_piece(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, f: V.Failed, +ks: R.Names(), +cs: R.Names(), eb: {V.Part.book(Failed.p(f), x) == D.Defs.keep(D.Instance.fill(i, w), Sp.Part.ks(Failed.p(f))) : Defs()},
  hp: {Th.Names.within(cs, Sp.Part.ks(Failed.p(f))) == True{} : Bool}, hc: Rests(D.Instance.fill(i, w), cs, D.Defs.keep(D.Instance.fill(i, w), cs)), h: Sp.Failed.Ok(i, w, x, f), +e: {V.Failed.clears(f, ks, V.Part.of(cs)) == True{} : Bool}) -> Sp.Piece<cs, D.Defs.keep(D.Instance.fill(i, w), cs)>:
  match f h:
    case V.Failed{V.Job{+asked, +p, +old, +step, +ch, +fit}, +why, +sure} Sp.And{Sp.And{_, Sp.And{Sp.And{mo, _}, Sp.And{_, xs}}}, eh}:
      +ds = D.Instance.fill(i, w)
      +r = K.and.r(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e)
      By.bool(sure, sure2 => @hs: {sure2 == True{} : Bool} -> @h2: Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), V.Heard{why, sure2}) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>, hs => h2 => cleared(ds, Sp.Part.ks(p), Sp.Part.ks(old), why, cs, hp, hc, not_true(V.Whys.meet(why, V.Marks.of(cs)), K.and.r(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs))), r)), xs, h2), hs => h2 => K.ff(Sp.Piece<cs, D.Defs.keep(ds, cs)>, hs))(K.and.l(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e))(job_heard(asked, p, old, step, ch, fit, ds, x, V.Heard{why, sure}, eb, mo, heard_true(i, w, x, V.Job{asked, p, old, step, ch, fit}, why, sure, K.and.l(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e), eh)))
