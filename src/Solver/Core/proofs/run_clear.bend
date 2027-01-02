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
import ./refs.bend as Rf
import ./solver_out.bend as Ou
import ../../../Shared/proofs/bools.bend as Bo1
import ./terms.bend as Te

# What a run with refused defs proves
# ===================================
#
# A sure run of the book bs refused some defs. Names that hold all that their defs name, and of which none was refused,
# are a piece of bs.

def Defs() -> Data:
  List<&2, Bk.Def>

def Whys() -> Data:
  List<&2, V.Why>

def yes_no(-G: Type, -b: Bool, y: K.Yes(b), n: K.No(b)) -> G:
  K.ft(G, (%y : {_ == False{} : Bool}; n))

# no refused def has a name of s
def not_refused(why: Whys(), +k: R.Name(), +s: Nm.Trie<Bool>, +hs: K.Yes(Y.Marks.has(k, s)), +m: K.No(V.Whys.meet(why, s)), h: K.Yes(Ru.Whys.has(why, k))) -> Empty:
  match why:
    case Nil{}:
      K.ff(Empty, h)
    case Con{V.Why{_, +n, _}, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), b => @h3: K.Yes(Bool.or(b, Ru.Whys.has(rest, k))) -> Empty, eb => h3 => yes_no(Empty, Y.Marks.has(n, s), (%Equal.sym(R.Name(), n, k, Np.name.eq(n, k, eb)) : K.Yes(Y.Marks.has(_, s)); hs), K.or.l(Y.Marks.has(n, s), V.Whys.meet(rest, s), m)), eb => h3 => not_refused(rest, k, s, hs, K.or.r(Y.Marks.has(n, s), V.Whys.meet(rest, s), m), h3))(h)

def judged_at(n: Nat, -bs: Defs(), -old: Nm.Trie<Bool>, -why: Whys(), js: Ru.AllJudged(bs, old, why, n), +i: Nat, h: K.Yes(Nat.is_lt(i, n))) -> Ru.Judged<bs, old, why, i>:
  match n js:
    case 0n _:
      K.lt.zero(Ru.Judged<bs, old, why, i>, i, h)
    case 1n++p Sp.And{a, b}:
      By.bool.of(Nat.is_eq(i, p), b2 => Ru.Judged<bs, old, why, i>, eb => (%Equal.sym(Nat, i, p, K.eq.nat(i, p, eb)) : Ru.Judged<bs, old, why, _>; a), eb => judged_at(p, bs, old, why, b, i, K.lt_up(i, p, h, eb)))

def name_of(m: Maybe<&2, Bk.Def>) -> R.Name():
  match m:
    case Some{d}:
      L.Def.name(d)
    case None{}:
      Nil{}

def name_same(-a: Bk.Def, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -bs: Defs(), -i: Nat, ga: {List.get(&2, Bk.Def, bs, i) == Some{a} : Maybe<&2, Bk.Def>}, gd: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> {L.Def.name(a) == k : R.Name()}:
  %gd : {name_of(Some{a}) == name_of(_) : R.Name()}
  %Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, bs, i), Some{a}, ga) : {name_of(Some{a}) == name_of(_) : R.Name()}
  {==}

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
  +hk: K.Yes(Th.Names.has(ks, k))) -> Sp.Known<ds, Nat.add(i, j)>:
  match rest xs i:
    case Nil{} _ _:
      Empty.absurd(Sp.Known<ds, Nat.add(i, j)>, K.none.some(Bk.Def, Empty, Bk.Def{k, T, v, o}, at))
    case Con{Bk.Def{+n, +T0, +v0, +o0}, _} Sp.And{x, _} 0n:
      By.bool(Th.Names.has(ks, n), b => @e: K.Yes(b) -> @x2: Sp.Known.if(b, ds, j) -> Sp.Known<ds, j>, e => x2 => x2, e => x2 => K.ff(Sp.Known<ds, j>, e))((%Equal.sym(R.Name(), L.Def.name(Bk.Def{n, T0, v0, o0}), L.Def.name(Bk.Def{k, T, v, o}), (%at : {name_of(Some{Bk.Def{n, T0, v0, o0}}) == name_of(_) : R.Name()}; {==})) : K.Yes(Th.Names.has(ks, _)); hk))(x)
    case Con{Bk.Def{_, +T0, _, _}, +r} Sp.And{_, xs} 1n++p:
      %K.add.succ(p, j) : Sp.Known<ds, _>
      knowns_get(ds, r, ks, 1n+j, xs, p, k, T, v, o, at, hk)

# what a run of the part ps of the book ds tells, that was not asked for the defs old
def AllJudged(+ds: Defs(), +ps: R.Names(), +old: R.Names(), -why: Whys()) -> Data:
  Ru.AllJudged(D.Defs.keep(ds, ps), V.Marks.of(old), why, Te.length.of2(ds, ps))

def at_part(+ds: Defs(), +ps: R.Names(), +i: Nat, -d: Bk.Def, kp: K.Yes(Pb.kept(ds, i, ps)), at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}) -> {List.get(&2, Bk.Def, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps)) == Some{d} : Maybe<&2, Bk.Def>}:
  %Pk.get_sub(ds, i, ps, kp) : {_ == Some{d} : Maybe<&2, Bk.Def>}
  at

def facts(+ds: Defs(), rest: Defs(), +ps: R.Names(), +old: R.Names(), +i: Nat, +why: Whys(), +cs: R.Names(), +e: {Pa.drop(ds, i) == rest : Defs()}, +hp: K.Yes(Th.Names.within(cs, ps)), +m: K.No(V.Whys.meet(why, V.Marks.of(cs))),
  +xs: Sp.KnownsIn(ds, old, 0n, ds), +js: AllJudged(ds, ps, old, why)) -> Facts(ds, ps, cs, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      +t2 = D.Defs.keep(ds, ps)
      -t1: Bk.Def = Bk.Def{k, T, v, o}
      Sp.And{By.bool.of(Th.Names.has(cs, k), b => Fact.if(b, ds, ps, i), +eb => (+bs = t2; +at2 = at_part(ds, ps, i, t1, (%Pk.within_has(cs, ps, k, hp, eb) : {Pb.kept(ds, i, ps) == _ : Bool}; Pa.kept_drop(ds, i, ps, k, T, v, o, r, e)), Pp.drop_get(ds, i, t1, r, e)); {\{Ru.Judged.one: f => Fact.one{f}; \{Ru.Judged.held: +a => get => h => Fact.old{(%K.add.zero(i) : Sp.Known<ds, _>; knowns_get(ds, ds, old, 0n, xs, i, k, T, v, o, Pp.drop_get(ds, i, t1, r, e), (%name_same(a, k, T, v, o, t2, Pb.rank(ds, i, ps), get, at2) : K.Yes(Th.Names.has(old, _)); (%Ck.marks(old, L.Def.name(a)) : K.Yes(_); h))))}; \{Ru.Judged.no: a => get => h => Empty.absurd(Fact<ds, ps, i>, not_refused(why, k, V.Marks.of(cs), (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(cs)), Th.Names.has(cs, k), Ck.marks(cs, k)) : K.Yes(_); eb), m, (%name_same(a, k, T, v, o, t2, Pb.rank(ds, i, ps), get, at2) : K.Yes(Ru.Whys.has(why, _)); h))); \{}}}} : @x2: Ru.Judged<t2, V.Marks.of(old), why, Pb.rank(ds, i, ps)> -> Fact<ds, ps, i>}(judged_at(List.length(&2, Bk.Def, bs), bs, V.Marks.of(old), why, js, Pb.rank(ds, i, ps), K.get.lt(Bk.Def, bs, Pb.rank(ds, i, ps), t1, at2)))), eb => Unit{}),
        facts(ds, r, ps, old, 1n+i, why, cs, Pa.drop_next(ds, i, t1, r, e), hp, m, xs, js)}

def facts_known(+ds: Defs(), rest: Defs(), +ps: R.Names(), +cs: R.Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, +hp: K.Yes(Th.Names.within(cs, ps)), +hw: Rc.Closed.in(ds, cs), xs: Facts(ds, ps, cs, i, rest)) -> Sp.KnownsIn(ds, cs, i, rest):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{x, xs}:
      +t3 = Se.Def.flag(ds, i)
      +t2 = Pk.keep_sub(ds, ps, cs, hp)
      +t1 = D.Defs.keep(ds, cs)
      +ek = Pa.kept_drop(ds, i, ps, k, T, v, o, r, e)
      Sp.And{{\{False: ec2 => ek2 => _ => Unit{}; \{True: +ec2 => ek2 => \{Fact.old: x2 => x2; \{Fact.one: f => (+bs = D.Defs.keep(ds, ps); +hs = ek2({==}); Sp.Known{bs, Pb.rank(ds, i, ps), cs, cs, f, (%Pk.kept_sub(ds, i, ps, cs, hs) : K.Yes(_); ec2), ec2, Equal.sym(Nat, Pb.rank(ds, i, cs), Pb.rank(bs, Pb.rank(ds, i, ps), cs), Pk.rank_sub(ds, i, ps, cs, hp)), (%t2 : Hd.Heads(_, t1); Pk.heads_refl(t1)), (%t2 : K.Yes(Sl.Defs.within(_, cs)); hw), (%t2 : Se.Seal<bs, Pb.rank(ds, i, ps), _, t1, t3>; By.bool.of(t3, o2 => @eb: {Se.Def.flag(bs, Pb.rank(ds, i, ps)) == o2 : Bool} -> Se.Seal<bs, Pb.rank(ds, i, ps), t1, t1, t3>, e2 => eb => Se.Seal.opaque{e2}, e2 => eb => Se.Seal.both{eb, Pk.heads_refl(Se.Sealed(t1))})(Equal.sym(Bool, t3, Se.Def.flag(bs, Pb.rank(ds, i, ps)), Pk.flag_sub(ds, i, ps, hs))))}); \{}}}; \{}}} : @b2: Bool -> @+ec2: {Pb.kept(ds, i, cs) == b2 : Bool} -> @ek2: (K.Yes(b2) -> K.Yes(Pb.kept(ds, i, ps))) -> @x3: Fact.if(b2, ds, ps, i) -> Sp.Known.if(b2, ds, i)}(Th.Names.has(cs, k), Pa.kept_drop(ds, i, cs, k, T, v, o, r, e), h => (%Pk.within_has(cs, ps, k, hp, h) : {Pb.kept(ds, i, ps) == _ : Bool}; ek), x),
        facts_known(ds, r, ps, cs, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hp, hw, xs)}

def facts_piece(+ds: Defs(), +ps: R.Names(), +cs: R.Names(), +hp: K.Yes(Th.Names.within(cs, ps)), +hw: Rc.Closed.in(ds, cs), xs: Facts(ds, ps, cs, 0n, ds)) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  Pk.piece(ds, cs, hw, facts_known(ds, ds, ps, cs, 0n, Pa.drop_zero(ds), hp, hw, xs))

def both_within(+t: Bk.Term, +cs: R.Names(), +ns: R.Names(), +n: R.Within(t, ns), +h: K.Yes(Cl.Term.closed(t, V.Marks.of(cs), V.Names.of(ns)))) -> R.Within(t, cs):
  Rf.every(t, Rf.Test.list{cs}, +k => +o => Ou.closed_in(cs, V.Names.of(ns), k, Rf.has(t, Rf.Test.closed{V.Marks.of(cs), V.Names.of(ns)}, h, k, o), (%Rf.has(t, Rf.Test.list{ns}, n, k, o) : {Y.Marks.has(k, V.Names.of(ns)) == _ : Bool}; Bo.named(ns, k))))

# a def with a 1 names only defs of the book
def one_within(+bs: Defs(), +ns: R.Names(), +hn: K.Yes(Te.within.names(bs, ns)), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, at: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  g: L.Good<bs, i>) -> Sp.And<R.Within(T, ns), R.Within(v, ns)>:
  match g:
    case L.Good{+d, ga, g2, _}:
      R.def_within(bs, ns, hn, k, T, v, o, (%Equal.cong(Maybe<&2, Bk.Def>, Bk.Def, m => By.maybe(Bk.Def, m, m2 => Bk.Def, Bk.Def{Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}, False{}}, d2 => d2), Some{d}, Some{Bk.Def{k, T, v, o}}, (%ga : {_ == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}; at)) : Th.Def.Typed<bs, _>; {\{Bk.Def: _ => _ => _ => _ => \{Tuple: t => _ => t; \{}}; \{}} : @d3: Bk.Def -> @g3: D.Def.Good(bs, i, d3) -> Th.Def.Typed<bs, d3>}(d, g2)))

def names_in(ds: Defs(), +ps: R.Names()) -> K.Yes(Th.Names.within(Te.names.keep(ds, ps), Sl.Defs.names(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      +t1 = Pb.within_more(Te.names.keep(r, ps), Sl.Defs.names(r), k, names_in(r, ps))
      By.bool(Th.Names.has(ps, k), b => K.Yes(Th.Names.within(Sl.Defs.names(Te.if.Def(b, k, T, v, o, r, ps)), Con{k, Sl.Defs.names(r)})), (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : K.Yes(Bool.and(Bool.or(_, Te.has.names(r, k)), Th.Names.within(Te.names.keep(r, ps), Con{k, Sl.Defs.names(r)}))); t1), t1)

# a def that is accepted names only defs of the book
def fact_within(+ds: Defs(), +ps: R.Names(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, kp: K.Yes(Pb.kept(ds, i, ps)), x: Fact<ds, ps, i>) ->
  Sp.And<R.Within(T, Sl.Defs.names(ds)), R.Within(v, Sl.Defs.names(ds))>:
  match x:
    case Fact.one{f}:
      +bs = D.Defs.keep(ds, ps)
      one_within(bs, Sl.Defs.names(ds), names_in(ds, ps), Pb.rank(ds, i, ps), k, T, v, o, at_part(ds, ps, i, Bk.Def{k, T, v, o}, kp, at), Lp.Law.Def()(bs, Pb.rank(ds, i, ps), f))
    case Fact.old{x}:
      one_within(ds, Sl.Defs.names(ds), Pb.within_self(Sl.Defs.names(ds)), i, k, T, v, o, at, Pk.known_fact(ds, i, x))

def Rests(-ds: Defs(), +cs: R.Names(), +more: Defs()) -> Data:
  K.Yes(Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(Sl.Defs.names(ds))))

def closed(+ds: Defs(), rest: Defs(), +ps: R.Names(), +i: Nat, +cs: R.Names(), +hp: K.Yes(Th.Names.within(cs, ps)), +e: {Pa.drop(ds, i) == rest : Defs()}, fs: Facts(ds, ps, cs, i, rest), +h: Rests(ds, cs, D.Defs.keep(rest, cs))) ->
  K.Yes(Te.within.keep(rest, cs)):
  match rest fs:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, +fr}:
      +t4 = Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e)
      +ek = Pa.kept_drop(ds, i, ps, k, T, v, o, r, e)
      By.bool(Th.Names.has(cs, k), b => @kp: (K.Yes(b) -> K.Yes(Pb.kept(ds, i, ps))) -> @f2: Fact.if(b, ds, ps, i) -> @+h3: Rests(ds, cs, Te.if.Def(b, k, T, v, o, r, cs)) -> K.Yes(Sl.Defs.within(Te.if.Def(b, k, T, v, o, r, cs), cs)), kp => f2 => +h3 => (+ns = Sl.Defs.names(ds); +t3 = Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)); +t2 = Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)); -t1 = Cl.Defs.closed(D.Defs.keep(r, cs), V.Marks.of(cs), V.Names.of(ns)); +l = K.and.r(t3, Bool.and(t2, t1), h3); +x = fact_within(ds, ps, i, k, T, v, o, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), kp({==}), f2); Pi.three(Sl.Term.within(T, cs), Sl.Term.within(v, cs), Te.within.keep(r, cs), Sp.And{ both_within(T, cs, ns, E.And.l(R.Within(T, ns), R.Within(v, ns), x), K.and.l(t3, Bool.and(t2, t1), h3)), both_within(v, cs, ns, E.And.r(R.Within(T, ns), R.Within(v, ns), x), K.and.l(t2, t1, l))}, closed(ds, r, ps, 1n+i, cs, hp, t4, fr, K.and.r(t2, t1, l)))), kp => f2 => h3 => closed(ds, r, ps, 1n+i, cs, hp, t4, fr, h3))(h => (%Pk.within_has(cs, ps, k, hp, h) : {Pb.kept(ds, i, ps) == _ : Bool}; ek))(f)(h)

# The clearing
# ------------

# a sure run of the part ps of the book ds, that was not asked for the defs old and refused no def of the names cs: these
# are a piece
def cleared(+ds: Defs(), +ps: R.Names(), +old: R.Names(), +why: Whys(), +cs: R.Names(), +hp: K.Yes(Th.Names.within(cs, ps)), hc: Rests(ds, cs, D.Defs.keep(ds, cs)),
  +m: K.No(V.Whys.meet(why, V.Marks.of(cs))), +xs: Sp.KnownsIn(ds, old, 0n, ds), h: Ru.Heard.Ok(D.Defs.keep(ds, ps), V.Marks.of(old), V.Heard{why, True{}})) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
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

def in_marks(p: V.Part, old: V.Part, mo: Sp.Part.Marked(old), h: K.Yes(Y.Names.in(V.Part.ks(p), V.Part.s(old)))) -> K.Yes(Y.Names.in(Sp.Part.ks(p), V.Marks.of(Sp.Part.ks(old)))):
  match p old:
    case V.Part{+ks, _} V.Part{_, _}:
      %mo : K.Yes(Y.Names.in(ks, _))
      h

# what a job of the part ps heard. eb: the shelf gives the defs of the part
def job_heard(-asked: R.Names(), +p: V.Part, +old: V.Part, +step: Nat, -choices: List<&2, Sl.Choice>, -fit: Bool, +ds: Defs(), +x: Sh.Shelf, -y: V.Heard, eb: {V.Part.book(p, x) == D.Defs.keep(ds, Sp.Part.ks(p)) : Defs()}, +mo: Sp.Part.Marked(old),
  h: {V.Job.heard(V.Job{asked, p, old, step, choices, fit}, x) == y : V.Heard}) -> Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), y):
  +t3 = D.Defs.keep(ds, Sp.Part.ks(p))
  +t2 = V.Marks.of(Sp.Part.ks(old))
  +t1 = V.Part.book(p, x)
  +t4 = V.Sizes.of(step, t1)
  %h : Ru.Heard.Ok(t3, t2, _)
  By.bool.of(Y.Names.in(V.Part.ks(p), V.Part.s(old)), all => Ru.Heard.Ok(t3, t2, V.Job.heard.if(all, p, old, step, x)), ea => (+bs = t3; Ru.held_all(bs, bs, t2, Sp.Part.ks(p), 0n, in_marks(p, old, mo, ea), Rf.keep_names(ds, Sp.Part.ks(p)), Ru.start(bs, t2))), ea => (%eb : Ru.Heard.Ok(_, t2, V.Part.heard(t4, t1, old)); %{\{V.Part: _ => _ => m2 => m2; \{}} : @p2: V.Part -> @m2: Sp.Part.Marked(p2) -> {Ru.Part.s(p2) == V.Marks.of(Sp.Part.ks(p2)) : Nm.Trie<Bool>}}(old, mo) : Ru.Heard.Ok(t1, _, V.Part.heard(t4, t1, old)); Ru.part_heard(t4, t1, old, Wh.whole_read(t4, t1))))

# a sure run is not one of the core that stays: what it heard is fresh
def heard_true(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +j: V.Job, +why: Whys(), +sure: Bool, hs: K.Yes(sure), h: Sp.Heard.Of<i, w, x, j, V.Heard{why, sure}>) -> {V.Job.heard(j, x) == V.Heard{why, sure} : V.Heard}:
  match h:
    case Sp.Heard.fresh{e}:
      e
    case Sp.Heard.kept{+bs, _, _, e, _, _, _}:
      K.ff({V.Job.heard(j, x) == V.Heard{why, sure} : V.Heard}, (%hs : {False{} == _ : Bool}; Equal.cong(V.Heard, Bool, y => {\{V.Heard: _ => sure2 => sure2; \{}} : @h2: V.Heard -> Bool}(y), V.Heard{Sp.Heard.why(Te.of.book(j, x, bs)), False{}}, V.Heard{why, sure}, e)))

# the failed run clears the names cs, which hold all that they rest on: they are a piece of the filled book
def failed_piece(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, f: V.Failed, +ks: R.Names(), +cs: R.Names(), eb: {V.Part.book(Failed.p(f), x) == D.Defs.keep(D.Instance.fill(i, w), Sp.Part.ks(Failed.p(f))) : Defs()},
  hp: K.Yes(Th.Names.within(cs, Sp.Part.ks(Failed.p(f)))), hc: Rests(D.Instance.fill(i, w), cs, Te.keep.fill(i, w, cs)), h: Sp.Failed.Ok(i, w, x, f), +e: K.Yes(V.Failed.clears(f, ks, V.Part.of(cs)))) -> Sp.Piece<cs, Te.keep.fill(i, w, cs)>:
  match f h:
    case V.Failed{V.Job{+asked, +p, +old, +step, +ch, +fit}, +why, +sure} Sp.And{Sp.And{_, Sp.And{Sp.And{mo, _}, Sp.And{_, xs}}}, eh}:
      +t2 = V.Whys.meet(why, V.Marks.of(cs))
      -t1 = Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(t2))
      +ds = D.Instance.fill(i, w)
      +r = K.and.r(sure, t1, e)
      By.bool(sure, sure2 => @hs: K.Yes(sure2) -> @h2: Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), V.Heard{why, sure2}) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>, hs => h2 => cleared(ds, Sp.Part.ks(p), Sp.Part.ks(old), why, cs, hp, hc, K.not_has(t2, K.and.r(Y.Names.in(ks, V.Part.s(p)), Bool.not(t2), r)), xs, h2), hs => h2 => K.ff(Sp.Piece<cs, D.Defs.keep(ds, cs)>, hs))(K.and.l(sure, t1, e))(job_heard(asked, p, old, step, ch, fit, ds, x, V.Heard{why, sure}, eb, mo, heard_true(i, w, x, V.Job{asked, p, old, step, ch, fit}, why, sure, K.and.l(sure, t1, e), eh)))
