import Base
import ../../Core/proofs/ones_known.bend as Ok
import ../../Core/proofs/seal_book.bend as Sb
import ../../Core/proofs/sealed.bend as Ss
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../../Core/laws.bend as L
import ../../Core/rest.bend as Y
import ../../Core/solver.bend as V
import ../../Core/proposal.bend as Pr
import ../../Core/solver_laws.bend as Sl
import ../../Core/solver_spec.bend as Sp
import ../../Core/proofs/impl.bend as I
import ../../Core/proofs/part_proof.bend as Pp
import ../../Core/proofs/part_known.bend as Pn
import ../../Core/proofs/ones_edit.bend as Oe
import ../../Core/proofs/hint_part.bend as Hp
import ../../Core/proofs/solver_check.bend as Ck
import ../../Core/proofs/solver_found.bend as F
import ../../Core/proofs/solver_page.bend as P
import ../../Core/proofs/solver_rows.bend as Rw
import ../../Core/proofs/solver_went.bend as Wt
import ../../Core/proofs/solver_bodies.bend as Bo
import ../../Core/proofs/keep_parts.bend as Kp
import ../../Core/proofs/fails_known.bend as Fk
import ../../Core/proofs/seal_found.bend as Sf
import ../../Core/proofs/seal_proof.bend as Sq
import ../../Core/proofs/laws.bend as La
import ../../Core/proofs/heads.bend as He
import ./part.bend as Pt
import ../spec.bend as W
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ../../Core/proofs/maker.bend as Mak
import ../../Core/proofs/terms.bend as Te

# A found def is the only one of its name
# =======================================
#
# The core says 1 only of the first def of a name (I.Good.fi). A part has all defs of each of its names, and a found needs
# a 1 for each def of the part. So a name of the part has one def.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>


# Each def of the part is the first of its name
# ---------------------------------------------

def Firsts(-ds: Defs(), +i: Nat, rest: Defs()) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      Sp.And<{Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, Firsts(ds, 1n+i, more)>

def Def.name.or(m: Maybe<&2, Bk.Def>) -> Name():
  match m:
    case Some{Bk.Def{k, _, _, _}}:
      k
    case None{}:
      Nil{}

def first(-ds: Defs(), +i: Nat, +n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}, g: I.Good<ds, i>) -> {Lv.Book.index(ds, n) == Some{i} : Maybe<&2, Nat>}:
  match g:
    case I.Good{k, T2, v2, o2, at2, fi, _, _, _, _}:
      %Equal.cong(Maybe<&2, Bk.Def>, Name(), m => Def.name.or(m), Some{Bk.Def{k, T2, v2, o2}}, Some{Bk.Def{n, T, v, o}},
        (%at2 : {_ == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}; at)) :
        {Lv.Book.index(ds, _) == Some{i} : Maybe<&2, Nat>}
      fi

def firsts(+ds: Defs(), rest: Defs(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, ks: Sp.Knowns(ds, i, rest)) -> Firsts(ds, i, rest):
  match rest ks:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{x, more}:
      Sp.And{first(ds, i, k, T, v, o, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), Hp.of_known(ds, i, x)), firsts(ds, r, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), more)}

# Then each name has at most one
# ------------------------------

# the first def of the name k is before the index i, so no def from there on has the name
def none_after(+ds: Defs(), rest: Defs(), +i: Nat, +k: Name(), +m: Nat, +hk: {Lv.Book.index(ds, k) == Some{m} : Maybe<&2, Nat>}, +lt: K.Yes(Nat.is_lt(m, i)), fs: Firsts(ds, i, rest)) -> {Sl.Defs.count(rest, k) == 0n : Nat}:
  match rest fs:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+n, +T, _, _}, +r} Sp.And{hn, more}:
      By.bool.of(Sd.Name.is_eq(n, k), b => {Te.if.count(b, r, k) == 0n : Nat}, eb => (+hn2 : {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>} = (%Np.name.eq(n, k, eb) : {Lv.Book.index(ds, _) == Some{i} : Maybe<&2, Nat>}; hn); +mi : {m == i : Nat} = Equal.cong(Maybe<&2, Nat>, Nat, x => By.maybe(Nat, x, m2 => Nat, 0n, n2 => n2), Some{m}, Some{i}, (%hk : {_ == Some{i} : Maybe<&2, Nat>}; hn2)); K.ff({1n+Sl.Defs.count(r, k) == 0n : Nat}, (%A1.lt.self(i) : {_ == True{} : Bool}; (%mi : K.Yes(Nat.is_lt(_, i)); lt)))), eb => none_after(ds, r, 1n+i, k, m, hk, K.lt.succ(m, i, lt), more))

def Is.some(m: Maybe<Bk.Def>) -> Data:
  K.Yes(Maybe.is_some(&1, Bk.Def, m))

def one(+ds: Defs(), rest: Defs(), +i: Nat, +k: Name(), fs: Firsts(ds, i, rest), there: Is.some(Ev.Book.get(rest, k))) -> {Sl.Defs.count(rest, k) == 1n : Nat}:
  match rest fs:
    case Nil{} _:
      K.ff({0n == 1n : Nat}, there)
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Sp.And{hn, +more}:
      By.bool.of(Sd.Name.is_eq(n, k), b2 => @there2: Is.some(Ev.Book.get.if(b2, Bk.Def{n, T, v, o}, Ev.Book.get(r, k))) -> {Te.if.count(b2, r, k) == 1n : Nat}, eb => there2 => (%none_after(ds, r, 1n+i, k, i, (%Np.name.eq(n, k, eb) : {Lv.Book.index(ds, _) == Some{i} : Maybe<&2, Nat>}; hn), A1.lt.next(i), more) : {1n+Sl.Defs.count(r, k) == 1n+_ : Nat}; {==}), eb => there2 => one(ds, r, 1n+i, k, more, there2))(there)

# The part has all defs of its names
# ----------------------------------

def keep_step(b: Bool, h: Bool, +ks: Names(), +n: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), +eb: {Sd.Name.is_eq(n, k) == b : Bool}, eh: {Th.Names.has(ks, n) == h : Bool}, hk: K.Yes(Th.Names.has(ks, k)),
  ih: {Sl.Defs.count(D.Defs.keep(r, ks), k) == Sl.Defs.count(r, k) : Nat}) -> {Sl.Defs.count(Te.if.Def(h, n, T, v, o, r, ks), k) == Te.if.count(b, r, k) : Nat}:
  match b h:
    case b True{}:
      %eb : {Sl.Defs.count.if(Sd.Name.is_eq(n, k), Sl.Defs.count(D.Defs.keep(r, ks), k)) == Sl.Defs.count.if(_, Sl.Defs.count(r, k)) : Nat}
      Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(n, k), x), Sl.Defs.count(D.Defs.keep(r, ks), k), Sl.Defs.count(r, k), ih)
    case False{} False{}:
      ih
    case True{} False{}:
      K.ff({Sl.Defs.count(D.Defs.keep(r, ks), k) == 1n+Sl.Defs.count(r, k) : Nat},
        (%eh : {_ == b : Bool}; (%Equal.sym(Name(), n, k, Np.name.eq(n, k, eb)) : {Th.Names.has(ks, _) == b : Bool}; hk)))

def keep_count(ds: Defs(), +ks: Names(), +k: Name(), +hk: K.Yes(Th.Names.has(ks, k))) -> {Sl.Defs.count(D.Defs.keep(ds, ks), k) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      keep_step(Sd.Name.is_eq(n, k), Th.Names.has(ks, n), ks, n, k, T, v, o, r, {==}, {==}, hk, keep_count(r, ks, k, hk))

# the def k of a good part is there once in the book
def piece_one(+ds: Defs(), +ks: Names(), +k: Name(), +hk: K.Yes(Th.Names.has(ks, k)), hn: F.Named(ds, k), g: Sp.Piece<ks, D.Defs.keep(ds, ks)>) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  match g:
    case Sp.Piece{_, all}:
      +part = D.Defs.keep(ds, ks)
      %keep_count(ds, ks, k, hk) : {_ == 1n : Nat}
      one(part, part, 0n, k, firsts(part, part, 0n, Pa.drop_zero(part), all), F.keep_named(ds, ks, k, hk, hn))

# Other bodies for the opaque defs
# --------------------------------

# the book es has other bodies for some opaque defs, and the opaque defs stay proven. Then the def k is proven there
def Stays(+ds: Defs(), +k: Name()) -> Type:
  @es: Defs() -> L.Defs.Resealed(ds, es) -> W.Seals.Stay(es, ds, es) -> W.Found.Def(es, k)

def same_names(ds: Defs(), es: Defs(), h: L.Defs.Resealed(ds, es)) -> {Sl.Defs.names(ds) == Sl.Defs.names(es) : Names()}:
  match ds es h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} h:
      Empty.absurd({ds == Sl.Defs.names(es) : Names()}, h)
    case Con{_, _} Nil{} h:
      Empty.absurd({Sl.Defs.names(ds) == es : Names()}, h)
    case Con{Bk.Def{+k, _, _, _}, +rest} Con{Bk.Def{_, _, _, _}, +more} Tuple{ek, Tuple{_, Tuple{_, Tuple{_, h}}}}:
      %ek : {Con{k, Sl.Defs.names(rest)} == Con{_, Sl.Defs.names(more)} : Names()}
      %same_names(rest, more, h) : {Con{k, Sl.Defs.names(rest)} == Con{k, _} : Names()}
      {==}

def same_count(+ds: Defs(), +es: Defs(), +k: Name(), h: L.Defs.Resealed(ds, es)) -> {Sl.Defs.count(ds, k) == Sl.Defs.count(es, k) : Nat}:
  %Equal.sym(Nat, Sl.Defs.count(ds, k), Oe.Count(Sl.Defs.names(ds), k), Oe.count_names(ds, k)) : {_ == Sl.Defs.count(es, k) : Nat}
  %Equal.sym(Nat, Sl.Defs.count(es, k), Oe.Count(Sl.Defs.names(es), k), Oe.count_names(es, k)) : {Oe.Count(Sl.Defs.names(ds), k) == _ : Nat}
  %same_names(ds, es, h) : {Oe.Count(Sl.Defs.names(ds), k) == Oe.Count(_, k) : Nat}
  {==}

def seal_if(b: Bool, o: Bool, +ds: Defs(), -es: Defs(), +ks: Names(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -r: Defs(), +g: Sp.Piece<ks, D.Defs.keep(ds, ks)>, eb: {Th.Names.has(ks, k) == b : Bool}, hn: K.Yes(Te.has.names(ds, k)),
  st: W.Seal.Stays(o, ds, es, k), ih: Sl.Goals.Proven(es, Sf.Opaques(r))) -> Sl.Goals.Proven(es, Sf.Opaques(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r))):
  match b o st:
    case True{} True{} st:
      Tuple{st(Hp.piece_proven(ds, ks, k, eb, (%Equal.sym(Bool, Te.is_some.of2(ds, k), Te.has.names(ds, k), Kp.get_named(ds, k)) : K.Yes(_); hn), g)), ih}
    case True{} False{} _:
      ih
    case False{} _ _:
      ih

# the opaque defs of the part are proven in es
def seals(fs: Defs(), gs: Defs(), +ds: Defs(), -es: Defs(), +ks: Names(), +g: Sp.Piece<ks, D.Defs.keep(ds, ks)>, +hw: K.Yes(Te.within.names2(fs, ds)), rs: L.Defs.Resealed(fs, gs), st: W.Seals.Stay(gs, ds, es)) -> Sl.Goals.Proven(es, Sf.Opaques(D.Defs.keep(fs, ks))):
  match fs gs rs st:
    case Nil{} _ _ _:
      Unit{}
    case Con{_, _} Nil{} rs _:
      Empty.absurd(Sl.Goals.Proven(es, Sf.Opaques(D.Defs.keep(fs, ks))), rs)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Con{Bk.Def{j, U, _, p}, more} Tuple{ek, Tuple{_, Tuple{eo, Tuple{_, rs}}}} Tuple{st, sts}:
      seal_if(Th.Names.has(ks, k), o, ds, es, ks, k, T, v, D.Defs.keep(rest, ks), g, {==}, K.and.l(Te.has.names(ds, k), Te.within.names2(rest, ds), hw),
        (%Equal.sym(Name(), k, j, ek) : W.Seal.Stays(o, ds, es, _); %Equal.sym(Bool, o, p, eo) : W.Seal.Stays(_, ds, es, j); st),
        seals(rest, more, ds, es, ks, g, K.and.r(Te.has.names(ds, k), Te.within.names2(rest, ds), hw), rs, sts))

# The def k of a found
# --------------------

# A closed part
# -------------

# in each closed part of ds that has the name k, the def k is proven, and it is the only one of its name
def Parts(+ds: Defs(), +k: Name()) -> Type:
  @+cs: Names() -> K.Yes(Th.Names.has(cs, k)) -> K.Yes(Te.within.keep(ds, cs)) -> W.Found.Def(D.Defs.keep(ds, cs), k)

def part_found(+ds: Defs(), +cs: Names(), +k: Name(), +hk: K.Yes(Th.Names.has(cs, k)), once: {Sl.Defs.count(ds, k) == 1n : Nat}, p: D.Proven<D.Defs.keep(ds, cs), k>) -> W.Found.Def(D.Defs.keep(ds, cs), k):
  Tuple{p, (%Equal.sym(Nat, Sl.Defs.count(D.Defs.keep(ds, cs), k), Sl.Defs.count(ds, k), keep_count(ds, cs, k, hk)) : {_ == 1n : Nat}; once)}

type One<-ds: Defs(), -k: Name()> is Type:
  One{c: {Sl.Defs.count(ds, k) == 1n : Nat}, st: Stays(ds, k), pt: Parts(ds, k)}

type Proven<-ds: Defs(), -k: Name()> is Type:
  Proven{one: W.Found.Def(ds, k), st: Stays(ds, k), pt: Parts(ds, k)}

def Proven.def(-ds: Defs(), -k: Name(), x: Proven<ds, k>) -> W.Found.Def(ds, k):
  match x:
    case Proven{one, _, _}:
      one

def Proven.stays(-ds: Defs(), -k: Name(), x: Proven<ds, k>) -> Stays(ds, k):
  match x:
    case Proven{_, st, _}:
      st

def Proven.parts(-ds: Defs(), -k: Name(), x: Proven<ds, k>) -> Parts(ds, k):
  match x:
    case Proven{_, _, pt}:
      pt

# A def of the core that stays
# ----------------------------
#
# The core got the whole book, so a def that is not opaque stays good with other bodies for the opaque ones (the core's
# Law.Seals), and an opaque one stays proven as the book es says

def Got.flag(m: Maybe<&2, Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, _, _, o}}:
      o
    case None{}:
      False{}

def flag.of2(ds: List<&2, Bk.Def>, i: Nat) -> Bool:
  Got.flag(List.get(&2, Bk.Def, ds, i))


# the def at the index i of es has the name and the flag of the one of ds
def same_at(ds: Defs(), es: Defs(), i: Nat, h: L.Defs.Resealed(ds, es)) -> Sigma<{He.at.of2(ds, i) == He.at.of2(es, i) : Name()}, _ =>
  {flag.of2(ds, i) == flag.of2(es, i) : Bool}>:
  match ds es i h:
    case Nil{} Nil{} _ _:
      Tuple{{==}, {==}}
    case Nil{} Con{_, _} _ h:
      Empty.absurd(Sigma<{He.at.of2(ds, i) == He.at.of2(es, i) : Name()}, _ => {flag.of2(ds, i) == flag.of2(es, i) : Bool}>, h)
    case Con{_, _} Nil{} _ h:
      Empty.absurd(Sigma<{He.at.of2(ds, i) == He.at.of2(es, i) : Name()}, _ => {flag.of2(ds, i) == flag.of2(es, i) : Bool}>, h)
    case Con{Bk.Def{_, T, _, _}, _} Con{Bk.Def{_, U, _, _}, _} 0n Tuple{ek, Tuple{_, Tuple{eo, Tuple{_, _}}}}:
      Tuple{ek, eo}
    case Con{Bk.Def{_, T, _, _}, rest} Con{Bk.Def{_, U, _, _}, more} 1n+q Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}:
      same_at(rest, more, q, h)

def name_same(-ds: Defs(), -es: Defs(), -i: Nat, x: Sigma<{He.at.of2(ds, i) == He.at.of2(es, i) : Name()}, _ =>
  {flag.of2(ds, i) == flag.of2(es, i) : Bool}>) -> {He.at.of2(ds, i) == He.at.of2(es, i) : Name()}:
  match x:
    case Tuple{a, _}:
      a

def flag_same(-ds: Defs(), -es: Defs(), -i: Nat, x: Sigma<{He.at.of2(ds, i) == He.at.of2(es, i) : Name()}, _ =>
  {flag.of2(ds, i) == flag.of2(es, i) : Bool}>) -> {flag.of2(ds, i) == flag.of2(es, i) : Bool}:
  match x:
    case Tuple{_, b}:
      b

# what es says of the def at the index i of fs
def stay_at(fs: Defs(), i: Nat, -ds: Defs(), -es: Defs(), st: W.Seals.Stay(fs, ds, es)) -> W.Seal.Stays(flag.of2(fs, i), ds, es, He.at.of2(fs, i)):
  match fs i st:
    case Nil{} _ _:
      Unit{}
    case Con{Bk.Def{_, T, _, _}, _} 0n Tuple{x, _}:
      x
    case Con{Bk.Def{k, T, _, _}, rest} 1n+q Tuple{_, more}:
      stay_at(rest, q, ds, es, more)

# a good def of es, at the index i, of the name k
def good_proven(+es: Defs(), +i: Nat, +k: Name(), g: I.Good<es, i>, en: {He.at.of2(es, i) == k : Name()}) -> D.Proven<es, k>:
  match g:
    case I.Good{n, +T, +v, +o, +at, +fi, +pT, +pv, +ec, +lv}:
      +e : {n == k : Name()} = (%at : {He.Name.at(_) == k : Name()}; en)
      Hp.of_at(es, i, k, n, T, v, o, at, e, La.good_of(es, i, g))

def name_es(+ds: Defs(), +es: Defs(), +j: Nat, +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +g: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, +rs: L.Defs.Resealed(ds, es))
  -> {He.at.of2(es, j) == k : Name()}:
  Equal.sym(Name(), k, He.at.of2(es, j), (%g : {He.Name.at(_) == He.at.of2(es, j) : Name()}; name_same(ds, es, j, same_at(ds, es, j, rs))))

def stays_call(-ds: Defs(), -es: Defs(), -k: Name(), f: W.Seal.Stays(True{}, ds, es, k), p: D.Proven<ds, k>) -> D.Proven<es, k>:
  f(p)

def stood_once(-ds: Defs(), -k: Name(), -s: Nm.Trie<Bool>, x: Sp.Stood<ds, k, s>) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  match x:
    case Sp.Stood{_, _, _, _, _, _, _, _, once, _}:
      once

# at the index of the def of k, what the core that stays said of it is known
def kept_walk(+ds: Defs(), rest: Defs(), +i: Nat, +k: Name(), +e: {Pa.drop(ds, i) == rest : Defs()},
  m: K.Yes(Te.is_some.of2(rest, k)), +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>, +hn: F.Named(ds, k)) -> One<ds, k>:
  match rest:
    case Nil{}:
      K.ff(One<ds, k>, m)
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      -t1 = List.get(&2, Bk.Def, ds, i)
      By.bool.of(Sd.Name.is_eq(n, k), b => @m3: K.Yes(Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k)))) -> One<ds, k>, +eb => m3 => (+en : {n == k : Name()} = Np.name.eq(n, k, eb); +at = Pp.drop_get(ds, i, Bk.Def{n, T, v, o}, r, e); +g : {t1 == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>} = (%en : {t1 == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; at); +kn = Ok.stood_known(ds, i, k, Bk.Def{n, T, v, o}, s, en, at, x); +once = stood_once(ds, k, s, x); One{once, +es => +rs => st => Tuple{By.bool(o, o2 => @+g2: {t1 == Some{Bk.Def{k, T, v, o2}} : Maybe<&2, Bk.Def>} -> D.Proven<es, k>, +g2 => stays_call(ds, es, k, (%name_es(ds, es, i, k, T, v, True{}, g2, rs) : W.Seal.Stays(True{}, ds, es, _); %Equal.sym(Bool, True{}, flag.of2(es, i), (%g2 : {Got.flag(_) == flag.of2(es, i) : Bool}; flag_same(ds, es, i, same_at(ds, es, i, rs)))) : W.Seal.Stays(_, ds, es, He.at.of2(es, i)); stay_at(es, i, ds, es, st)), F.kept_proven(ds, k, s, x, hn)), +g2 => (+ef : K.No(Ss.Def.flag(ds, i)) = Equal.cong(Maybe<&2, Bk.Def>, Bool, m2 => Ss.Got.flag(m2), t1, Some{Bk.Def{k, T, v, False{}}}, g2); good_proven(es, i, k, He.fact(Ss.Sealed(ds), es, Sb.heads(ds, es, rs), i, Sf.good_sealed(ds, i, ef, kn)), name_es(ds, es, i, k, T, v, False{}, g2, rs))))(g), (%same_count(ds, es, k, rs) : {_ == 1n : Nat}; once)}, +cs => +hk => hw => part_found(ds, cs, k, hk, once, Pt.proven(ds, i, k, n, T, v, o, en, at, kn, cs, hk, hw))}), eb => m3 => kept_walk(ds, r, 1n+i, k, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), m3, s, x, hn))(m)

def piece_stays(+ds: Defs(), +ks: Names(), +k: Name(), +hk: K.Yes(Th.Names.has(ks, k)), +hn: F.Named(ds, k), +g: Sp.Piece<ks, D.Defs.keep(ds, ks)>, +es: Defs(), +rs: L.Defs.Resealed(ds, es), st: W.Seals.Stay(es, ds, es)) -> W.Found.Def(es, k):
  Tuple{
    Sf.stays(ds, es, ks, k, hk,
      (%same_names(ds, es, rs) : K.Yes(Th.Names.has(_, k)); %Kp.get_named(ds, k) : K.Yes(_); hn), rs, g,
      seals(ds, es, ds, es, ks, g, Pb.within_self(Sl.Defs.names(ds)), rs, st)),
    (%same_count(ds, es, k, rs) : {_ == 1n : Nat}; piece_one(ds, ks, k, hk, hn, g))}

def kept_one(+ds: Defs(), +k: Name(), +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>, +h: F.Named(ds, k)) -> One<ds, k>:
  kept_walk(ds, ds, 0n, k, Pa.drop_zero(ds), h, s, x, h)

def home_one(+i: D.Instance, +w: List<&2, Bk.Term>, +j: Name(), x: F.Home<i, w, j>, +h: F.Named(D.Instance.fill(i, w), j)) -> One<D.Instance.fill(i, w), j>:
  match x:
    case F.Home.one{+s, y}:
      kept_one(D.Instance.fill(i, w), j, s, y, h)
    case F.Home{V.Part{+ks, _}, has, Sp.And{+em, +g}}:
      +ds = D.Instance.fill(i, w)
      +hk : K.Yes(Th.Names.has(ks, j)) = (%Ck.marks(ks, j) : K.Yes(_); %em : K.Yes(Y.Marks.has(j, _)); has)
      +once = piece_one(ds, ks, j, hk, h, g)
      One{once, +es => +rs => st => piece_stays(ds, ks, j, hk, h, g, es, rs, st),
        +cs => +hc => +hw => part_found(ds, cs, j, hc, once, Pt.piece_proven(ds, ks, j, hk, h, g, cs, hc, hw))}

# What a page says
# ----------------

# the question q asks that the def k is proven
def Wants(q: D.Question, k: Name()) -> Data:
  {D.tag(q, D.Position{k, D.Claim.Proven{}}) == Contract.Obey{} : Contract.Tag}

# the question asks for the def k, so k is one of its goals
def goal_of(+ks: Names(), +k: Name(), -t: Contract.Tag, a: F.Asks<ks, D.Position{k, D.Claim.Proven{}}, t>, et: {t == Contract.Obey{} : Contract.Tag}) -> K.Yes(Th.Names.has(ks, k)):
  match a:
    case F.Asks.none{e}:
      K.ff(K.Yes(Th.Names.has(ks, k)), Equal.cong(Contract.Tag, Bool, x => F.Tag.is_goal(D.Position{k, D.Claim.Proven{}}, x), Contract.Ignore{}, Contract.Obey{}, (%et : {Contract.Ignore{} == _ : Contract.Tag}; e)))
    case F.Asks.goal{+j, ep, _, h}:
      %ep : K.Yes(Th.Names.has(ks, F.Position.k(_)))
      h

def known_has(asked: List<&2, D.Asked>, +names: Names(), +k: Name(), +h: K.Yes(Sl.Asked.Known(asked, names)), e: {D.Asked.tag(asked, D.Position{k, D.Claim.Proven{}}, Contract.Ignore{}) == Contract.Obey{} : Contract.Tag}) -> K.Yes(Th.Names.has(names, k)):
  match asked:
    case Nil{}:
      K.ff(K.Yes(Th.Names.has(names, k)), Equal.cong(Contract.Tag, Bool, x => F.Tag.is_goal(D.Position{k, D.Claim.Proven{}}, x), Contract.Ignore{}, Contract.Obey{}, e))
    case Con{D.Asked{D.Position{+j, +c}, +t}, +rest}:
      +t1: D.Position = D.Position{k, D.Claim.Proven{}}
      By.bool.of(D.Position.is_eq(D.Position{j, c}, t1), b => @e2: {D.Asked.tag.if(b, t, D.Asked.tag(rest, t1, Contract.Ignore{})) == Contract.Obey{} : Contract.Tag} -> K.Yes(Th.Names.has(names, k)), eb => e2 => (%F.position_eq(D.Position{j, c}, t1, eb) : K.Yes(Th.Names.has(names, F.Position.k(_))); K.and.l(Th.Names.has(names, j), Sl.Asked.Known(rest, names), h)), eb => e2 => known_has(rest, names, k, K.and.r(Th.Names.has(names, j), Sl.Asked.Known(rest, names), h), e2))(e)

# a question with goals asks nothing of what it does not name
def rest_ignored(m: Maybe<&2, V.Misnamed>, +asked: List<&2, D.Asked>, r: Contract.Tag, +ks: Names(), e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}) -> {r == Contract.Ignore{} : Contract.Tag}:
  match m r:
    case Some{+m} +r:
      F.not_goals({r == Contract.Ignore{} : Contract.Tag}, V.Ask.bad{m}, ks, e, {==})
    case None{} Contract.Ignore{}:
      {==}
    case None{} Contract.Obey{}:
      F.not_goals({r == Contract.Ignore{} : Contract.Tag}, V.Ask.open{V.Asked.other(asked), r}, ks, e, {==})
    case None{} Contract.Break{}:
      F.not_goals({r == Contract.Ignore{} : Contract.Tag}, V.Ask.open{V.Asked.other(asked), r}, ks, e, {==})

def question_has(q: D.Question, +i: D.Instance, -w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +k: Name(), ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, +v: F.Valid<i, q, w>, eq: Wants(q, k)) -> K.Yes(Th.Names.has(Te.names.book(i), k)):
  match q v:
    case D.Question{+asked, +r} +v:
      known_has(asked, Te.names.book(i), k, Bo.valid_known(q, i, w, v), (%rest_ignored(V.Asked.bad(asked, names), asked, r, ks, ea) : {D.Asked.tag(asked, D.Position{k, D.Claim.Proven{}}, _) == Contract.Obey{} : Contract.Tag}; eq))

def valid_has(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +v: F.Valid<i, q, w>, +k: Name(), eq: Wants(q, k)) -> F.Named(D.Instance.fill(i, w), k):
  match v:
    case F.Valid{+names, _, +ks, _, _, _, _, _, +ea, _, _, _, _}:
      +t1 = D.Instance.fill(i, w)
      %Equal.sym(Bool, Maybe.is_some(&1, Bk.Def, Ev.Book.get(t1, k)), Th.Names.has(Sl.Defs.names(t1), k), Kp.get_named(t1, k)) : K.Yes(_)
      %Equal.sym(Names(), Sl.Defs.names(t1), Te.names.book(i), Fk.names_filled(i, w)) : K.Yes(Th.Names.has(_, k))
      question_has(q, i, w, names, ks, k, ea, v, eq)

# in the world of a found, a def that the question asks for is there once, and stays proven
def valid_one(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +v: F.Valid<i, q, w>, +k: Name(), +eq: Wants(q, k)) -> One<D.Instance.fill(i, w), k>:
  match v:
    case F.Valid{+names, _, +ks, +x, +sf, +ps, +os, +fs, +ea, +all, +okp, +oko, +okf}:
      +hn = valid_has(i, q, w, v, k, eq)
      home_one(i, w, k, F.home_of(i, w, x, sf, ps, os, fs, ks, k, goal_of(ks, k, D.tag(q, D.Position{k, D.Claim.Proven{}}), F.question(q, names, ks, D.Position{k, D.Claim.Proven{}}, ea), eq), hn, okp, oko, okf, all), hn)

def World() -> Data:
  List<&2, Bk.Term>

def found_one(+i: D.Instance, +q: D.Question, +room: Bool, +w: World(), x: F.Found<i, q, room, Some{w}>, +k: Name(), eq: Wants(q, k)) -> One<D.Instance.fill(i, w), k>:
  match x:
    case F.Found{+u, +v, _, et}:
      valid_one(i, q, w, (%By.bool(room, room2 => @e: {V.Told.of(room2, u) == Some{w} : Maybe<&2, World()>} -> {u == w : World()}, e => Equal.cong(Maybe<&2, World()>, World(), m => By.maybe(World(), m, m2 => World(), Nil{}, w2 => w2), Some{u}, Some{w}, e), e => K.ff({u == w : World()}, (%e : {Maybe.is_some(&2, World(), None{}) == Maybe.is_some(&2, World(), _) : Bool}; {==})))(et) : F.Valid<i, q, _>; v), k, eq)

def Question.or(m: Maybe<&1, D.Question>, q: D.Question) -> D.Question:
  match m:
    case Some{x}:
      x
    case None{}:
      q

def of_one(-batch: List<&2, D.Question>, +c: V.Compiled, +i: D.Instance, +room: Bool, -at: Nat, +w: World(), r: Sp.Represents(c, i), o: Rw.Of<batch, c, room, at, V.Say.found{Some{w}}>,
  +q: D.Question, hq: P.At(batch, at, q), +k: Name(), eq: Wants(q, k)) -> One<D.Instance.fill(i, w), k>:
  match o:
    case Rw.Of{+q2, eq2, ey}:
      +same : {q == q2 : D.Question} = Equal.cong(Maybe<&1, D.Question>, D.Question, m => Question.or(m, q), Some{q}, Some{q2}, (%hq : {_ == Some{q2} : Maybe<&1, D.Question>}; eq2))
      found_one(i, q2, room, w, F.found(c, i, q2, room, Some{w}, ey, r), k, (%same : Wants(_, k); eq))

# The law
# -------

def Once.Of(s: Sl.Solver(), +i: D.Instance, +batch: List<&2, D.Question>, solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>) -> Type:
  match solved:
    case Contract.Solved{page, _, _, _}:
      @at: Nat -> @w: World() -> Contract.Solver.Witnesses(D.domain(), s, page, at, w) ->
        @q: D.Question -> {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>} ->
          @k: Name() -> {D.tag(q, D.Position{k, D.Claim.Proven{}}) == Contract.Obey{} : Contract.Tag} ->
            One<D.Instance.fill(i, w), k>

# On each page of each session, a def that a question asks for and that is found is the only one of its name, and stays proven
def Law.Only(s: Sl.Solver()) -> Type:
  @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict ->
    @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) ->
      @fuel: U32 -> @limits: Contract.Limits ->
        Once.Of(s, i, batch, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, session, fuel, limits))

def page_one(+m: Nat, +batch: List<&2, D.Question>, +next: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, r: Sp.Represents(c, i), +at: Nat, +w: World(),
  g: Sp.Witnesses<V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at, w>, +q: D.Question, hq: P.At(batch, at, q), +k: Name(), eq: Wants(q, k)) -> One<D.Instance.fill(i, w), k>:
  match g:
    case Sp.Witnesses{e}:
      of_one(batch, c, i, room, at, w, r, Rw.of_page(m, batch, next, at, c, room, V.Say.found{Some{w}}, e), q, hq, k, eq)

def law_only(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Law.Only(Sp.solver(~X, ~make, ~edit, ~propose, ~steps)):
  +i => +batch => implied => s => h => +fuel => +limits =>
    Wt.page.of(~X, ~Mak.Maker{make, edit, propose, steps}, s, i, batch, implied, h, fuel, limits, x => Once.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), i, batch, x), c => again => next => r => n => +c2 => fuel2 => went => s2 => done => n2 => st2 => at => w => g => q => hq => k => eq =>
        page_one(P.Limits.m(limits), batch, next, c2, i, P.Limits.room(limits), Bo.went_ok(i, c, fuel, c2, fuel2, went), at, w, g, q, hq, k, eq))
