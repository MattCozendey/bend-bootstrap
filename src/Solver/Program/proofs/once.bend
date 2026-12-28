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
import ../../../Compiler/shared/wasm/kit.bend as K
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

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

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
        Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{k, T2, v2, o2}}, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{n, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k, T2, v2, o2}}, at2), at)) :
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

def lt_self(n: Nat) -> Not(Nat.is_lt(n, n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt_self(p)

def lt_succ(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt_succ(p)

def lt_next(m: Nat, n: Nat, h: {Nat.is_lt(m, n) == True{} : Bool}) -> {Nat.is_lt(m, 1n+n) == True{} : Bool}:
  match m n:
    case 0n _:
      {==}
    case 1n+a 0n:
      K.ff({Nat.is_lt(1n+a, 1n) == True{} : Bool}, h)
    case 1n+a 1n+b:
      lt_next(a, b, h)

def Index.or(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      n
    case None{}:
      0n

def other_step(b: Bool, +ds: Defs(), +n: Name(), +k: Name(), +m: Nat, +i: Nat, -c: Nat, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hk: {Lv.Book.index(ds, k) == Some{m} : Maybe<&2, Nat>}, lt: {Nat.is_lt(m, i) == True{} : Bool},
  hn: {Lv.Book.index(ds, n) == Some{i} : Maybe<&2, Nat>}, ih: {c == 0n : Nat}) -> {Sl.Defs.count.if(b, c) == 0n : Nat}:
  match b:
    case True{}:
      +hn2 : {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>} = (%Np.name.eq(n, k, eb) : {Lv.Book.index(ds, _) == Some{i} : Maybe<&2, Nat>}; hn)
      +mi : {m == i : Nat} = Equal.cong(Maybe<&2, Nat>, Nat, x => Index.or(x), Some{m}, Some{i}, Equal.trans(Maybe<&2, Nat>, Some{m}, Lv.Book.index(ds, k), Some{i}, Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, k), Some{m}, hk), hn2))
      K.ff({1n+c == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(i, i), True{}, Equal.sym(Bool, Nat.is_lt(i, i), False{}, lt_self(i)), (%mi : {Nat.is_lt(_, i) == True{} : Bool}; lt)))
    case False{}:
      ih

# the first def of the name k is before the index i, so no def from there on has the name
def none_after(+ds: Defs(), rest: Defs(), +i: Nat, +k: Name(), +m: Nat, +hk: {Lv.Book.index(ds, k) == Some{m} : Maybe<&2, Nat>}, +lt: {Nat.is_lt(m, i) == True{} : Bool}, fs: Firsts(ds, i, rest)) -> {Sl.Defs.count(rest, k) == 0n : Nat}:
  match rest fs:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Sp.And{hn, more}:
      other_step(Sd.Name.is_eq(n, k), ds, n, k, m, i, Sl.Defs.count(r, k), {==}, hk, lt, hn, none_after(ds, r, 1n+i, k, m, hk, lt_next(m, i, lt), more))

def Is.some(m: Maybe<Bk.Def>) -> Data:
  {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool}

def one_step(b: Bool, +ds: Defs(), +n: Name(), +k: Name(), +i: Nat, +r: Defs(), -d: Bk.Def, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Lv.Book.index(ds, n) == Some{i} : Maybe<&2, Nat>}, more: Firsts(ds, 1n+i, r),
  there: Is.some(Ev.Book.get.if(b, d, Ev.Book.get(r, k))), ih: Firsts(ds, 1n+i, r) -> Is.some(Ev.Book.get(r, k)) -> {Sl.Defs.count(r, k) == 1n : Nat}) -> {Sl.Defs.count.if(b, Sl.Defs.count(r, k)) == 1n : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, x => 1n+x, Sl.Defs.count(r, k), 0n, none_after(ds, r, 1n+i, k, i, (%Np.name.eq(n, k, eb) : {Lv.Book.index(ds, _) == Some{i} : Maybe<&2, Nat>}; hn), lt_succ(i), more))
    case False{}:
      ih(more, there)

def one(+ds: Defs(), rest: Defs(), +i: Nat, +k: Name(), fs: Firsts(ds, i, rest), there: Is.some(Ev.Book.get(rest, k))) -> {Sl.Defs.count(rest, k) == 1n : Nat}:
  match rest fs:
    case Nil{} _:
      K.ff({0n == 1n : Nat}, there)
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Sp.And{hn, more}:
      one_step(Sd.Name.is_eq(n, k), ds, n, k, i, r, Bk.Def{n, T, v, o}, {==}, hn, more, there, a => b => one(ds, r, 1n+i, k, a, b))

# The part has all defs of its names
# ----------------------------------

def keep_step(b: Bool, h: Bool, +ks: Names(), +n: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), +eb: {Sd.Name.is_eq(n, k) == b : Bool}, eh: {Th.Names.has(ks, n) == h : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool},
  ih: {Sl.Defs.count(D.Defs.keep(r, ks), k) == Sl.Defs.count(r, k) : Nat}) -> {Sl.Defs.count(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)), k) == Sl.Defs.count.if(b, Sl.Defs.count(r, k)) : Nat}:
  match b h:
    case b True{}:
      %eb : {Sl.Defs.count.if(Sd.Name.is_eq(n, k), Sl.Defs.count(D.Defs.keep(r, ks), k)) == Sl.Defs.count.if(_, Sl.Defs.count(r, k)) : Nat}
      Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(n, k), x), Sl.Defs.count(D.Defs.keep(r, ks), k), Sl.Defs.count(r, k), ih)
    case False{} False{}:
      ih
    case True{} False{}:
      K.ff({Sl.Defs.count(D.Defs.keep(r, ks), k) == 1n+Sl.Defs.count(r, k) : Nat},
        Equal.trans(Bool, False{}, Th.Names.has(ks, n), True{}, Equal.sym(Bool, Th.Names.has(ks, n), False{}, eh), (%Equal.sym(Name(), n, k, Np.name.eq(n, k, eb)) : {Th.Names.has(ks, _) == True{} : Bool}; hk)))

def keep_count(ds: Defs(), +ks: Names(), +k: Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}) -> {Sl.Defs.count(D.Defs.keep(ds, ks), k) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      keep_step(Sd.Name.is_eq(n, k), Th.Names.has(ks, n), ks, n, k, T, v, o, r, {==}, {==}, hk, keep_count(r, ks, k, hk))

# the def k of a good part is there once in the book
def piece_one(+ds: Defs(), +ks: Names(), +k: Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}, hn: F.Named(ds, k), g: Sp.Piece<ks, D.Defs.keep(ds, ks)>) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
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
    case Nil{} Con{d, more} h:
      Empty.absurd({Nil{} == Sl.Defs.names(Con{d, more}) : Names()}, h)
    case Con{d, rest} Nil{} h:
      Empty.absurd({Sl.Defs.names(Con{d, rest}) == Nil{} : Names()}, h)
    case Con{Bk.Def{+k, _, _, _}, +rest} Con{Bk.Def{j, _, _, _}, +more} Tuple{ek, Tuple{_, Tuple{_, Tuple{_, h}}}}:
      %ek : {Con{k, Sl.Defs.names(rest)} == Con{_, Sl.Defs.names(more)} : Names()}
      Equal.cong(Names(), Names(), x => Con{k, x}, Sl.Defs.names(rest), Sl.Defs.names(more), same_names(rest, more, h))

def same_count(+ds: Defs(), +es: Defs(), +k: Name(), h: L.Defs.Resealed(ds, es)) -> {Sl.Defs.count(ds, k) == Sl.Defs.count(es, k) : Nat}:
  %Equal.sym(Nat, Sl.Defs.count(ds, k), Oe.Count(Sl.Defs.names(ds), k), Oe.count_names(ds, k)) : {_ == Sl.Defs.count(es, k) : Nat}
  %Equal.sym(Nat, Sl.Defs.count(es, k), Oe.Count(Sl.Defs.names(es), k), Oe.count_names(es, k)) : {Oe.Count(Sl.Defs.names(ds), k) == _ : Nat}
  Equal.cong(Names(), Nat, x => Oe.Count(x, k), Sl.Defs.names(ds), Sl.Defs.names(es), same_names(ds, es, h))

def named(+ds: Defs(), +k: Name(), h: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> F.Named(ds, k):
  %Equal.sym(Bool, Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)), Th.Names.has(Sl.Defs.names(ds), k), Kp.get_named(ds, k)) : {_ == True{} : Bool}
  h

def piece_proven(+ds: Defs(), +ks: Names(), +k: Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}, h: F.Named(ds, k), g: Sp.Piece<ks, D.Defs.keep(ds, ks)>) -> D.Proven<ds, k>:
  Hp.piece_proven(ds, ks, k, hk, h, g)

def seal_if(b: Bool, o: Bool, +ds: Defs(), -es: Defs(), +ks: Names(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -r: Defs(), +g: Sp.Piece<ks, D.Defs.keep(ds, ks)>, eb: {Th.Names.has(ks, k) == b : Bool}, hn: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool},
  st: W.Seal.Stays(o, ds, es, k), ih: Sl.Goals.Proven(es, Sf.Opaques(r))) -> Sl.Goals.Proven(es, Sf.Opaques(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r))):
  match b o st:
    case True{} True{} st:
      Tuple{st(piece_proven(ds, ks, k, eb, named(ds, k, hn), g)), ih}
    case True{} False{} _:
      ih
    case False{} _ _:
      ih

# the opaque defs of the part are proven in es
def seals(fs: Defs(), gs: Defs(), +ds: Defs(), -es: Defs(), +ks: Names(), +g: Sp.Piece<ks, D.Defs.keep(ds, ks)>, +hw: {Th.Names.within(Sl.Defs.names(fs), Sl.Defs.names(ds)) == True{} : Bool}, rs: L.Defs.Resealed(fs, gs), st: W.Seals.Stay(gs, ds, es)) -> Sl.Goals.Proven(es, Sf.Opaques(D.Defs.keep(fs, ks))):
  match fs gs rs st:
    case Nil{} _ _ _:
      Unit{}
    case Con{d, rest} Nil{} rs _:
      Empty.absurd(Sl.Goals.Proven(es, Sf.Opaques(D.Defs.keep(Con{d, rest}, ks))), rs)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Con{Bk.Def{j, U, w, p}, more} Tuple{ek, Tuple{_, Tuple{eo, Tuple{_, rs}}}} Tuple{st, sts}:
      seal_if(Th.Names.has(ks, k), o, ds, es, ks, k, T, v, D.Defs.keep(rest, ks), g, {==}, K.and.l(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)), hw),
        (%Equal.sym(Name(), k, j, ek) : W.Seal.Stays(o, ds, es, _); %Equal.sym(Bool, o, p, eo) : W.Seal.Stays(_, ds, es, j); st),
        seals(rest, more, ds, es, ks, g, K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)), hw), rs, sts))

def piece_stays(+ds: Defs(), +ks: Names(), +k: Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}, +hn: F.Named(ds, k), +g: Sp.Piece<ks, D.Defs.keep(ds, ks)>, +es: Defs(), +rs: L.Defs.Resealed(ds, es), st: W.Seals.Stay(es, ds, es)) -> W.Found.Def(es, k):
  Tuple{
    Sf.stays(ds, es, ks, k, hk,
      (%same_names(ds, es, rs) : {Th.Names.has(_, k) == True{} : Bool}; %Kp.get_named(ds, k) : {_ == True{} : Bool}; hn), rs, g,
      seals(ds, es, ds, es, ks, g, Pb.within_self(Sl.Defs.names(ds)), rs, st)),
    (%same_count(ds, es, k, rs) : {_ == 1n : Nat}; piece_one(ds, ks, k, hk, hn, g))}

# The def k of a found
# --------------------

# A closed part
# -------------

# in each closed part of ds that has the name k, the def k is proven, and it is the only one of its name
def Parts(+ds: Defs(), +k: Name()) -> Type:
  @+cs: Names() -> {Th.Names.has(cs, k) == True{} : Bool} -> {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool} -> W.Found.Def(D.Defs.keep(ds, cs), k)

def part_found(+ds: Defs(), +cs: Names(), +k: Name(), +hk: {Th.Names.has(cs, k) == True{} : Bool}, once: {Sl.Defs.count(ds, k) == 1n : Nat}, p: D.Proven<D.Defs.keep(ds, cs), k>) -> W.Found.Def(D.Defs.keep(ds, cs), k):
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

# the def at the index i of es has the name and the flag of the one of ds
def same_at(ds: Defs(), es: Defs(), i: Nat, h: L.Defs.Resealed(ds, es)) -> Sigma<{He.Name.at(List.get(&2, Bk.Def, ds, i)) == He.Name.at(List.get(&2, Bk.Def, es, i)) : Name()}, _ =>
  {Got.flag(List.get(&2, Bk.Def, ds, i)) == Got.flag(List.get(&2, Bk.Def, es, i)) : Bool}>:
  match ds es i h:
    case Nil{} Nil{} _ _:
      Tuple{{==}, {==}}
    case Nil{} Con{d, more} _ h:
      Empty.absurd(Sigma<{He.Name.at(List.get(&2, Bk.Def, Nil{}, i)) == He.Name.at(List.get(&2, Bk.Def, Con{d, more}, i)) : Name()}, _ => {Got.flag(List.get(&2, Bk.Def, Nil{}, i)) == Got.flag(List.get(&2, Bk.Def, Con{d, more}, i)) : Bool}>, h)
    case Con{d, rest} Nil{} _ h:
      Empty.absurd(Sigma<{He.Name.at(List.get(&2, Bk.Def, Con{d, rest}, i)) == He.Name.at(List.get(&2, Bk.Def, Nil{}, i)) : Name()}, _ => {Got.flag(List.get(&2, Bk.Def, Con{d, rest}, i)) == Got.flag(List.get(&2, Bk.Def, Nil{}, i)) : Bool}>, h)
    case Con{Bk.Def{k, T, v, o}, rest} Con{Bk.Def{j, U, w, p}, more} 0n Tuple{ek, Tuple{_, Tuple{eo, Tuple{_, _}}}}:
      Tuple{ek, eo}
    case Con{Bk.Def{k, T, v, o}, rest} Con{Bk.Def{j, U, w, p}, more} 1n+q Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}:
      same_at(rest, more, q, h)

def name_same(-ds: Defs(), -es: Defs(), -i: Nat, x: Sigma<{He.Name.at(List.get(&2, Bk.Def, ds, i)) == He.Name.at(List.get(&2, Bk.Def, es, i)) : Name()}, _ =>
  {Got.flag(List.get(&2, Bk.Def, ds, i)) == Got.flag(List.get(&2, Bk.Def, es, i)) : Bool}>) -> {He.Name.at(List.get(&2, Bk.Def, ds, i)) == He.Name.at(List.get(&2, Bk.Def, es, i)) : Name()}:
  match x:
    case Tuple{a, _}:
      a

def flag_same(-ds: Defs(), -es: Defs(), -i: Nat, x: Sigma<{He.Name.at(List.get(&2, Bk.Def, ds, i)) == He.Name.at(List.get(&2, Bk.Def, es, i)) : Name()}, _ =>
  {Got.flag(List.get(&2, Bk.Def, ds, i)) == Got.flag(List.get(&2, Bk.Def, es, i)) : Bool}>) -> {Got.flag(List.get(&2, Bk.Def, ds, i)) == Got.flag(List.get(&2, Bk.Def, es, i)) : Bool}:
  match x:
    case Tuple{_, b}:
      b

# what es says of the def at the index i of fs
def stay_at(fs: Defs(), i: Nat, -ds: Defs(), -es: Defs(), st: W.Seals.Stay(fs, ds, es)) -> W.Seal.Stays(Got.flag(List.get(&2, Bk.Def, fs, i)), ds, es, He.Name.at(List.get(&2, Bk.Def, fs, i))):
  match fs i st:
    case Nil{} _ _:
      Unit{}
    case Con{Bk.Def{k, T, v, o}, rest} 0n Tuple{x, _}:
      x
    case Con{Bk.Def{k, T, v, o}, rest} 1n+q Tuple{_, more}:
      stay_at(rest, q, ds, es, more)

# a good def of es, at the index i, of the name k
def good_proven(+es: Defs(), +i: Nat, +k: Name(), g: I.Good<es, i>, en: {He.Name.at(List.get(&2, Bk.Def, es, i)) == k : Name()}) -> D.Proven<es, k>:
  match g:
    case I.Good{n, +T, +v, +o, +at, +fi, +pT, +pv, +ec, +lv}:
      +e : {n == k : Name()} = (%at : {He.Name.at(_) == k : Name()}; en)
      Hp.of_at(es, i, k, n, T, v, o, at, e, La.good_of(es, i, I.Good{n, T, v, o, at, fi, pT, pv, ec, lv}))

def name_es(+ds: Defs(), +es: Defs(), +j: Nat, +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +g: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, +rs: L.Defs.Resealed(ds, es))
  -> {He.Name.at(List.get(&2, Bk.Def, es, j)) == k : Name()}:
  Equal.sym(Name(), k, He.Name.at(List.get(&2, Bk.Def, es, j)), (%g : {He.Name.at(_) == He.Name.at(List.get(&2, Bk.Def, es, j)) : Name()}; name_same(ds, es, j, same_at(ds, es, j, rs))))

def flag_es(+ds: Defs(), +es: Defs(), +j: Nat, -k: Name(), -T: Bk.Term, -v: Bk.Term, +g: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, True{}}} : Maybe<&2, Bk.Def>}, +rs: L.Defs.Resealed(ds, es))
  -> {Got.flag(List.get(&2, Bk.Def, es, j)) == True{} : Bool}:
  Equal.sym(Bool, True{}, Got.flag(List.get(&2, Bk.Def, es, j)), (%g : {Got.flag(_) == Got.flag(List.get(&2, Bk.Def, es, j)) : Bool}; flag_same(ds, es, j, same_at(ds, es, j, rs))))

def stays_call(-ds: Defs(), -es: Defs(), -k: Name(), f: W.Seal.Stays(True{}, ds, es, k), p: D.Proven<ds, k>) -> D.Proven<es, k>:
  f(p)

def kept_flag(o: Bool, +ds: Defs(), +es: Defs(), +j: Nat, +k: Name(), +T: Bk.Term, +v: Bk.Term, +g: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  +kn: Sp.Known<ds, j>, p: D.Proven<ds, k>, +rs: L.Defs.Resealed(ds, es), st: W.Seals.Stay(es, ds, es)) -> D.Proven<es, k>:
  match o:
    case False{}:
      +ef : {Ss.Def.flag(ds, j) == False{} : Bool} = Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Ss.Got.flag(m), List.get(&2, Bk.Def, ds, j), Some{Bk.Def{k, T, v, False{}}}, g)
      good_proven(es, j, k, He.fact(Ss.Sealed(ds), es, Sb.heads(ds, es, rs), j, Sf.good_sealed(ds, j, ef, kn)), name_es(ds, es, j, k, T, v, False{}, g, rs))
    case True{}:
      stays_call(ds, es, k, (%name_es(ds, es, j, k, T, v, True{}, g, rs) : W.Seal.Stays(True{}, ds, es, _); %flag_es(ds, es, j, k, T, v, g, rs) : W.Seal.Stays(_, ds, es, He.Name.at(List.get(&2, Bk.Def, es, j))); stay_at(es, j, ds, es, st)), p)

def stood_once(-ds: Defs(), -k: Name(), -s: Nm.Trie<Bool>, x: Sp.Stood<ds, k, s>) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  match x:
    case Sp.Stood{_, _, _, _, _, _, _, _, once, _}:
      once

def kept_if(b: Bool, +ds: Defs(), +i: Nat, +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(),
  +e: {Pa.drop(ds, i) == Con{Bk.Def{n, T, v, o}, r} : Defs()}, +eb: {Sd.Name.is_eq(n, k) == b : Bool},
  m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k))) == True{} : Bool}, +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>, +hn: F.Named(ds, k),
  go: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(r, k)) == True{} : Bool} -> One<ds, k>) -> One<ds, k>:
  match b:
    case True{}:
      +en : {n == k : Name()} = Np.name.eq(n, k, eb)
      +at = Pp.drop_get(ds, i, Bk.Def{n, T, v, o}, r, e)
      +g : {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>} = (%en : {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; at)
      +kn = Ok.stood_known(ds, i, k, Bk.Def{n, T, v, o}, s, en, at, x)
      +once = stood_once(ds, k, s, x)
      One{once, +es => +rs => st => Tuple{kept_flag(o, ds, es, i, k, T, v, g, kn, F.kept_proven(ds, k, s, x, hn), rs, st), (%same_count(ds, es, k, rs) : {_ == 1n : Nat}; once)},
        +cs => +hk => +hw => part_found(ds, cs, k, hk, once, Pt.proven(ds, i, k, n, T, v, o, en, at, kn, cs, hk, hw))}
    case False{}:
      go(m)

# at the index of the def of k, what the core that stays said of it is known
def kept_walk(+ds: Defs(), rest: Defs(), +i: Nat, +k: Name(), +e: {Pa.drop(ds, i) == rest : Defs()},
  m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(rest, k)) == True{} : Bool}, +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>, +hn: F.Named(ds, k)) -> One<ds, k>:
  match rest:
    case Nil{}:
      K.ff(One<ds, k>, m)
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      kept_if(Sd.Name.is_eq(n, k), ds, i, k, n, T, v, o, r, e, {==}, m, s, x, hn,
        a => kept_walk(ds, r, 1n+i, k, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), a, s, x, hn))

def kept_one(+ds: Defs(), +k: Name(), +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>, +h: F.Named(ds, k)) -> One<ds, k>:
  kept_walk(ds, ds, 0n, k, Pa.drop_zero(ds), h, s, x, h)

def home_one(+i: D.Instance, +w: List<&2, Bk.Term>, +j: Name(), x: F.Home<i, w, j>, +h: F.Named(D.Instance.fill(i, w), j)) -> One<D.Instance.fill(i, w), j>:
  match x:
    case F.Home.one{+s, y}:
      kept_one(D.Instance.fill(i, w), j, s, y, h)
    case F.Home{V.Part{+ks, +s}, has, Sp.And{+em, +g}}:
      +ds = D.Instance.fill(i, w)
      +hk : {Th.Names.has(ks, j) == True{} : Bool} = (%Ck.marks(ks, j) : {_ == True{} : Bool}; %em : {Y.Marks.has(j, _) == True{} : Bool}; has)
      +once = piece_one(ds, ks, j, hk, h, g)
      One{once, +es => +rs => st => piece_stays(ds, ks, j, hk, h, g, es, rs, st),
        +cs => +hc => +hw => part_found(ds, cs, j, hc, once, Pt.piece_proven(ds, ks, j, hk, h, g, cs, hc, hw))}

# What a page says
# ----------------

# the question q asks that the def k is proven
def Wants(q: D.Question, k: Name()) -> Data:
  {D.tag(q, D.Position{k, D.Claim.Proven{}}) == Contract.Obey{} : Contract.Tag}

# the question asks for the def k, so k is one of its goals
def goal_of(+ks: Names(), +k: Name(), -t: Contract.Tag, a: F.Asks<ks, D.Position{k, D.Claim.Proven{}}, t>, et: {t == Contract.Obey{} : Contract.Tag}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match a:
    case F.Asks.none{e}:
      K.ff({Th.Names.has(ks, k) == True{} : Bool}, Equal.cong(Contract.Tag, Bool, x => F.Tag.is_goal(D.Position{k, D.Claim.Proven{}}, x), Contract.Ignore{}, Contract.Obey{}, Equal.trans(Contract.Tag, Contract.Ignore{}, t, Contract.Obey{}, e, et)))
    case F.Asks.goal{+j, ep, _, h}:
      %Equal.cong(D.Position, Name(), p => F.Position.k(p), D.Position{j, D.Claim.Proven{}}, D.Position{k, D.Claim.Proven{}}, ep) : {Th.Names.has(ks, _) == True{} : Bool}
      h

# The book has each def that a found question asks for
# ----------------------------------------------------

def known_step(b: Bool, +p: D.Position, +k: Name(), +names: Names(), -t0: Contract.Tag, -more: Contract.Tag, eb: {D.Position.is_eq(p, D.Position{k, D.Claim.Proven{}}) == b : Bool}, hp: {Th.Names.has(names, F.Position.k(p)) == True{} : Bool},
  e: {D.Asked.tag.if(b, t0, more) == Contract.Obey{} : Contract.Tag}, go: {more == Contract.Obey{} : Contract.Tag} -> {Th.Names.has(names, k) == True{} : Bool}) -> {Th.Names.has(names, k) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.cong(D.Position, Name(), x => F.Position.k(x), p, D.Position{k, D.Claim.Proven{}}, F.position_eq(p, D.Position{k, D.Claim.Proven{}}, eb)) : {Th.Names.has(names, _) == True{} : Bool}
      hp
    case False{}:
      go(e)

def known_has(asked: List<&2, D.Asked>, +names: Names(), +k: Name(), +h: {Sl.Asked.Known(asked, names) == True{} : Bool}, e: {D.Asked.tag(asked, D.Position{k, D.Claim.Proven{}}, Contract.Ignore{}) == Contract.Obey{} : Contract.Tag}) -> {Th.Names.has(names, k) == True{} : Bool}:
  match asked:
    case Nil{}:
      K.ff({Th.Names.has(names, k) == True{} : Bool}, Equal.cong(Contract.Tag, Bool, x => F.Tag.is_goal(D.Position{k, D.Claim.Proven{}}, x), Contract.Ignore{}, Contract.Obey{}, e))
    case Con{D.Asked{D.Position{+j, +c}, +t}, +rest}:
      known_step(D.Position.is_eq(D.Position{j, c}, D.Position{k, D.Claim.Proven{}}), D.Position{j, c}, k, names, t, D.Asked.tag(rest, D.Position{k, D.Claim.Proven{}}, Contract.Ignore{}), {==},
        K.and.l(Th.Names.has(names, j), Sl.Asked.Known(rest, names), h), e, a => known_has(rest, names, k, K.and.r(Th.Names.has(names, j), Sl.Asked.Known(rest, names), h), a))

# a question with goals asks nothing of what it does not name
def rest_ignored(m: Maybe<&2, V.Misnamed>, +asked: List<&2, D.Asked>, r: Contract.Tag, +ks: Names(), e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}) -> {r == Contract.Ignore{} : Contract.Tag}:
  match m r:
    case Some{+m} +r:
      F.not_goals({r == Contract.Ignore{} : Contract.Tag}, V.Ask.bad{m}, ks, e, {==})
    case None{} Contract.Ignore{}:
      {==}
    case None{} Contract.Obey{}:
      F.not_goals({Contract.Obey{} == Contract.Ignore{} : Contract.Tag}, V.Ask.open{V.Asked.other(asked), Contract.Obey{}}, ks, e, {==})
    case None{} Contract.Break{}:
      F.not_goals({Contract.Break{} == Contract.Ignore{} : Contract.Tag}, V.Ask.open{V.Asked.other(asked), Contract.Break{}}, ks, e, {==})

def question_has(q: D.Question, +i: D.Instance, -w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +k: Name(), ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, +v: F.Valid<i, q, w>, eq: Wants(q, k)) -> {Th.Names.has(Sl.Defs.names(Sl.Instance.book(i)), k) == True{} : Bool}:
  match q v:
    case D.Question{+asked, +r} +v:
      known_has(asked, Sl.Defs.names(Sl.Instance.book(i)), k, Bo.valid_known(D.Question{asked, r}, i, w, v), (%rest_ignored(V.Asked.bad(asked, names), asked, r, ks, ea) : {D.Asked.tag(asked, D.Position{k, D.Claim.Proven{}}, _) == Contract.Obey{} : Contract.Tag}; eq))

def named_filled(+i: D.Instance, +w: List<&2, Bk.Term>, +k: Name(), h: {Th.Names.has(Sl.Defs.names(Sl.Instance.book(i)), k) == True{} : Bool}) -> F.Named(D.Instance.fill(i, w), k):
  %Equal.sym(Bool, Maybe.is_some(&1, Bk.Def, Ev.Book.get(D.Instance.fill(i, w), k)), Th.Names.has(Sl.Defs.names(D.Instance.fill(i, w)), k), Kp.get_named(D.Instance.fill(i, w), k)) : {_ == True{} : Bool}
  %Equal.sym(Names(), Sl.Defs.names(D.Instance.fill(i, w)), Sl.Defs.names(Sl.Instance.book(i)), Fk.names_filled(i, w)) : {Th.Names.has(_, k) == True{} : Bool}
  h

def valid_has(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +v: F.Valid<i, q, w>, +k: Name(), eq: Wants(q, k)) -> F.Named(D.Instance.fill(i, w), k):
  match v:
    case F.Valid{+names, _, +ks, _, _, _, _, _, +ea, _, _, _, _}:
      named_filled(i, w, k, question_has(q, i, w, names, ks, k, ea, v, eq))

# in the world of a found, a def that the question asks for is there once, and stays proven
def valid_one(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +v: F.Valid<i, q, w>, +k: Name(), +eq: Wants(q, k)) -> One<D.Instance.fill(i, w), k>:
  match v:
    case F.Valid{+names, en, +ks, +x, +sf, +ps, +os, +fs, +ea, +all, +okp, +oko, +okf}:
      +hn = valid_has(i, q, w, v, k, eq)
      home_one(i, w, k, F.home_of(i, w, x, sf, ps, os, fs, ks, k, goal_of(ks, k, D.tag(q, D.Position{k, D.Claim.Proven{}}), F.question(q, names, ks, D.Position{k, D.Claim.Proven{}}, ea), eq), hn, okp, oko, okf, all), hn)

def World() -> Data:
  List<&2, Bk.Term>

def World.or(m: Maybe<&2, World()>) -> World():
  match m:
    case Some{w}:
      w
    case None{}:
      Nil{}

def room_world(room: Bool, +u: World(), +w: World(), e: {V.Told.of(room, u) == Some{w} : Maybe<&2, World()>}) -> {u == w : World()}:
  match room:
    case True{}:
      Equal.cong(Maybe<&2, World()>, World(), m => World.or(m), Some{u}, Some{w}, e)
    case False{}:
      K.ff({u == w : World()}, Equal.cong(Maybe<&2, World()>, Bool, m => Maybe.is_some(&2, World(), m), None{}, Some{w}, e))

def found_one(+i: D.Instance, +q: D.Question, +room: Bool, +w: World(), x: F.Found<i, q, room, Some{w}>, +k: Name(), eq: Wants(q, k)) -> One<D.Instance.fill(i, w), k>:
  match x:
    case F.Found{+u, +v, _, et}:
      valid_one(i, q, w, (%room_world(room, u, w, et) : F.Valid<i, q, _>; v), k, eq)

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
      +same : {q == q2 : D.Question} = Equal.cong(Maybe<&1, D.Question>, D.Question, m => Question.or(m, q), Some{q}, Some{q2}, Equal.trans(Maybe<&1, D.Question>, Some{q}, D.question_at(batch, at), Some{q2}, Equal.sym(Maybe<&1, D.Question>, D.question_at(batch, at), Some{q}, hq), eq2))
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
    Wt.page(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, h, fuel, limits, x => Once.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), i, batch, x),
      c => again => +next => r => n => +c2 => fuel2 => went => s2 => done => n2 => st2 => +at => +w => g => +q => hq => +k => eq =>
        page_one(P.Limits.m(limits), batch, next, c2, i, P.Limits.room(limits), Bo.went_ok(i, c, fuel, c2, fuel2, went), at, w, g, q, hq, k, eq))
