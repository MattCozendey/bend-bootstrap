import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/free.bend as Fr
import ../../../Shared/proofs/kit.bend as K
import ./meaning.bend as Mg
import ./state.bend as St
import ./seal_names.bend as Sn
import ./sealed.bend as Se
import ./part_cut.bend as Pc
import ./heads_typed.bend as Hd
import ./known_terms.bend as Kt
import ../laws.bend as La
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx
import ../../../Shared/proofs/nums.bend as Nu

# The book with a head in the place of each opaque body
# =====================================================

def Defs() -> Data:
  Ctx.Defs()

def len_sealed(ds: Defs()) -> {List.length(&2, Bk.Def, ds) == List.length(&2, Bk.Def, Se.Sealed(ds)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{k, T, v, o}, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bk.Def, rest), List.length(&2, Bk.Def, Se.Sealed(rest)), len_sealed(rest))

# the def of ds in the other book
def Def.sealed(d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, v, o}:
      Se.Sealed.def(o, k, T, v)

def Got(m: Maybe<&2, Bk.Def>) -> Maybe<&2, Bk.Def>:
  match m:
    case Some{d}:
      Some{Def.sealed(d)}
    case None{}:
      None{}

def get_all(ds: Defs(), j: Nat) -> {List.get(&2, Bk.Def, Se.Sealed(ds), j) == Got(List.get(&2, Bk.Def, ds, j)) : Maybe<&2, Bk.Def>}:
  match ds j:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      {==}
    case Con{Bk.Def{k, T, v, o}, _} 0n:
      {==}
    case Con{Bk.Def{k, T, v, o}, rest} 1n+p:
      get_all(rest, p)

def get_sealed(+ds: Defs(), +j: Nat, +d: Bk.Def, h: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}) -> {List.get(&2, Bk.Def, Se.Sealed(ds), j) == Some{Def.sealed(d)} : Maybe<&2, Bk.Def>}:
  Equal.trans(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, Se.Sealed(ds), j), Got(List.get(&2, Bk.Def, ds, j)), Some{Def.sealed(d)}, get_all(ds, j),
    Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Bk.Def>, m => Got(m), List.get(&2, Bk.Def, ds, j), Some{d}, h))

# By its name
# -----------

def GotB(m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{d}:
      Some{Def.sealed(d)}
    case None{}:
      None{}

def bget_if(b: Bool, -d: Bk.Def, -m: Maybe<Bk.Def>, -m2: Maybe<Bk.Def>, e: {m2 == GotB(m) : Maybe<Bk.Def>}) -> {Ev.Book.get.if(b, Def.sealed(d), m2) == GotB(Ev.Book.get.if(b, d, m)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

def bget_all(ds: Defs(), +k: Mg.Name) -> {Ev.Book.get(Se.Sealed(ds), k) == GotB(Ev.Book.get(ds, k)) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, True{}}, +rest}:
      bget_if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, True{}}, Ev.Book.get(rest, k), Ev.Book.get(Se.Sealed(rest), k), bget_all(rest, k))
    case Con{Bk.Def{+n, +T, +v, False{}}, +rest}:
      bget_if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, False{}}, Ev.Book.get(rest, k), Ev.Book.get(Se.Sealed(rest), k), bget_all(rest, k))

def bget_sealed(+ds: Defs(), +k: Mg.Name, +d: Bk.Def, h: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {Ev.Book.get(Se.Sealed(ds), k) == Some{Def.sealed(d)} : Maybe<Bk.Def>}:
  Equal.trans(Maybe<Bk.Def>, Ev.Book.get(Se.Sealed(ds), k), GotB(Ev.Book.get(ds, k)), Some{Def.sealed(d)}, bget_all(ds, k),
    Equal.cong(Maybe<Bk.Def>, Maybe<Bk.Def>, m => GotB(m), Ev.Book.get(ds, k), Some{d}, h))

def index_sealed(ds: Defs(), +k: Mg.Name) -> {Lv.Book.index(ds, k) == Lv.Book.index(Se.Sealed(ds), k) : Maybe<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, v, True{}}, +rest}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, m => Lv.Book.index.if(Sd.Name.is_eq(n, k), m), Lv.Book.index(rest, k), Lv.Book.index(Se.Sealed(rest), k), index_sealed(rest, k))
    case Con{Bk.Def{+n, T, v, False{}}, +rest}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, m => Lv.Book.index.if(Sd.Name.is_eq(n, k), m), Lv.Book.index(rest, k), Lv.Book.index(Se.Sealed(rest), k), index_sealed(rest, k))

def solid_sealed(ds: Defs(), +h: Bo.True(Fr.Book.solid(ds))) -> Bo.True(Fr.Book.solid(Se.Sealed(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, True{}}, +rest}:
      +h1 = K.and.l(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)
      K.and.i(Mg.Name.below(k, 0n), Bool.and(Mg.Name.below(k, 0n), Fr.Book.solid(Se.Sealed(rest))), h1, K.and.i(Mg.Name.below(k, 0n), Fr.Book.solid(Se.Sealed(rest)), h1,
        solid_sealed(rest, K.and.r(Mg.Term.below(v, 0n), Fr.Book.solid(rest), K.and.r(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)))))
    case Con{Bk.Def{+k, +T, +v, False{}}, +rest}:
      +h2 = K.and.r(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)
      K.and.i(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(Se.Sealed(rest))), K.and.l(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h),
        K.and.i(Mg.Term.below(v, 0n), Fr.Book.solid(Se.Sealed(rest)), K.and.l(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2), solid_sealed(rest, K.and.r(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2))))

# Each book with other bodies for the opaque defs is that of the heads with some bodies in their places
def heads(ds: Defs(), es: Defs(), h: La.Defs.Resealed(ds, es)) -> Hd.Heads(Se.Sealed(ds), es):
  match ds es h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{d, more} h:
      Empty.absurd(Hd.Heads(Nil{}, Con{d, more}), h)
    case Con{d, rest} Nil{} h:
      Empty.absurd(Hd.Heads(Se.Sealed(Con{d, rest}), Nil{}), h)
    case Con{Bk.Def{k, T, v, True{}}, rest} Con{Bk.Def{j, U, w, p}, more} Tuple{ek, Tuple{eT, Tuple{_, Tuple{_, h}}}}:
      (ek, (eT, (Hd.BodyOf.head{{==}}, heads(rest, more, h))))
    case Con{Bk.Def{k, T, v, False{}}, rest} Con{Bk.Def{j, U, w, p}, more} Tuple{ek, Tuple{eT, Tuple{_, Tuple{ev, h}}}}:
      (ek, (eT, (Hd.BodyOf.same{ev}, heads(rest, more, h))))

# The table of the defs
# ---------------------

def dep_sealed(-N: Mg.Names, s: Pc.Split<N>, +ds: Defs(), +k: Mg.Name, +v: Bk.Term, h: St.Dep<N, ds, k, v>) -> St.Dep<Sn.Shuts(N), Se.Sealed(ds), k, v>:
  match h:
    case St.Dep.is{+n, +T, True{}, e}:
      St.Dep.shut{Sn.shut_is(N, s), n, T, Bk.Term.Ref{n}, bget_sealed(ds, k, Bk.Def{n, T, v, True{}}, e)}
    case St.Dep.is{+n, +T, False{}, e}:
      St.Dep.is{n, T, False{}, bget_sealed(ds, k, Bk.Def{n, T, v, False{}}, e)}
    case St.Dep.shut{sh, +n, +T, +u, e}:
      St.Dep.shut{Sn.shut_is(N, s), n, T, Bk.Term.Ref{n}, bget_sealed(ds, k, Bk.Def{n, T, u, True{}}, e)}

def rule_sealed(-N: Mg.Names, +s: Pc.Split<N>, +ds: Defs(), -k: Mg.Name, -v: Bk.Term, -f: U32, r: St.RuleOk<N, ds, k, v, f>) -> St.RuleOk<Sn.Shuts(N), Se.Sealed(ds), k, v, f>:
  match r:
    case St.RuleOk.none{ef}:
      St.RuleOk.none{ef}
    case St.RuleOk.add{ef, ek, ev}:
      St.RuleOk.add{ef, ek, ev}
    case St.RuleOk.double{ef, ek, ev}:
      St.RuleOk.double{ef, ek, ev}
    case St.RuleOk.cmp{ef, ek, ev}:
      St.RuleOk.cmp{ef, ek, ev}
    case St.RuleOk.sub{ef, ek, ev}:
      St.RuleOk.sub{ef, ek, ev}
    case St.RuleOk.mul{ef, ek, ev, +n, +T, ea}:
      St.RuleOk.mul{ef, ek, ev, n, T, bget_sealed(ds, Mg.Names.go(Kt.Kt.names(), 6n), Bk.Def{n, T, Kt.Kt.add(), False{}}, ea)}
    case St.RuleOk.nat{ef, ek, ev, e1, e2, e3}:
      St.RuleOk.nat{ef, ek, ev, dep_sealed(N, s, ds, Mg.Names.go(Kt.Kt.names(), 12n), Kt.Kt.inc(), e1), dep_sealed(N, s, ds, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step(), e2),
        dep_sealed(N, s, ds, Mg.Names.go(Kt.Kt.names(), 14n), Kt.Kt.u32(0n), e3)}
    case St.RuleOk.wnat{ef, ek, ev, e1, e2}:
      St.RuleOk.wnat{ef, ek, ev, dep_sealed(N, s, ds, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step(), e1), dep_sealed(N, s, ds, Mg.Names.go(Kt.Kt.names(), Nu.n20()), Kt.Kt.wzero(), e2)}
    case St.RuleOk.divmod{ef, ek, ev, e1}:
      St.RuleOk.divmod{ef, ek, ev, dep_sealed(N, s, ds, Mg.Names.go(Kt.Kt.names(), Nu.n23()), Kt.Kt.divgo(), e1)}
