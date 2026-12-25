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
import ./part_piece.bend as Pi
import ./edit_refs.bend as R
import ./solver_check.bend as Ck
import ./solver_run.bend as Ru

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

def judged_step(b: Bool, -bs: Defs(), -why: Whys(), +p: Nat, +i: Nat, eb: {Nat.is_eq(i, p) == b : Bool}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, a: Ru.Judged<bs, why, p>, go: {Nat.is_lt(i, p) == True{} : Bool} -> Ru.Judged<bs, why, i>) -> Ru.Judged<bs, why, i>:
  match b:
    case True{}:
      %Equal.sym(Nat, i, p, same_nat(i, p, eb)) : Ru.Judged<bs, why, _>
      a
    case False{}:
      go(last_one(i, p, h, eb))

def judged_at(n: Nat, -bs: Defs(), -why: Whys(), js: Ru.AllJudged(bs, why, n), +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> Ru.Judged<bs, why, i>:
  match n js:
    case 0n _:
      K.lt.zero(Ru.Judged<bs, why, i>, i, h)
    case 1n++p Sp.And{a, b}:
      judged_step(Nat.is_eq(i, p), bs, why, p, i, {==}, h, a, h2 => judged_at(p, bs, why, b, i, h2))

def name_of(m: Maybe<&2, Bk.Def>) -> R.Name():
  match m:
    case Some{d}:
      L.Def.name(d)
    case None{}:
      Nil{}

def name_same(-a: Bk.Def, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -bs: Defs(), -i: Nat, ga: {List.get(&2, Bk.Def, bs, i) == Some{a} : Maybe<&2, Bk.Def>}, gd: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> {L.Def.name(a) == k : R.Name()}:
  Equal.cong(Maybe<&2, Bk.Def>, R.Name(), m => name_of(m), Some{a}, Some{Bk.Def{k, T, v, o}}, Equal.trans(Maybe<&2, Bk.Def>, Some{a}, List.get(&2, Bk.Def, bs, i), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, bs, i), Some{a}, ga), gd))

def found_of(-bs: Defs(), +why: Whys(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +cs: R.Names(), hk: {Th.Names.has(cs, k) == True{} : Bool}, at: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  m: Not(V.Whys.meet(why, V.Marks.of(cs))), x: Ru.Judged<bs, why, i>) -> L.Found<bs, i>:
  match x:
    case Ru.Judged.one{f}:
      f
    case Ru.Judged.no{+a, get, h}:
      Empty.absurd(L.Found<bs, i>, not_refused(why, k, V.Marks.of(cs), (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(cs)), Th.Names.has(cs, k), Ck.marks(cs, k)) : {_ == True{} : Bool}; hk), m,
        (%name_same(a, k, T, v, o, bs, i, get, at) : {Ru.Whys.has(why, _) == True{} : Bool}; h)))

def found_if(b: Bool, -bs: Defs(), +why: Whys(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +cs: R.Names(), eb: {Th.Names.has(cs, k) == b : Bool}, at: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  m: Not(V.Whys.meet(why, V.Marks.of(cs))), x: Ru.Judged<bs, why, i>) -> Sp.Found.if(b, bs, i):
  match b:
    case True{}:
      found_of(bs, why, i, k, T, v, o, cs, eb, at, m, x)
    case False{}:
      Unit{}

def founds(+bs: Defs(), rest: Defs(), +i: Nat, +why: Whys(), +cs: R.Names(), +e: {Pa.drop(bs, i) == rest : Defs()}, +m: Not(V.Whys.meet(why, V.Marks.of(cs))), +js: Ru.AllJudged(bs, why, List.length(&2, Bk.Def, bs))) -> Sp.Founds.in(bs, cs, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      +at = Pp.drop_get(bs, i, Bk.Def{k, T, v, o}, r, e)
      Sp.And{found_if(Th.Names.has(cs, k), bs, why, i, k, T, v, o, cs, {==}, at, m, judged_at(List.length(&2, Bk.Def, bs), bs, why, js, i, Lp.get_lt(Bk.Def, bs, i, Bk.Def{k, T, v, o}, at))),
        founds(bs, r, 1n+i, why, cs, Pa.drop_next(bs, i, Bk.Def{k, T, v, o}, r, e), m, js)}

# They name nothing else
# ----------------------
