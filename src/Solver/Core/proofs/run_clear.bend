import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../impl.bend as S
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

def rest_within(b: Bool, +bs: Defs(), +i: Nat, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +more: Defs(), +cs: R.Names(), +ns: R.Names(), +hn: {Th.Names.within(Sl.Defs.names(bs), ns) == True{} : Bool},
  at: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, f: Sp.Found.if(b, bs, i), +h: {Cl.Defs.closed(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, more), V.Marks.of(cs), V.Names.of(ns)) == True{} : Bool},
  go: {Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns)) == True{} : Bool} -> {Sl.Defs.within(more, cs) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, more), cs) == True{} : Bool}:
  match b:
    case True{}:
      +l = K.and.r(Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns))), h)
      +x = one_within(bs, ns, hn, i, k, T, v, o, at, Lp.Law.Def()(bs, i, f))
      Pi.three(Sl.Term.within(T, cs), Sl.Term.within(v, cs), Sl.Defs.within(more, cs),
        Sp.And{
          both_within(T, cs, ns, E.And.l(R.Within(T, ns), R.Within(v, ns), x), K.and.l(Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns))), h)),
          both_within(v, cs, ns, E.And.r(R.Within(T, ns), R.Within(v, ns), x), K.and.l(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns)), l))},
        go(K.and.r(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns)), l)))
    case False{}:
      go(h)

def closed(+bs: Defs(), rest: Defs(), +i: Nat, +cs: R.Names(), +ns: R.Names(), +hn: {Th.Names.within(Sl.Defs.names(bs), ns) == True{} : Bool}, +e: {Pa.drop(bs, i) == rest : Defs()}, fs: Sp.Founds.in(bs, cs, i, rest),
  h: {Cl.Defs.closed(D.Defs.keep(rest, cs), V.Marks.of(cs), V.Names.of(ns)) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep(rest, cs), cs) == True{} : Bool}:
  match rest fs:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, +fr}:
      rest_within(Th.Names.has(cs, k), bs, i, k, T, v, o, D.Defs.keep(r, cs), cs, ns, hn, Pp.drop_get(bs, i, Bk.Def{k, T, v, o}, r, e), f, h,
        h2 => closed(bs, r, 1n+i, cs, ns, hn, Pa.drop_next(bs, i, Bk.Def{k, T, v, o}, r, e), fr, h2))

# The clearing
# ------------

# a sure run of any book bs that has the defs of the names cs of the book ds, and no other names than ds
def cleared_in(+ds: Defs(), +bs: Defs(), +why: Whys(), +cs: R.Names(), +eq: {D.Defs.keep(ds, cs) == D.Defs.keep(bs, cs) : Defs()}, +hn: {Th.Names.within(Sl.Defs.names(bs), Sl.Defs.names(ds)) == True{} : Bool},
  hc: {Cl.Defs.closed(D.Defs.keep(ds, cs), V.Marks.of(cs), V.Names.of(Sl.Defs.names(ds))) == True{} : Bool}, +m: Not(V.Whys.meet(why, V.Marks.of(cs))), h: Ru.Heard.Ok(bs, V.Heard{why, True{}})) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  match h:
    case Ru.Heard.Of{_, ec}:
      +fs = founds(bs, bs, 0n, why, cs, Pa.drop_zero(bs), m, ec)
      Sp.Piece{bs, fs, eq, closed(bs, bs, 0n, cs, Sl.Defs.names(ds), hn, Pa.drop_zero(bs), fs, (%eq : {Cl.Defs.closed(_, V.Marks.of(cs), V.Names.of(Sl.Defs.names(ds))) == True{} : Bool}; hc))}

def within_step(b: Bool, +j: R.Name(), +k: R.Name(), +rest: R.Names(), +ps: R.Names(), eb: {Sd.Name.is_eq(j, k) == b : Bool}, +h: {Th.Names.within(Con{j, rest}, ps) == True{} : Bool}, e: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  go: {Th.Names.within(rest, ps) == True{} : Bool} -> {Th.Names.has(rest, k) == True{} : Bool} -> {Th.Names.has(ps, k) == True{} : Bool}) -> {Th.Names.has(ps, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : {Th.Names.has(ps, _) == True{} : Bool}
      K.and.l(Th.Names.has(ps, j), Th.Names.within(rest, ps), h)
    case False{}:
      go(K.and.r(Th.Names.has(ps, j), Th.Names.within(rest, ps), h), e)

def within_has(js: R.Names(), +ps: R.Names(), +k: R.Name(), +h: {Th.Names.within(js, ps) == True{} : Bool}, e: {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(ps, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Th.Names.has(ps, k) == True{} : Bool}, e)
    case Con{+j, +rest}:
      within_step(Sd.Name.is_eq(j, k), j, k, rest, ps, {==}, h, e, h2 => e2 => within_has(rest, ps, k, h2, e2))

def keep_part_step(p: Bool, b: Bool, +ps: R.Names(), +cs: R.Names(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), eb: {Th.Names.has(cs, k) == b : Bool}, hp: {b == True{} : Bool} -> {p == True{} : Bool},
  ih: {D.Defs.keep(r, cs) == D.Defs.keep(D.Defs.keep(r, ps), cs) : Defs()}) -> {D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)) == D.Defs.keep(D.Defs.keep.if(p, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), cs) : Defs()}:
  match p b:
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(cs, k), True{}, eb) : {Con{Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)} == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(D.Defs.keep(r, ps), cs)) : Defs()}
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, v, o}, x}, D.Defs.keep(r, cs), D.Defs.keep(D.Defs.keep(r, ps), cs), ih)
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(cs, k), False{}, eb) : {D.Defs.keep(r, cs) == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(D.Defs.keep(r, ps), cs)) : Defs()}
      ih
    case False{} True{}:
      K.ff({Con{Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)} == D.Defs.keep(D.Defs.keep(r, ps), cs) : Defs()}, hp({==}))
    case False{} False{}:
      ih

# the part of a part
def keep_part(ds: Defs(), +ps: R.Names(), +cs: R.Names(), +h: {Th.Names.within(cs, ps) == True{} : Bool}) -> {D.Defs.keep(ds, cs) == D.Defs.keep(D.Defs.keep(ds, ps), cs) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      keep_part_step(Th.Names.has(ps, k), Th.Names.has(cs, k), ps, cs, k, T, v, o, r, {==}, x => within_has(cs, ps, k, h, x), keep_part(r, ps, cs, h))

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

# a sure run of the part ps of the book ds that refused no def of the names cs: these are a piece
def cleared(+ds: Defs(), +ps: R.Names(), +why: Whys(), +cs: R.Names(), hp: {Th.Names.within(cs, ps) == True{} : Bool}, hc: {Cl.Defs.closed(D.Defs.keep(ds, cs), V.Marks.of(cs), V.Names.of(Sl.Defs.names(ds))) == True{} : Bool},
  +m: Not(V.Whys.meet(why, V.Marks.of(cs))), h: Ru.Heard.Ok(D.Defs.keep(ds, ps), V.Heard{why, True{}})) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  cleared_in(ds, D.Defs.keep(ds, ps), why, cs, keep_part(ds, ps, cs, hp), names_in(ds, ps), hc, m, h)

# What a failed run of the solver proves
# --------------------------------------

def heard_book(+step: Nat, +bs: Defs(), -x: V.Heard, h: {V.Core.heard(V.Sizes.of(step, bs), bs) == x : V.Heard}) -> Ru.Heard.Ok(bs, x):
  %h : Ru.Heard.Ok(bs, _)
  Ru.core_heard(V.Sizes.of(step, bs), bs, Wh.whole_read(V.Sizes.of(step, bs), bs))

# what a job of the part ps heard
def heard_part(+step: Nat, +ds: Defs(), +ps: R.Names(), -x: V.Heard, h: {V.Core.heard(V.Sizes.of(step, V.Defs.part(ds, V.Marks.of(ps))), V.Defs.part(ds, V.Marks.of(ps))) == x : V.Heard}) -> Ru.Heard.Ok(D.Defs.keep(ds, ps), x):
  %Ck.part_keep(ds, ps) : Ru.Heard.Ok(_, x)
  heard_book(step, V.Defs.part(ds, V.Marks.of(ps)), x, h)

def job_heard(-asked: R.Names(), +p: V.Part, +step: Nat, -choices: List<&2, Sl.Choice>, -fit: Bool, +ds: Defs(), -x: V.Heard, m: Sp.Part.Marked(p), h: {V.Job.heard(V.Job{asked, p, step, choices, fit}, ds) == x : V.Heard}) -> Ru.Heard.Ok(D.Defs.keep(ds, Sp.Part.ks(p)), x):
  match p m:
    case V.Part{+ks, +s} e:
      heard_part(step, ds, ks, x, (%e : {V.Core.heard(V.Sizes.of(step, V.Defs.part(ds, _)), V.Defs.part(ds, _)) == x : V.Heard}; h))

def Failed.p(f: V.Failed) -> V.Part:
  match f:
    case V.Failed{V.Job{_, p, _, _, _}, _, _}:
      p

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> Not(b):
  match b:
    case True{}:
      K.ff(Not(True{}), h)
    case False{}:
      {==}

def cleared_if(sure: Bool, +ds: Defs(), +ps: R.Names(), +why: Whys(), +cs: R.Names(), hp: {Th.Names.within(cs, ps) == True{} : Bool}, hc: {Cl.Defs.closed(D.Defs.keep(ds, cs), V.Marks.of(cs), V.Names.of(Sl.Defs.names(ds))) == True{} : Bool},
  hs: {sure == True{} : Bool}, m: Not(V.Whys.meet(why, V.Marks.of(cs))), h: Ru.Heard.Ok(D.Defs.keep(ds, ps), V.Heard{why, sure})) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  match sure:
    case True{}:
      cleared(ds, ps, why, cs, hp, hc, m, h)
    case False{}:
      K.ff(Sp.Piece<cs, D.Defs.keep(ds, cs)>, hs)

# the failed run clears the names cs, which hold all that they rest on: they are a piece of the filled book
def failed_piece(+i: S.Instance, +w: List<&2, Bk.Term>, f: V.Failed, +ks: R.Names(), +cs: R.Names(), m: Sp.Part.Marked(Failed.p(f)), hp: {Th.Names.within(cs, Sp.Part.ks(Failed.p(f))) == True{} : Bool},
  hc: {Cl.Defs.closed(D.Defs.keep(D.Instance.fill(i, w), cs), V.Marks.of(cs), V.Names.of(Sl.Defs.names(D.Instance.fill(i, w)))) == True{} : Bool}, h: Sp.Failed.Ok(i, w, f), +e: {V.Failed.clears(f, ks, V.Part.of(cs)) == True{} : Bool}) -> Sp.Piece<cs, D.Defs.keep(D.Instance.fill(i, w), cs)>:
  match f h:
    case V.Failed{V.Job{+asked, +p, +step, +ch, +fit}, +why, +sure} Sp.And{_, eh}:
      +r = K.and.r(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e)
      cleared_if(sure, D.Instance.fill(i, w), Sp.Part.ks(p), why, cs, hp, hc, K.and.l(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e),
        not_true(V.Whys.meet(why, V.Marks.of(cs)), K.and.r(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Marks.of(cs))), r)),
        job_heard(asked, p, step, ch, fit, D.Instance.fill(i, w), V.Heard{why, sure}, m, eh))
