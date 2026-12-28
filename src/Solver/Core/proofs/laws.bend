import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov

import ./top_ask.bend as As
import ./top_dead.bend as De


import ./top_law.bend as Tl
import ./top_four.bend as Fo

# The laws of the core
# ====================

# An index
# --------

def place_index(+x: U32, +d: U32, +n: Nat, +i: U32, +j: Nat, em: {U32.add(d, 1) == x : U32}, hj: {N.fits(32n, j) == True{} : Bool},
  h: {Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n) == Nat.add(j, St.Whole(x, j)) : Nat}) -> {U32.to_nat(i) == j : Nat}:
  T.index_is(d, x, n, i, j, em, hj,
    (%St.whole_is(x, j) : {Nat.is_eq(Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n), Nat.add(j, _)) == True{} : Bool};
     %h : {Nat.is_eq(Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n), _) == True{} : Bool};
     K.eq.refl(Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n))))

def get_lt(-A: Data, ds: List<&2, A>, j: Nat, -d: A, h: {List.get(&2, A, ds, j) == Some{d} : Maybe<&2, A>}) -> {Nat.is_lt(j, List.length(&2, A, ds)) == True{} : Bool}:
  match ds j:
    case Nil{} j:
      K.none.some(A, {Nat.is_lt(j, 0n) == True{} : Bool}, d, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+p:
      get_lt(A, t, p, d, h)

# A def
# -----

# the reply to a question for count defs from the index from on
def run_ask(-c: C.Core, +from: U32, +count: U32) ->
  {C.Core.run(La.Command.ask(from, count), c) == C.Reply.end(C.Core.check(U32.to_nat(count), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(count, 1), C.Core.freeze(c))})) : C.Reply}:
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(from, C.Bytes.four(count, Nil{}))), C.Num{from, C.Bytes.four(count, Nil{})}, Fo.next_four(from, C.Bytes.four(count, Nil{}))) :
    {C.Core.ask(c, _) == C.Reply.end(C.Core.check(U32.to_nat(count), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(count, 1), C.Core.freeze(c))})) : C.Reply}
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(count, Nil{})), C.Num{count, Nil{}}, Fo.next_four(count, Nil{})) :
    {C.Core.ask.count(c, from, _) == C.Reply.end(C.Core.check(U32.to_nat(count), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(count, 1), C.Core.freeze(c))})) : C.Reply}
  {==}

def Def.type(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, T, _, _}:
      T

def Def.body(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

# what is known of the def d
type Known<-ds: List<&2, Bk.Def>, -i: Nat, -d: Bk.Def> is Data:
  Known{
    fi: {Lv.Book.index(ds, La.Def.name(d)) == Some{i} : Maybe<&2, Nat>}, pT: TD.TypedD<ds, Nil{}, Def.type(d), Th.Term.T1()>, pv: TD.TypedD<ds, Nil{}, Def.body(d), Def.type(d)>,
    ec: {Th.Term.is_closed(Def.body(d), 0n) == True{} : Bool}, lv: {Lv.Def.is_live(ds, i, Def.body(d)) == True{} : Bool}}

def known_good(+ds: List<&2, Bk.Def>, +i: Nat, +d: Bk.Def, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: Known<ds, i, d>) -> La.Good<ds, i>:
  match d h:
    case Bk.Def{+k, +T, +v, +o} Known{fi, pT, pv, ec, lv}:
      La.Good{Bk.Def{k, T, v, o}, at,
        (Th.Def.Typed{k, T, v, o, TD.TypedD.th(ds, Nil{}, T, Th.Term.T1(), pT), TD.TypedD.th(ds, Nil{}, v, T, pv), ec, {==}}, lv), fi}

def good_at(m: Maybe<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +i: Nat, +e: {List.get(&2, Bk.Def, ds, i) == m : Maybe<&2, Bk.Def>}, g: I.Good<ds, i>) -> La.Good<ds, i>:
  match m g:
    case None{} I.Good{k, T, v, o, at, fi, pT, pv, ec, lv}:
      K.none.some(Bk.Def, La.Good<ds, i>, Bk.Def{k, T, v, o}, Equal.trans(Maybe<&2, Bk.Def>, None{}, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), None{}, e), at))
    case Some{+d} I.Good{k, T, v, o, at, fi, pT, pv, ec, lv}:
      known_good(ds, i, d, e,
        (%Equal.sym(Bk.Def, d, Bk.Def{k, T, v, o},
            K.some.inj(Bk.Def, d, Bk.Def{k, T, v, o}, Equal.trans(Maybe<&2, Bk.Def>, Some{d}, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{d}, e), at))) : Known<ds, i, _>;
         Known{fi, pT, pv, ec, lv}))

def good_of(+ds: List<&2, Bk.Def>, +i: Nat, g: I.Good<ds, i>) -> La.Good<ds, i>:
  good_at(List.get(&2, Bk.Def, ds, i), ds, i, {==}, g)

def good_lt(-ds: List<&2, Bk.Def>, +i: Nat, g: I.Good<ds, i>, +dl: List<&2, Bk.Def>, el: {ds == dl : List<&2, Bk.Def>}) -> {Nat.is_lt(i, List.length(&2, Bk.Def, dl)) == True{} : Bool}:
  match g:
    case I.Good{k, T, v, o, at, fi, pT, pv, ec, lv}:
      get_lt(Bk.Def, dl, i, Bk.Def{k, T, v, o}, (%el : {List.get(&2, Bk.Def, _, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}; at))

def told_at(+ds: List<&2, Bk.Def>, +i: U32, nb: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, +j: Nat, ps: St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j), +g: I.Good<ds, j>) -> I.Good<ds, U32.to_nat(i)>:
  %Equal.sym(Nat, U32.to_nat(i), j, place_index(16777216, R.DEFS(), List.length(&2, Bk.Def, ds), i, j, {==},
      N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), good_lt(ds, j, g, ds, {==})), nb), ps)) : I.Good<ds, _>
  g

def told_good(+ds: List<&2, Bk.Def>, +i: U32, -x: St.Ctx, +ex: {St.Ctx.ds(x) == ds : List<&2, Bk.Def>}, nb: {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool},
  t: I.Told<x, Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>) -> I.Good<ds, U32.to_nat(i)>:
  match t:
    case I.Told{+j, ps, g}:
      told_at(ds, i, (%ex : {N.fits(32n, List.length(&2, Bk.Def, _)) == True{} : Bool}; nb), j,
        (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, _)), i), j); ps),
        (%ex : I.Good<_, j>; g))

def Read.or(m: Maybe<List<&2, Bk.Def>>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match m:
    case None{}:
      ds
    case Some{x}:
      x

def Read.is(m: Maybe<List<&2, Bk.Def>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

# the check in which the core said 1 for the def at the index n
type Ran<-ds: List<&2, Bk.Def>, -n: Nat> is Data:
  Ran{
    i: U32, en: {n == U32.to_nat(i) : Nat}, x: St.Ctx, ex: {St.Ctx.ds(x) == ds : List<&2, Bk.Def>}, nb: {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool},
    t: Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>}

def byte_ran(-bs: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: U32, er: {Bk.Book.read(bs) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: As.ByteOk<bs, Sd.Byte.from_u32(49), i>) -> Ran<ds, U32.to_nat(i)>:
  match h:
    case As.ByteOk.no{e}:
      K.ff(Ran<ds, U32.to_nat(i)>, Equal.sym(Bool, True{}, False{}, e))
    case As.ByteOk.none{e}:
      K.ff(Ran<ds, U32.to_nat(i)>, Equal.cong(Maybe<List<&2, Bk.Def>>, Bool, m => Read.is(m), None{}, Some{ds}, Equal.trans(Maybe<List<&2, Bk.Def>>, None{}, Bk.Book.read(bs), Some{ds}, Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(bs), None{}, e), er)))
    case As.ByteOk.yes{x, ex, nb, t}:
      Ran{i, {==}, x,
        Equal.sym(List<&2, Bk.Def>, ds, St.Ctx.ds(x), Equal.cong(Maybe<List<&2, Bk.Def>>, List<&2, Bk.Def>, m => Read.or(m, ds), Some{ds}, Some{St.Ctx.ds(x)}, Equal.trans(Maybe<List<&2, Bk.Def>>, Some{ds}, Bk.Book.read(bs), Some{St.Ctx.ds(x)}, Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(bs), Some{ds}, er), ex))),
        nb, t}

def ran_good(+ds: List<&2, Bk.Def>, -n: Nat, q: Ran<ds, n>) -> I.Good<ds, n>:
  match q:
    case Ran{+i, en, +x, +ex, nb, t}:
      %Equal.sym(Nat, n, U32.to_nat(i), en) : I.Good<ds, _>
      told_good(ds, i, x, ex, nb,
        (%Equal.sym(List<&2, Bk.Def>, St.Ctx.ds(x), ds, ex) : I.Told<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>;
         Co.told_ran(x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), (%ex : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; t))))

def found_ran(+ds: List<&2, Bk.Def>, -i: Nat, f: La.Found<ds, i>) -> Ran<ds, i>:
  match f:
    case La.Found{+cs, +from, +count, +j, read, at, one}:
      %Equal.sym(Nat, i, U32.to_nat(U32.add(from, U.U(j))), at) : Ran<ds, _>
      +bs = La.Commands.book(cs, Nil{})
      byte_ran(bs, ds, U32.add(from, U.U(j)), read,
        As.reply_at(bs, C.Core.check(U32.to_nat(count), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(count, 1), C.Core.freeze(La.Core.after(cs, C.Core.first())))}), from, j, Sd.Byte.from_u32(49),
          Tl.asked(bs, La.Core.after(cs, C.Core.first()), Tl.after(cs, Nil{}, C.Core.first(), Tl.first()), from, count),
          (%run_ask(La.Core.after(cs, C.Core.first()), from, count) : {La.Bytes.at(La.Reply.bytes(_), Nat.add(12n, j)) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
           one)))

# what the core found, as Data
def found_fact(+ds: List<&2, Bk.Def>, -i: Nat, f: La.Found<ds, i>) -> I.Good<ds, i>:
  ran_good(ds, i, found_ran(ds, i, f))

def found_good(+ds: List<&2, Bk.Def>, +i: Nat, f: La.Found<ds, i>) -> La.Good<ds, i>:
  good_of(ds, i, found_fact(ds, i, f))

def Law.Def() -> La.Law.Def():
  +ds => +i => f => found_good(ds, i, f)

# A book
# ------

def drop(n: Nat, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match n ds:
    case 0n ds:
      ds
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{_, t}:
      drop(p, t)

def drop_at(p: Nat, ds: List<&2, Bk.Def>, +d: Bk.Def, h: {List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}) -> {drop(p, ds) == Con{d, drop(1n+p, ds)} : List<&2, Bk.Def>}:
  match p ds:
    case p Nil{}:
      K.none.some(Bk.Def, {drop(p, Nil{}) == Con{d, drop(1n+p, Nil{})} : List<&2, Bk.Def>}, d, h)
    case 0n Con{+x, +t}:
      %K.some.inj(Bk.Def, x, d, h) : {Con{x, t} == Con{_, t} : List<&2, Bk.Def>}
      {==}
    case 1n+p Con{_, t}:
      drop_at(p, t, d, h)

def drop_all(ds: List<&2, Bk.Def>) -> {drop(List.length(&2, Bk.Def, ds), ds) == Nil{} : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, t}:
      drop_all(t)

def defs_next(+ds: List<&2, Bk.Def>, +p: Nat, g: La.Good<ds, p>, rest: D.Defs.Good(ds, 1n+p, drop(1n+p, ds))) -> D.Defs.Good(ds, p, drop(p, ds)):
  match g:
    case La.Good{+d, at, good, first}:
      %Equal.sym(List<&2, Bk.Def>, drop(p, ds), Con{d, drop(1n+p, ds)}, drop_at(p, ds, d, at)) : D.Defs.Good(ds, p, _)
      (good, rest)

def defs_good(n: Nat, +ds: List<&2, Bk.Def>, fs: La.Founds(ds, n), rest: D.Defs.Good(ds, n, drop(n, ds))) -> D.Defs.Good(ds, 0n, ds):
  match n:
    case 0n:
      rest
    case 1n++p:
      (f, fs) = fs
      defs_good(p, ds, fs, defs_next(ds, p, found_good(ds, p, f), rest))

def lt_next(i: Nat, p: Nat, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, e: {Nat.is_eq(i, p) == False{} : Bool}) -> {Nat.is_lt(i, p) == True{} : Bool}:
  match i p:
    case 0n 0n:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case 0n 1n+_:
      {==}
    case 1n+i 0n:
      K.lt.zero({Nat.is_lt(1n+i, 0n) == True{} : Bool}, i, h)
    case 1n+i 1n+p:
      lt_next(i, p, h, e)

def founds_go(z: Bool, -ds: List<&2, Bk.Def>, +p: Nat, +i: Nat, e: {Nat.is_eq(i, p) == z : Bool}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, f: La.Found<ds, p>, k: @h: {Nat.is_lt(i, p) == True{} : Bool} -> La.Found<ds, i>) -> La.Found<ds, i>:
  match z:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : La.Found<ds, _>
      f
    case False{}:
      k(lt_next(i, p, h, e))

def founds_at(n: Nat, -ds: List<&2, Bk.Def>, fs: La.Founds(ds, n), +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> La.Found<ds, i>:
  match n:
    case 0n:
      K.lt.zero(La.Found<ds, i>, i, h)
    case 1n++p:
      (f, fs) = fs
      founds_go(Nat.is_eq(i, p), ds, p, i, {==}, h, f, h => founds_at(p, ds, fs, i, h))

def first_of(-ds: List<&2, Bk.Def>, -i: Nat, -d: Bk.Def, h: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, g: La.Good<ds, i>) -> {Lv.Book.index(ds, La.Def.name(d)) == Some{i} : Maybe<&2, Nat>}:
  match g:
    case La.Good{d2, at, good, first}:
      %K.some.inj(Bk.Def, d2, d, Equal.trans(Maybe<&2, Bk.Def>, Some{d2}, List.get(&2, Bk.Def, ds, i), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{d2}, at), h)) :
        {Lv.Book.index(ds, La.Def.name(_)) == Some{i} : Maybe<&2, Nat>}
      first

def Law.Book() -> La.Law.Book():
  +ds => +fs => (
    defs_good(List.length(&2, Bk.Def, ds), ds, fs, (%Equal.sym(List<&2, Bk.Def>, drop(List.length(&2, Bk.Def, ds), ds), Nil{}, drop_all(ds)) : D.Defs.Good(ds, List.length(&2, Bk.Def, ds), _); Unit{})),
    +i => +d => +h => first_of(ds, i, d, h, found_good(ds, i, founds_at(List.length(&2, Bk.Def, ds), ds, fs, i, get_lt(Bk.Def, ds, i, d, h)))))
