import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../read.bend as R
import ../impl.bend as C
import ./state.bend as St
import ./top_nums.bend as T

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co

import ./top_ask.bend as As

import ./top_law.bend as Tl
import ./top_four.bend as Fo
import ../../../Shared/proofs/u32.bend as U322
import ./terms.bend as Te

# The laws of the core
# ====================

# An index
# --------

def place_index(+x: U32, +d: U32, +n: Nat, +i: U32, +j: Nat, em: {U32.add(d, 1) == x : U32}, hj: K.Yes(N.fits(32n, j)),
  h: {Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n) == Nat.add(j, St.Whole(x, j)) : Nat}) -> {U32.to_nat(i) == j : Nat}:
  -t2 = U32.add(U.U(j), x)
  +s = U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))
  +e = Equal.trans(U32, t2, U.U(Nat.add(U32.to_nat(s), n)), U32.add(i, x), (%Equal.sym(Nat, Nat.add(U32.to_nat(s), n), Nat.add(j, U32.to_nat(x)), K.eq.nat(Nat.add(U32.to_nat(s), n), Nat.add(j, U32.to_nat(x)), (%St.whole_is(x, j) : K.Yes(Nat.is_eq(Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n), Nat.add(j, _)));
     %h : K.Yes(Nat.is_eq(Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n), _));
     K.eq.refl(Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n))))) : {t2 == U.U(_) : U32}; %U.add(j, U32.to_nat(x)) : {t2 == _ : U32}; %Equal.sym(U32, U.U(U32.to_nat(x)), x, U322.back(x)) : {t2 == U32.add(U.U(j), _) : U32}; {==}), Equal.trans(U32, U.U(Nat.add(U32.to_nat(s), n)), U32.add(s, U.U(n)), U32.add(i, x), (%U.add(U32.to_nat(s), n) : {_ == U32.add(s, U.U(n)) : U32}; Equal.cong(U32, U32, z => U32.add(z, U.U(n)), U.U(U32.to_nat(s)), s, U322.back(s))), (+l1 = U32.sub(U.U(n), 1); +x3 = U32.sub(l1, i); +s2 = U32.sub(d, x3); -t1 = U32.add(s2, U.U(n)); (%em : {t1 == U32.add(i, _) : U32}; %U322.add.assoc(i, d, 1) : {t1 == _ : U32}; %Equal.trans(U32, U32.add(U32.add(s2, x3), i), U32.add(d, i), U32.add(i, d), Equal.cong(U32, U32, z2 => U32.add(z2, i), U32.add(s2, x3), d, T.sub_add(d, x3)), {\{U32: x2 => \{U32: y => (%Word.add_comm(32n, x2, y) : {U32{Word.add(32n, x2, y)} == U32{_} : U32}; {==}); \{}}; \{}} : @a2: U32 -> @b2: U32 -> {U32.add(a2, b2) == U32.add(b2, a2) : U32}}(d, i)) : {t1 == U32.add(_, 1) : U32}; %Equal.sym(U32, U32.add(U32.add(s2, x3), i), U32.add(s2, U32.add(x3, i)), U322.add.assoc(s2, x3, i)) : {t1 == U32.add(_, 1) : U32}; %Equal.sym(U32, U32.add(x3, i), l1, T.sub_add(l1, i)) : {t1 == U32.add(U32.add(s2, _), 1) : U32}; %Equal.sym(U32, U32.add(U32.add(s2, l1), 1), U32.add(s2, U32.add(l1, 1)), U322.add.assoc(s2, l1, 1)) : {t1 == _ : U32}; %Equal.sym(U32, U32.add(l1, 1), U.U(n), T.sub_add(U.U(n), 1)) : {t1 == U32.add(s2, _) : U32}; {==}))))
  %T.nat_u(j, hj) : {U32.to_nat(i) == _ : Nat}
  %U322.add.sub(U.U(j), x) : {U32.to_nat(i) == U32.to_nat(_) : Nat}
  %Equal.sym(U32, t2, U32.add(i, x), e) : {U32.to_nat(i) == U32.to_nat(U32.sub(_, x)) : Nat}
  %Equal.sym(U32, U32.sub(U32.add(i, x), x), i, U322.add.sub(i, x)) : {U32.to_nat(i) == U32.to_nat(_) : Nat}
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
    ec: K.Yes(Th.Term.is_closed(Def.body(d), 0n)), lv: K.Yes(Lv.Def.is_live(ds, i, Def.body(d)))}

def known_good(+ds: List<&2, Bk.Def>, +i: Nat, +d: Bk.Def, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: Known<ds, i, d>) -> La.Good<ds, i>:
  match d h:
    case Bk.Def{+k, +T, +v, +o} Known{fi, pT, pv, ec, lv}:
      La.Good{d, at,
        (Th.Def.Typed{k, T, v, o, TD.TypedD.th(ds, Nil{}, T, Th.Term.T1(), pT), TD.TypedD.th(ds, Nil{}, v, T, pv), ec, {==}}, lv), fi}

def good_at(m: Maybe<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +i: Nat, +e: {List.get(&2, Bk.Def, ds, i) == m : Maybe<&2, Bk.Def>}, g: I.Good<ds, i>) -> La.Good<ds, i>:
  match m g:
    case None{} I.Good{k, T, v, o, at, _, _, _, _, _}:
      K.none.some(Bk.Def, La.Good<ds, i>, Bk.Def{k, T, v, o}, (%e : {_ == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}; at))
    case Some{+d} I.Good{k, T, v, o, at, fi, pT, pv, ec, lv}:
      known_good(ds, i, d, e,
        (%Equal.sym(Bk.Def, d, Bk.Def{k, T, v, o},
            K.some.inj(Bk.Def, d, Bk.Def{k, T, v, o}, (%e : {_ == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}; at))) : Known<ds, i, _>;
         Known{fi, pT, pv, ec, lv}))

def good_of(+ds: List<&2, Bk.Def>, +i: Nat, g: I.Good<ds, i>) -> La.Good<ds, i>:
  good_at(List.get(&2, Bk.Def, ds, i), ds, i, {==}, g)

def good_lt(-ds: List<&2, Bk.Def>, +i: Nat, g: I.Good<ds, i>, +dl: List<&2, Bk.Def>, el: {ds == dl : List<&2, Bk.Def>}) -> K.Yes(Nat.is_lt(i, List.length(&2, Bk.Def, dl))):
  match g:
    case I.Good{k, T, v, o, at, _, _, _, _, _}:
      K.get.lt(Bk.Def, dl, i, Bk.Def{k, T, v, o}, (%el : {List.get(&2, Bk.Def, _, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}; at))

# the check in which the core said 1 for the def at the index n
type Ran<-ds: List<&2, Bk.Def>, -n: Nat> is Data:
  Ran{
    i: U32, en: {n == U32.to_nat(i) : Nat}, x: St.Ctx, ex: {St.Ctx.ds(x) == ds : List<&2, Bk.Def>}, nb: K.Yes(N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x)))),
    t: Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>}

def ran_good(+ds: List<&2, Bk.Def>, -n: Nat, q: Ran<ds, n>) -> I.Good<ds, n>:
  match q:
    case Ran{+i, en, +x, +ex, nb, t}:
      %Equal.sym(Nat, n, U32.to_nat(i), en) : I.Good<ds, _>
      {\{I.Told: +j => ps => +g => (%Equal.sym(Nat, U32.to_nat(i), j, place_index(16777216, R.DEFS(), List.length(&2, Bk.Def, ds), i, j, {==}, N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), good_lt(ds, j, (%ex : I.Good<_, j>; g), ds, {==})), (%ex : K.Yes(N.fits(32n, List.length(&2, Bk.Def, _))); nb)), (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, _)), i), j); ps))) : I.Good<ds, _>; (%ex : I.Good<_, j>; g)); \{}} : @t2: I.Told<x, Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)> -> I.Good<ds, U32.to_nat(i)>}((%Equal.sym(List<&2, Bk.Def>, St.Ctx.ds(x), ds, ex) : I.Told<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; Co.told_ran(x, Co.Self.U(ds, i), (%ex : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; t))))

def found_ran(+ds: List<&2, Bk.Def>, -i: Nat, f: La.Found<ds, i>) -> Ran<ds, i>:
  match f:
    case La.Found{+cs, +from, +count, +j, read, at, one}:
      -t4 = Te.after.first(cs)
      -t3 = C.Bytes.four(count, Nil{})
      -t2 = U32.to_nat(U32.add(from, U.U(j)))
      -t1 = C.Core.check(U32.to_nat(count), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(count, 1), C.Core.freeze(t4))})
      %Equal.sym(Nat, i, t2, at) : Ran<ds, _>
      +bs = La.Commands.book(cs, Nil{})
      {\{As.ByteOk.no: e => K.ff(Ran<ds, t2>, Equal.sym(Bool, True{}, False{}, e)); \{As.ByteOk.none: e => K.ff(Ran<ds, t2>, Equal.cong(Maybe<List<&2, Bk.Def>>, Bool, m => {\{None: False{}; \{Some: _ => True{}; \{}}} : @m3: Maybe<List<&2, Bk.Def>> -> Bool}(m), None{}, Some{ds}, (%e : {_ == Some{ds} : Maybe<List<&2, Bk.Def>>}; read))); \{As.ByteOk.yes: x => ex => nb => t => Ran{U32.add(from, U.U(j)), {==}, x, Equal.sym(List<&2, Bk.Def>, ds, St.Ctx.ds(x), Equal.cong(Maybe<List<&2, Bk.Def>>, List<&2, Bk.Def>, m => {\{None: ds; \{Some: x2 => x2; \{}}} : @m2: Maybe<List<&2, Bk.Def>> -> List<&2, Bk.Def>}(m), Some{ds}, Some{St.Ctx.ds(x)}, (%read : {_ == Some{St.Ctx.ds(x)} : Maybe<List<&2, Bk.Def>>}; ex))), nb, t}; \{}}}} : @h2: As.ByteOk<bs, Sd.Byte.from_u32(49), U32.add(from, U.U(j))> -> Ran<ds, t2>}(As.reply_at(bs, t1, from, j, Sd.Byte.from_u32(49), Tl.asked(bs, t4, Tl.after(cs, Nil{}, C.Core.first(), Tl.first()), from, count), (%{(%Equal.sym(C.Num, C.Num.next(C.Bytes.four(from, t3)), C.Num{from, t3}, Fo.next_four(from, t3)) : {C.Core.ask(t4, _) == C.Reply.end(t1) : C.Reply}; %Equal.sym(C.Num, C.Num.next(t3), C.Num{count, Nil{}}, Fo.next_four(count, Nil{})) : {C.Core.ask.count(t4, from, _) == C.Reply.end(t1) : C.Reply}; {==}) : {C.Core.run(La.Command.ask(from, count), t4) == C.Reply.end(t1) : C.Reply}} : {La.Bytes.at(La.Reply.bytes(_), Nat.add(12n, j)) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}; one)))

# what the core found, as Data
def found_fact(+ds: List<&2, Bk.Def>, -i: Nat, f: La.Found<ds, i>) -> I.Good<ds, i>:
  ran_good(ds, i, found_ran(ds, i, f))

def found_good(+ds: List<&2, Bk.Def>, +i: Nat, f: La.Found<ds, i>) -> La.Good<ds, i>:
  good_of(ds, i, found_fact(ds, i, f))

def Law.Def() -> La.Law.Def():
  ds => i => f => found_good(ds, i, f)

# A book
# ------

def drop(n: Nat, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match n ds:
    case 0n ds:
      ds
    case 1n+_ Nil{}:
      ds
    case 1n+p Con{_, t}:
      drop(p, t)

def drop_at(p: Nat, ds: List<&2, Bk.Def>, +d: Bk.Def, h: {List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}) -> {drop(p, ds) == Con{d, drop(1n+p, ds)} : List<&2, Bk.Def>}:
  match p ds:
    case p Nil{}:
      K.none.some(Bk.Def, {drop(p, ds) == Con{d, drop(1n+p, ds)} : List<&2, Bk.Def>}, d, h)
    case 0n Con{+x, +t}:
      %K.some.inj(Bk.Def, x, d, h) : {ds == Con{_, t} : List<&2, Bk.Def>}
      {==}
    case 1n+p Con{_, t}:
      drop_at(p, t, d, h)

def defs_next(+ds: List<&2, Bk.Def>, +p: Nat, g: La.Good<ds, p>, rest: D.Defs.Good(ds, 1n+p, drop(1n+p, ds))) -> D.Defs.Good(ds, p, drop(p, ds)):
  match g:
    case La.Good{+d, at, good, _}:
      %Equal.sym(List<&2, Bk.Def>, drop(p, ds), Con{d, drop(1n+p, ds)}, drop_at(p, ds, d, at)) : D.Defs.Good(ds, p, _)
      (good, rest)

def first_of(-ds: List<&2, Bk.Def>, -i: Nat, -d: Bk.Def, h: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, g: La.Good<ds, i>) -> {Lv.Book.index(ds, La.Def.name(d)) == Some{i} : Maybe<&2, Nat>}:
  match g:
    case La.Good{d2, at, _, first}:
      %K.some.inj(Bk.Def, d2, d, (%at : {_ == Some{d} : Maybe<&2, Bk.Def>}; h)) :
        {Lv.Book.index(ds, La.Def.name(_)) == Some{i} : Maybe<&2, Nat>}
      first
