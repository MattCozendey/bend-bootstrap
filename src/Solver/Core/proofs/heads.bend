import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ./impl.bend as I
import ./heads_typed.bend as Hd
import ./heads_live.bend as Hl
import ../../../Shared/proofs/split.bend as By

# What the core found with heads
# ==============================
#
# A check with a goal that is open is a check of the book with a head in its place (./heads_typed.bend).
# The core can not use the body of a head, so what it accepts holds for each body of the goal: `found` for
# any change of bodies, `partial` for the holes of an instance in each world. No log of the reads is needed.

# Any bodies
# ----------

# the def j after the change
type Moved<-ds2: List<&2, Bk.Def>, -j: Nat, -k: Hd.Name(), -T: Bk.Term, -v: Bk.Term> is Data:
  Moved{v2: Bk.Term, o2: Bool, e: {List.get(&2, Bk.Def, ds2, j) == Some{Bk.Def{k, T, v2, o2}} : Maybe<&2, Bk.Def>}, b: Hd.BodyOf<k, v, v2>}

def moved(ds: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>, hd: Hd.Heads(ds, ds2), j: Nat, -k: Hd.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> Moved<ds2, j, k, T, v>:
  match ds ds2 hd j:
    case Nil{} _ _ j:
      K.none.some(Bk.Def, Moved<ds2, j, k, T, v>, Bk.Def{k, T, v, o}, e)
    case Con{Bk.Def{+k1, +T1, +v1, +o1}, _} Con{Bk.Def{_, +T2, +v2, +o2}, +rest2} Tuple{ek, Tuple{eT, Tuple{b, _}}} 0n:
      %ek : Moved<Con{Bk.Def{_, T2, v2, o2}, rest2}, 0n, k, T, v>
      %eT : Moved<Con{Bk.Def{k1, _, v2, o2}, rest2}, 0n, k, T, v>
      +ek2 = Equal.cong(Bk.Def, Hd.Name(), d => Hd.Def.name(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, K.some.inj(Bk.Def, Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, e))
      +eT2 = Equal.cong(Bk.Def, Bk.Term, d => Hd.Def.type(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, K.some.inj(Bk.Def, Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, e))
      +ev = Equal.cong(Bk.Def, Bk.Term, d => Hd.Def.body(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, K.some.inj(Bk.Def, Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, e))
      Moved{v2, o2, (%ek2 : {Some{Bk.Def{k1, T1, v2, o2}} == Some{Bk.Def{_, T, v2, o2}} : Maybe<&2, Bk.Def>}; %eT2 : {Some{Bk.Def{k1, T1, v2, o2}} == Some{Bk.Def{k1, _, v2, o2}} : Maybe<&2, Bk.Def>}; {==}), (%ek2 : Hd.BodyOf<_, v, v2>; %ev : Hd.BodyOf<k1, _, v2>; b)}
    case Con{_, rest} Con{+d2, +rest2} Tuple{_, Tuple{_, Tuple{_, hd}}} 1n+p:
      {\{Moved: +w3218 => +w3219 => +w3220 => +w3221 => Moved{w3218, w3219, w3220, w3221}; \{}} : @m2: Moved<rest2, p, k, T, v> -> Moved<Con{d2, rest2}, 1n+p, k, T, v>}(moved(rest, rest2, hd, p, k, T, v, o, e))
    case Con{_, _} Nil{} hd j:
      Empty.absurd(Moved<ds2, j, k, T, v>, hd)

# a head is not live: its body calls the def itself, with no descent
def self_dead(+j: Nat) -> {Lv.Bool.or_else(Nat.is_lt(j, j), u => Lv.Term.called.own(Nat.is_eq(j, j), u => EQ{})) == False{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      self_dead(p)

def head_dead(-ds: List<&2, Bk.Def>, +j: Nat, -k: Hd.Name(), fi: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>}) -> {Lv.Def.is_live(ds, j, Bk.Term.Ref{k}) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, k), Some{j}, fi) : {Lv.Term.called.at(_, j, u => EQ{}) == False{} : Bool}
  self_dead(j)

def good_moved(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +j: Nat, +k: Hd.Name(), +T: Bk.Term, +v: Bk.Term, +fi: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>},
  pT: TD.TypedD<ds, Nil{}, T, Th.Term.T1()>, pv: TD.TypedD<ds, Nil{}, v, T>, ec: {Th.Term.is_closed(v, 0n) == True{} : Bool}, lv: {Lv.Def.is_live(ds, j, v) == True{} : Bool}, m: Moved<ds2, j, k, T, v>) -> I.Good<ds2, j>:
  match m:
    case Moved{+v2, +o2, e, Hd.BodyOf.same{b}}:
      I.Good{k, T, v, o2, (%Equal.sym(Bk.Term, v, v2, b) : {List.get(&2, Bk.Def, ds2, j) == Some{Bk.Def{k, T, _, o2}} : Maybe<&2, Bk.Def>}; e), Equal.trans(Maybe<&2, Nat>, Lv.Book.index(ds2, k), Lv.Book.index(ds, k), Some{j}, Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, k), Lv.Book.index(ds2, k), Hl.index(ds, ds2, hd, k)), fi), Hd.typed(ds, ds2, hd, Nil{}, T, Th.Term.T1(), pT), Hd.typed(ds, ds2, hd, Nil{}, v, T, pv), ec, Equal.trans(Bool, Lv.Def.is_live(ds2, j, v), Lv.Def.is_live(ds, j, v), True{}, Equal.sym(Bool, Lv.Def.is_live(ds, j, v), Lv.Def.is_live(ds2, j, v), Hl.is_live(ds, ds2, hd, j, v)), lv)}
    case Moved{_, _, _, Hd.BodyOf.head{b}}:
      K.ff(I.Good<ds2, j>, Equal.trans(Bool, False{}, Lv.Def.is_live(ds, j, Bk.Term.Ref{k}), True{}, Equal.sym(Bool, Lv.Def.is_live(ds, j, Bk.Term.Ref{k}), False{}, head_dead(ds, j, k, fi)), (%b : {Lv.Def.is_live(ds, j, _) == True{} : Bool}; lv)))

# the name of the def j is not in the evidence, so it is read from the book
def Name.at(m: Maybe<&2, Bk.Def>) -> Hd.Name():
  match m:
    case Some{Bk.Def{k, _, _, _}}:
      k
    case None{}:
      Nil{}

def fact(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +j: Nat, g: I.Good<ds, j>) -> I.Good<ds2, j>:
  match g:
    case I.Good{k, +T, +v, +o, +at, fi, pT, pv, ec, lv}:
      +n = Name.at(List.get(&2, Bk.Def, ds, j))
      +en = {Equal.cong(Maybe<&2, Bk.Def>, Hd.Name(), m => Name.at(m), Some{Bk.Def{k, T, v, o}}, List.get(&2, Bk.Def, ds, j), Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, j), Some{Bk.Def{k, T, v, o}}, at)) : {k == n : Hd.Name()}}
      good_moved(ds, ds2, hd, j, n, T, v, (%en : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}; fi), pT, pv, ec, lv,
        moved(ds, ds2, hd, j, n, T, v, o, (%en : {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; at)))

def body_out(open: List<&2, Hd.Name()>, world: List<&2, Bk.Term>, +k: Hd.Name(), +v: Bk.Term, +h: {Th.Names.has(open, k) == False{} : Bool}) -> {D.World.body(open, world, k, v) == v : Bk.Term}:
  match open world:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+n, +names} Con{+x, +xs}:
      By.bool(Sd.Name.is_eq(n, k), b => @h2: {Bool.or(b, Th.Names.has(names, k)) == False{} : Bool} -> {D.World.body.if(b, x, D.World.body(names, xs, k, v)) == v : Bk.Term}, h2 => K.ff({x == v : Bk.Term}, Equal.sym(Bool, True{}, False{}, h2)), h2 => body_out(names, xs, k, v, h2))(h)
