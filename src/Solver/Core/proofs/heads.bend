import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../spec.bend as D
import ../../impl.bend as S
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ./impl.bend as I
import ./laws.bend as La
import ./heads_typed.bend as Hd
import ./heads_live.bend as Hl

# What the core found with heads
# ==============================
#
# A check with a goal that is open is a check of the book with a head in its place (./heads_typed.bend).
# The core can not use the body of a head, so what it accepts holds for each body of the goal: `found` for
# any change of bodies, `partial` for the holes of an instance in each world. No log of the reads is needed.

# The book to ask about
# ---------------------

def Def.head(is_head: Bool, plain: Bool, +k: Hd.Name(), T: Bk.Term, v: Bk.Term, o: Bool) -> Bk.Def:
  match is_head:
    case True{}:
      Bk.Def{k, T, Bk.Term.Ref{k}, True{}}
    case False{}:
      Bk.Def{k, T, v, Bool.and(Bool.not(plain), o)}

# the defs of the names hs as heads. A head is opaque, so that the core does not unfold it. It unfolds opaque
# defs when it checks one: plain takes the flags of the other defs away, for such a check
def Defs.heads(ds: List<&2, Bk.Def>, +hs: List<&2, Hd.Name()>, +plain: Bool) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Con{Def.head(Th.Names.has(hs, k), plain, k, T, v, o), Defs.heads(rest, hs, plain)}

# Any bodies
# ----------

# the def j after the change
type Moved<-ds2: List<&2, Bk.Def>, -j: Nat, -k: Hd.Name(), -T: Bk.Term, -v: Bk.Term> is Data:
  Moved{v2: Bk.Term, o2: Bool, e: {List.get(&2, Bk.Def, ds2, j) == Some{Bk.Def{k, T, v2, o2}} : Maybe<&2, Bk.Def>}, b: Hd.BodyOf<k, v, v2>}

def none_some(-P: Type, -d: Bk.Def, e: {None{} == Some{d} : Maybe<&2, Bk.Def>}) -> P:
  K.none.some(Bk.Def, P, d, e)

def moved_here(+k1: Hd.Name(), +T1: Bk.Term, +v1: Bk.Term, +o1: Bool, +v2: Bk.Term, +o2: Bool, -rest: List<&2, Bk.Def>, -k: Hd.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, b: Hd.BodyOf<k1, v1, v2>, +ed: {Bk.Def{k1, T1, v1, o1} == Bk.Def{k, T, v, o} : Bk.Def}) -> Moved<Con{Bk.Def{k1, T1, v2, o2}, rest}, 0n, k, T, v>:
  +ek = Equal.cong(Bk.Def, Hd.Name(), d => Hd.Def.name(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, ed)
  +eT = Equal.cong(Bk.Def, Bk.Term, d => Hd.Def.type(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, ed)
  +ev = Equal.cong(Bk.Def, Bk.Term, d => Hd.Def.body(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, ed)
  Moved{v2, o2,
    (%ek : {Some{Bk.Def{k1, T1, v2, o2}} == Some{Bk.Def{_, T, v2, o2}} : Maybe<&2, Bk.Def>}; %eT : {Some{Bk.Def{k1, T1, v2, o2}} == Some{Bk.Def{k1, _, v2, o2}} : Maybe<&2, Bk.Def>}; {==}),
    (%ek : Hd.BodyOf<_, v, v2>; %ev : Hd.BodyOf<k1, _, v2>; b)}

def moved_next(-d: Bk.Def, -ds2: List<&2, Bk.Def>, -j: Nat, -k: Hd.Name(), -T: Bk.Term, -v: Bk.Term, m: Moved<ds2, j, k, T, v>) -> Moved<Con{d, ds2}, 1n+j, k, T, v>:
  match m:
    case Moved{v2, o2, e, b}:
      Moved{v2, o2, e, b}

def moved(ds: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>, hd: Hd.Heads(ds, ds2), j: Nat, -k: Hd.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> Moved<ds2, j, k, T, v>:
  match ds ds2 hd j:
    case Nil{} _ _ j:
      none_some(Moved<ds2, j, k, T, v>, Bk.Def{k, T, v, o}, e)
    case Con{Bk.Def{+k1, +T1, +v1, +o1}, _} Con{Bk.Def{+k2, +T2, +v2, +o2}, +rest2} Tuple{ek, Tuple{eT, Tuple{b, _}}} 0n:
      %ek : Moved<Con{Bk.Def{_, T2, v2, o2}, rest2}, 0n, k, T, v>
      %eT : Moved<Con{Bk.Def{k1, _, v2, o2}, rest2}, 0n, k, T, v>
      moved_here(k1, T1, v1, o1, v2, o2, rest2, k, T, v, o, b, K.some.inj(Bk.Def, Bk.Def{k1, T1, v1, o1}, Bk.Def{k, T, v, o}, e))
    case Con{_, rest} Con{+d2, +rest2} Tuple{_, Tuple{_, Tuple{_, hd}}} 1n+p:
      moved_next(d2, rest2, p, k, T, v, moved(rest, rest2, hd, p, k, T, v, o, e))
    case Con{_, _} Nil{} hd j:
      Empty.absurd(Moved<Nil{}, j, k, T, v>, hd)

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

def good_same(+ds2: List<&2, Bk.Def>, +j: Nat, +k: Hd.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, at: {List.get(&2, Bk.Def, ds2, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, fi: {Lv.Book.index(ds2, k) == Some{j} : Maybe<&2, Nat>},
  pT: TD.TypedD<ds2, Nil{}, T, Th.Term.T1()>, pv: TD.TypedD<ds2, Nil{}, v, T>, ec: {Th.Term.is_closed(v, 0n) == True{} : Bool}, lv: {Lv.Def.is_live(ds2, j, v) == True{} : Bool}) -> I.Good<ds2, j>:
  I.Good{k, T, v, o, at, fi, pT, pv, ec, lv}

def good_moved(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +j: Nat, +k: Hd.Name(), +T: Bk.Term, +v: Bk.Term, +fi: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>},
  pT: TD.TypedD<ds, Nil{}, T, Th.Term.T1()>, pv: TD.TypedD<ds, Nil{}, v, T>, ec: {Th.Term.is_closed(v, 0n) == True{} : Bool}, lv: {Lv.Def.is_live(ds, j, v) == True{} : Bool}, m: Moved<ds2, j, k, T, v>) -> I.Good<ds2, j>:
  match m:
    case Moved{+v2, +o2, e, Hd.BodyOf.same{b}}:
      good_same(ds2, j, k, T, v, o2, (%Equal.sym(Bk.Term, v, v2, b) : {List.get(&2, Bk.Def, ds2, j) == Some{Bk.Def{k, T, _, o2}} : Maybe<&2, Bk.Def>}; e),
        Equal.trans(Maybe<&2, Nat>, Lv.Book.index(ds2, k), Lv.Book.index(ds, k), Some{j}, Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, k), Lv.Book.index(ds2, k), Hl.index(ds, ds2, hd, k)), fi),
        Hd.typed(ds, ds2, hd, Nil{}, T, Th.Term.T1(), pT), Hd.typed(ds, ds2, hd, Nil{}, v, T, pv), ec,
        Equal.trans(Bool, Lv.Def.is_live(ds2, j, v), Lv.Def.is_live(ds, j, v), True{}, Equal.sym(Bool, Lv.Def.is_live(ds, j, v), Lv.Def.is_live(ds2, j, v), Hl.is_live(ds, ds2, hd, j, v)), lv))
    case Moved{+v2, +o2, e, Hd.BodyOf.head{b}}:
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

# the core accepts the def j in the book ds with heads, so j is good in each book with bodies in their place.
# No body is asked to be good
def found(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +j: Nat, f: L.Found<ds, j>) -> L.Good<ds2, j>:
  La.good_of(ds2, j, fact(ds, ds2, hd, j, La.found_fact(ds, j, f)))

# The holes of an instance
# ------------------------

def body_out_if(b: Bool, -r: Bool, -x: Bk.Term, -y: Bk.Term, -v: Bk.Term, h: {Bool.or(b, r) == False{} : Bool}, ih: @e: {r == False{} : Bool} -> {y == v : Bk.Term}) -> {D.World.body.if(b, x, y) == v : Bk.Term}:
  match b:
    case True{}:
      K.ff({x == v : Bk.Term}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      ih(h)

def body_out(open: List<&2, Hd.Name()>, world: List<&2, Bk.Term>, +k: Hd.Name(), +v: Bk.Term, +h: {Th.Names.has(open, k) == False{} : Bool}) -> {D.World.body(open, world, k, v) == v : Bk.Term}:
  match open world:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+n, +names} Con{+x, +xs}:
      body_out_if(Sd.Name.is_eq(n, k), Th.Names.has(names, k), x, D.World.body(names, xs, k, v), v, h, e => body_out(names, xs, k, v, e))

def heads_def(b: Bool, -plain: Bool, +k: Hd.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +open: List<&2, Hd.Name()>, +world: List<&2, Bk.Term>, -r: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>, eb: {Th.Names.has(open, k) == b : Bool}, ih: Hd.Heads(r, r2)) ->
  Hd.Heads(Con{Def.head(b, plain, k, T, v, o), r}, Con{Bk.Def{k, T, D.World.body(open, world, k, v), o}, r2}):
  match b:
    case True{}:
      ({==}, ({==}, (Hd.BodyOf.head{{==}}, ih)))
    case False{}:
      ({==}, ({==}, (Hd.BodyOf.same{Equal.sym(Bk.Term, D.World.body(open, world, k, v), v, body_out(open, world, k, v, eb))}, ih)))

# with the holes as heads, the book is that of each world
def heads_fill(ds: List<&2, Bk.Def>, +open: List<&2, Hd.Name()>, +world: List<&2, Bk.Term>, -plain: Bool) -> Hd.Heads(Defs.heads(ds, open, plain), D.Defs.fill(ds, open, world)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      heads_def(Th.Names.has(open, k), plain, k, T, v, o, open, world, Defs.heads(rest, open, plain), D.Defs.fill(rest, open, world), {==}, heads_fill(rest, open, world, plain))

def Instance.heads(i: S.Instance, plain: Bool) -> List<&2, Bk.Def>:
  match i:
    case S.Instance{ds, open}:
      Defs.heads(ds, open, plain)

# one check of the def j with the holes as heads holds in each world, of any length and with any bodies
def partial(i: S.Instance, +world: List<&2, Bk.Term>, +plain: Bool, +j: Nat, f: L.Found<Instance.heads(i, plain), j>) -> L.Good<D.Instance.fill(i, world), j>:
  match i:
    case S.Instance{+ds, +open}:
      found(Defs.heads(ds, open, plain), D.Defs.fill(ds, open, world), heads_fill(ds, open, world, plain), j, f)
