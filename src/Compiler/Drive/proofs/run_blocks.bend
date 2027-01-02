# Drive: the blocks of a home, by their numbers
# =============================================
#
# In a list whose blocks have the names of a home, from a number on, the block of a name
# is the one at this place. The optimizer has its last block first.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Face/impl.bend as Fc
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flat/impl.bend as Fa
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./val_num.bend as Nu
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_look.bend as Lo
import ./prog_find.bend as P
import ./prog_list.bend as L
import ./prog_opt.bend as O
import ../../../Shared/proofs/split.bend as By

# two names of a home are the same when their numbers are
def fn.number(h: Nt.Home, +u: Nat, +v: Nat) -> {Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, v)) == Nat.is_eq(u, v) : Bool}:
  match h:
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Bool, Nt.Side.is_eq(s, s), True{}, O.side.refl(s)) : {Bool.and(Bool.and(_, Sd.Name.is_eq(k, k)), Nat.is_eq(u, v)) == Nat.is_eq(u, v) : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.and(Bool.and(True{}, _), Nat.is_eq(u, v)) == Nat.is_eq(u, v) : Bool}
      {==}
    case Nt.Home.rt{}:
      {==}

# a block of another number, and the one of this number
def number.skip(+h: Nt.Home, +u: Nat, +v: Nat, -w: Fl.Way, -n: Nat, -c: Fl.Code, -rest: List<&2, Fl.Block>, q: {Nat.is_eq(u, v) == False{} : Bool}) ->
  {Fl.Block.find(Con{Fl.Block{Nt.Home.fn(h, u), w, n, c}, rest}, Nt.Home.fn(h, v)) == Fl.Block.find(rest, Nt.Home.fn(h, v)) : Maybe<&2, Fl.Block>}:
  %Equal.sym(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, v)), False{}, Equal.trans(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, v)), Nat.is_eq(u, v), False{}, fn.number(h, u, v), q)) :
    {Fl.Block.find.if(_, Fl.Block{Nt.Home.fn(h, u), w, n, c}, z => Fl.Block.find(rest, Nt.Home.fn(h, v))) == Fl.Block.find(rest, Nt.Home.fn(h, v)) : Maybe<&2, Fl.Block>}
  {==}

def number.hit(+h: Nt.Home, +v: Nat, -w: Fl.Way, -n: Nat, -c: Fl.Code, -rest: List<&2, Fl.Block>) ->
  {Fl.Block.find(Con{Fl.Block{Nt.Home.fn(h, v), w, n, c}, rest}, Nt.Home.fn(h, v)) == Some{Fl.Block{Nt.Home.fn(h, v), w, n, c}} : Maybe<&2, Fl.Block>}:
  %Equal.sym(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, v), Nt.Home.fn(h, v)), True{}, O.fn.refl(Nt.Home.fn(h, v))) :
    {Fl.Block.find.if(_, Fl.Block{Nt.Home.fn(h, v), w, n, c}, z => Fl.Block.find(rest, Nt.Home.fn(h, v))) == Some{Fl.Block{Nt.Home.fn(h, v), w, n, c}} : Maybe<&2, Fl.Block>}
  {==}

# Places
# ------

def Hit(-bs: List<&2, Fl.Block>, -f: Nt.Fn, -b: Fl.Block) -> Data:
  {Fl.Block.find(bs, f) == Some{b} : Maybe<&2, Fl.Block>}

# the block of the number v is at this place, from m on
def Place(-bs: List<&2, Fl.Block>, -m: Nat, -v: Nat, -b: Fl.Block) -> Data:
  Sigma<&2, &2, Nat, i => R.P2({v == Nat.add(i, m) : Nat}, {List.get(&2, Fl.Block, bs, i) == Some{b} : Maybe<&2, Fl.Block>})>

def find.place(cs: List<&2, Fl.Block>, +h: Nt.Home, +m: Nat, +v: Nat, +b: Fl.Block, +n: R.True(Fs.Blocks.are_of(cs, h, m)), e: Hit(cs, Nt.Home.fn(h, v), b)) -> Place(cs, m, v, b):
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, Place(cs, m, v, b), b, e)
    case Con{+c, +rest}:
      {\{True: q2 => e3 => ih2 => (0n, (Equal.sym(Nat, m, v, Nu.eq.nat(m, v, (%fn.number(h, m, v) : R.True(_); (%P.at.name(c, Nt.Home.fn(h, m), Nt.Home.fn(h, v), K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, m)), Fs.Blocks.are_of(rest, h, 1n+m), n)) : R.True(_); q2)))), e3)); \{False: q2 => e3 => ih2 => {\{Tuple: +i => \{Tuple: e22 => g => (1n+i, (Equal.trans(Nat, v, Nat.add(i, 1n+m), 1n+Nat.add(i, m), e22, T.add.succ(i, m)), g)); \{}}; \{}} : @p2: Place(rest, 1n+m, v, b) -> Place(Con{c, rest}, m, v, b)}(ih2(e3)); \{}}} : @hit2: Bool -> @q2: {Fl.Block.is_at(c, Nt.Home.fn(h, v)) == hit2 : Bool} -> @e3: {Fl.Block.find.if(hit2, c, u => Fl.Block.find(rest, Nt.Home.fn(h, v))) == Some{b} : Maybe<&2, Fl.Block>} -> @ih2: (@e3: Hit(rest, Nt.Home.fn(h, v), b) -> Place(rest, 1n+m, v, b)) -> Place(Con{c, rest}, m, v, b)}(Fl.Block.is_at(c, Nt.Home.fn(h, v)), {==}, e, e2 => find.place(rest, h, 1n+m, v, b, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, m)), Fs.Blocks.are_of(rest, h, 1n+m), n), e2))

# from 0 on, the number is the place
def find.get(+cs: List<&2, Fl.Block>, +h: Nt.Home, +v: Nat, +b: Fl.Block, n: R.True(Fs.Blocks.are_of(cs, h, 0n)), e: Hit(cs, Nt.Home.fn(h, v), b)) -> {List.get(&2, Fl.Block, cs, v) == Some{b} : Maybe<&2, Fl.Block>}:
  {\{Tuple: +i => \{Tuple: e2 => g => (%Equal.sym(Nat, v, i, Equal.trans(Nat, v, Nat.add(i, 0n), i, e2, T.add.zero(i))) : {List.get(&2, Fl.Block, cs, _) == Some{b} : Maybe<&2, Fl.Block>}; g); \{}}; \{}} : @p2: Place(cs, 0n, v, b) -> {List.get(&2, Fl.Block, cs, v) == Some{b} : Maybe<&2, Fl.Block>}}(find.place(cs, h, 0n, v, b, n, e))

# Blocks that go down
# -------------------

# some block has the name f
def Some.block(-bs: List<&2, Fl.Block>, -f: Nt.Fn) -> Data:
  Sigma<&2, &2, Fl.Block, b => Hit(bs, f, b)>

def less.not(v: Nat, m: Nat, l: T.Le(1n+v, 1n+m), q: {Nat.is_eq(m, v) == False{} : Bool}) -> T.Le(1n+v, m):
  match v m:
    case 0n 0n:
      K.ft(T.Le(1n, 0n), q)
    case 0n 1n+m2:
      T.le.zero(m2)
    case 1n+v2 0n:
      l
    case 1n+v2 1n+m2:
      less.not(v2, m2, l, q)

# below n each number has a block
def down.has(cs: List<&2, Fl.Block>, +h: Nt.Home, n: Nat, +v: Nat, +l: T.Le(1n+v, n), d: L.Down(cs, h, n)) -> Some.block(cs, Nt.Home.fn(h, v)):
  match cs n:
    case Nil{} 0n:
      K.ff(Some.block(cs, Nt.Home.fn(h, v)), l)
    case Con{+c, +rest} 1n+(+m):
      (+a, d2) = d
      {\{True: q2 => ih2 => (c, {==}); \{False: q2 => ih2 => ih2(q2); \{}}} : @hit2: Bool -> @q2: {Fl.Block.is_at(c, Nt.Home.fn(h, v)) == hit2 : Bool} -> @ih2: (@q2: {Fl.Block.is_at(c, Nt.Home.fn(h, v)) == False{} : Bool} -> Some.block(rest, Nt.Home.fn(h, v))) -> Sigma<&2, &2, Fl.Block, b => {Fl.Block.find.if(hit2, c, u => Fl.Block.find(rest, Nt.Home.fn(h, v))) == Some{b} : Maybe<&2, Fl.Block>}>}(Fl.Block.is_at(c, Nt.Home.fn(h, v)), {==}, q => down.has(rest, h, m, v, less.not(v, m, l, (%fn.number(h, m, v) : {_ == False{} : Bool}; (%P.at.name(c, Nt.Home.fn(h, m), Nt.Home.fn(h, v), a) : {_ == False{} : Bool}; q))), d2))
    case Nil{} 1n+(_):
      Empty.absurd(Some.block(cs, Nt.Home.fn(h, v)), d)
    case Con{_, _} 0n:
      Empty.absurd(Some.block(cs, Nt.Home.fn(h, v)), d)

# so it has in the order of the program
def rev.has(+cs: List<&2, Fl.Block>, +h: Nt.Home, +n: Nat, +v: Nat, l: T.Le(1n+v, n), +d: L.Down(cs, h, n)) -> Some.block(Fa.Blocks.rev(cs, Nil{}), Nt.Home.fn(h, v)):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fa.Blocks.rev(cs, Nil{}), Nt.Home.fn(h, v)), Fl.Block.find(cs, Nt.Home.fn(h, v)), L.rev.same(cs, h, n, Nt.Home.fn(h, v), d)) : Sigma<&2, &2, Fl.Block, b => {_ == Some{b} : Maybe<&2, Fl.Block>}>
  down.has(cs, h, n, v, l, d)

# the template of the number v, in the list by names and in the world
def todos.find(td: List<&2, Dr.Todo>, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +v: Nat, +t: Dr.Tpl, +e: Lo.Found(B.Todos.specs(td, Dr.Ctx{o, d, ns}), Nt.Home.fn(o, v), t)) -> {S.Todos.find(td, v) == Some{t} : Maybe<&2, Dr.Tpl>}:
  match td:
    case Nil{}:
      e
    case Con{Dr.Todo{+u, +t0}, +rest}:
      By.bool(Nat.is_eq(u, v), hit => @q: {Nt.Fn.is_eq(Nt.Home.fn(o, u), Nt.Home.fn(o, v)) == hit : Bool} -> {S.Todos.find.if(hit, t0, u2 => S.Todos.find(rest, v)) == Some{t} : Maybe<&2, Dr.Tpl>}, q => (%q : {D.Spec.find.if(_, t0, u2 => D.Spec.find(B.Todos.specs(rest, Dr.Ctx{o, d, ns}), Nt.Home.fn(o, v))) == Some{t} : Maybe<&2, Dr.Tpl>}; e), q => todos.find(rest, o, d, ns, v, t, (%q : {D.Spec.find.if(_, t0, u2 => D.Spec.find(B.Todos.specs(rest, Dr.Ctx{o, d, ns}), Nt.Home.fn(o, v))) == Some{t} : Maybe<&2, Dr.Tpl>}; e)))(fn.number(o, u, v))
