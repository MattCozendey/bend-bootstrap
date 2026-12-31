# What the objects of SPIR-V name
# ===============================
#
# The facts about homes that every user of the incremental engine owes, for the objects and the
# start of this target.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/walk.bend as Wk
import ../../tuning.bend as Tune
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./edit.bend as E

def O() -> Data:
  List<&2, Cd.Body>

def Home.is_def(h: Nt.Home) -> Bool:
  match h:
    case Nt.Home.def{_, _}:
      True{}
    case Nt.Home.rt{}:
      False{}

def Homes.are_defs(hs: List<&2, Nt.Home>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      Sigma<&2, &2, {Home.is_def(h) == True{} : Bool}, _ => Homes.are_defs(rest)>

def Homes.have(hs: List<&2, Nt.Home>, +h: Nt.Home) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{i, rest}:
      Nt.Home.is_eq(i, h) || Homes.have(rest, h)

# An object names defs only
# -------------------------

def words.defs(ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>, h: Homes.are_defs(r)) -> Homes.are_defs(C.Words.homes(ws, r)):
  match ws:
    case Nil{}:
      h
    case Con{Cd.Word32.fn{Nt.Fn.def{_, _, _}}, +rest}:
      ({==}, words.defs(rest, r, h))
    case Con{Cd.Word32.fn{Nt.Fn.rt{_}}, +rest}:
      words.defs(rest, r, h)
    case Con{Cd.Word32.k{_}, +rest}:
      words.defs(rest, r, h)
    case Con{Cd.Word32.label{_}, +rest}:
      words.defs(rest, r, h)
    case Con{Cd.Word32.high{_, _}, +rest}:
      words.defs(rest, r, h)

def bodies.defs(o: O()) -> Homes.are_defs(C.Bodies.homes(o)):
  match o:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{_, _, _, ws}, +rest}:
      words.defs(ws, C.Bodies.homes(rest), bodies.defs(rest))

# It names a home exactly when it is one of its homes
# ---------------------------------------------------

def have.or(a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {b == (c || d) : Bool}) -> {(a || b) == ((a || c) || d) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def words.have(ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>, +h: Nt.Home) ->
  {Homes.have(C.Words.homes(ws, r), h) == (E.Words.names.spec(ws, h) || Homes.have(r, h)) : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{Nt.Fn.def{+s, +k, _}}, +rest}:
      have.or(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Homes.have(C.Words.homes(rest, r), h), E.Words.names.spec(rest, h), Homes.have(r, h), words.have(rest, r, h))
    case Con{Cd.Word32.fn{Nt.Fn.rt{_}}, +rest}:
      words.have(rest, r, h)
    case Con{Cd.Word32.k{_}, +rest}:
      words.have(rest, r, h)
    case Con{Cd.Word32.label{_}, +rest}:
      words.have(rest, r, h)
    case Con{Cd.Word32.high{_, _}, +rest}:
      words.have(rest, r, h)

def bodies.have(o: O(), +h: Nt.Home) -> {E.Bodies.names.spec(o, h) == Homes.have(C.Bodies.homes(o), h) : Bool}:
  match o:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %Equal.sym(Bool, Homes.have(C.Words.homes(ws, C.Bodies.homes(rest)), h), E.Words.names.spec(ws, h) || Homes.have(C.Bodies.homes(rest), h),
        words.have(ws, C.Bodies.homes(rest), h)) : {(E.Words.names.spec(ws, h) || E.Bodies.names.spec(rest, h)) == _ : Bool}
      Equal.cong(Bool, Bool, b => E.Words.names.spec(ws, h) || b, E.Bodies.names.spec(rest, h), Homes.have(C.Bodies.homes(rest), h), bodies.have(rest, h))

def names.have(+o: O(), +h: Nt.Home) -> {Ed.Bodies.names(o, h) == Homes.have(C.Bodies.homes(o), h) : Bool}:
  %Equal.sym(Bool, Ed.Bodies.names(o, h), E.Bodies.names.spec(o, h), E.bodies.names.eq(o, h)) : {_ == Homes.have(C.Bodies.homes(o), h) : Bool}
  bodies.have(o, h)

# The start
# ---------

def start.empty(r: Ed.Runtime, -fs: List<&2, Nt.Fun>) -> {Ed.Linked.empty(Ed.Runtime.box(Ed.Runtime.with(r, fs))) == Ed.Linked.empty(Ed.Runtime.box(r)) : Ed.Linked}:
  match r:
    case Ed.Runtime{_, _, _, _, _}:
      {==}

def words.app(ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>, +q: List<&2, Nt.Home>) ->
  {C.Words.homes(ws, List.append(&2, Nt.Home, r, q)) == List.append(&2, Nt.Home, C.Words.homes(ws, r), q) : List<&2, Nt.Home>}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{Nt.Fn.def{+s, +k, _}}, +rest}:
      Equal.cong(List<&2, Nt.Home>, List<&2, Nt.Home>, xs => Con{Nt.Home.def{s, k}, xs}, C.Words.homes(rest, List.append(&2, Nt.Home, r, q)),
        List.append(&2, Nt.Home, C.Words.homes(rest, r), q), words.app(rest, r, q))
    case Con{Cd.Word32.fn{Nt.Fn.rt{_}}, +rest}:
      words.app(rest, r, q)
    case Con{Cd.Word32.k{_}, +rest}:
      words.app(rest, r, q)
    case Con{Cd.Word32.label{_}, +rest}:
      words.app(rest, r, q)
    case Con{Cd.Word32.high{_, _}, +rest}:
      words.app(rest, r, q)

def body.homes(b: Cd.Body, +xs: O(), +ys: O(), +q: List<&2, Nt.Home>, e: {List.append(&2, Nt.Home, C.Bodies.homes(xs), q) == C.Bodies.homes(ys) : List<&2, Nt.Home>}) ->
  {List.append(&2, Nt.Home, C.Bodies.homes(Con{b, xs}), q) == C.Bodies.homes(Con{b, ys}) : List<&2, Nt.Home>}:
  match b:
    case Cd.Body{_, _, _, +ws}:
      %words.app(ws, C.Bodies.homes(xs), q) : {_ == C.Words.homes(ws, C.Bodies.homes(ys)) : List<&2, Nt.Home>}
      Equal.cong(List<&2, Nt.Home>, List<&2, Nt.Home>, hs => C.Words.homes(ws, hs), List.append(&2, Nt.Home, C.Bodies.homes(xs), q), C.Bodies.homes(ys), e)

def funs.homes(fs: List<&2, Nt.Fun>, +bs: O()) ->
  {List.append(&2, Nt.Home, C.Bodies.homes(C.Funs.bodies(fs, Nil{})), C.Bodies.homes(bs)) == C.Bodies.homes(C.Funs.bodies(fs, bs)) : List<&2, Nt.Home>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      body.homes(Cd.Fun.body(f), C.Funs.bodies(rest, Nil{}), C.Funs.bodies(rest, bs), C.Bodies.homes(bs), funs.homes(rest, bs))

def start.homes(+o: Bd.Own, +fs: List<&2, Nt.Fun>) ->
  {Ed.Runtime.homes(Ed.Runtime.with(Ed.Runtime.own(Lk.Box{}, o), fs)) ==
    C.Bodies.homes(C.Funs.bodies(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(fs, Nil{}))) : List<&2, Nt.Home>}:
  funs.homes(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(fs, Nil{}))

# The frames of the two functions of the linker
# ---------------------------------------------
#
# The header has the largest frame of the program without these two. They never need more than the
# least one, so the largest of all functions is the same.

def Top(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, top, _, _}:
      top

def turn.top() -> {Nat.is_le(Top(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), 8n) == True{} : Bool}:
  {==}

def ins.top(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, top, _}:
      top

def reg.top(-i: U32, -x: Cd.Ref, o: Cd.Out) -> {ins.top(Cd.Reg.put(i, x, o)) == ins.top(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

# no word of a register is a local, so boot has no frame
def fill.top(ws: List<&2, Nt.Wd>, +i: U32, +r: Cd.Out) -> {ins.top(Lk.Regs.fill(ws, i, r)) == ins.top(r) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      %fill.top(rest, U32.inc(i), r) : {ins.top(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))) == _ : Nat}
      reg.top(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))

def out.top(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Top(Cd.Out.body(o, f, k)) == ins.top(o) : Nat}:
  match o:
    case Cd.Out{+n, +top, +xs}:
      {==}

# what boot does after it filled the registers
def Asks(+p: U32, r: Cd.Out) -> Cd.Out:
  Lk.Pages.ask(1, p, p, Cd.Reg.put(16, Cd.Const(p, 0), Cd.Reg.put(17, Lk.Reg.answer(),
    Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), r))))))

def asks.top(b: Bool, r: Cd.Out, +p: U32, +n: U32) ->
  {ins.top(Bool.pick(Cd.Out, b, Lk.Pages.ask(0, U32.sub(n, 1), n, Asks(p, r)), Asks(p, r))) == ins.top(r) : Nat}:
  match b r:
    case True{} Cd.Out{+k, +top, +xs}:
      {==}
    case False{} Cd.Out{+k, +top, +xs}:
      {==}

def boot.top(+regs: List<&2, Nt.Wd>, +n: U32) -> {Top(Cd.Out.body(Lk.Boot.out.of(regs, n), Lk.Fn.boot(), 0n)) == 0n : Nat}:
  +last = Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))
  %fill.top(regs, 8, last) : {Top(Cd.Out.body(Lk.Boot.out.of(regs, n), Lk.Fn.boot(), 0n)) == _ : Nat}
  %asks.top(U32.is_lt(1, n), Lk.Regs.fill(regs, 8, last), U32.from_nat(Rt.Start.pages(~Tune.layout())), n) : {Top(Cd.Out.body(Lk.Boot.out.of(regs, n), Lk.Fn.boot(), 0n)) == _ : Nat}
  out.top(Lk.Boot.out.of(regs, n), Lk.Fn.boot(), 0n)

# The edits of a fresh walk
# -------------------------
#
# They make the program of the walk, its functions in the same order.

def Edit(h: Nt.Home, o: Maybe<&2, O()>, p: Maybe<&2, O()>) -> Be.Edit<O()>:
  Be.Edit{h, o, p}

def first.new(p: Maybe<&2, O()>, +h: Nt.Home, +es: List<&2, Be.Edit<O()>>, +r: O()) ->
  {Rl.Objects.first(Con{Edit(h, None{}, p), es}, r) == Rl.Objects.first(es, List.append(&2, Cd.Body, Maybe.default(&2, O(), p, Nil{}), r)) : O()}:
  match p:
    case None{}:
      {==}
    case Some{+bs}:
      {==}

def fresh.first(ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O()>>, +es: List<&2, Be.Edit<O()>>, +r: O()) ->
  {Rl.Objects.first(Be.Edits.new(~O(), ~Be.Edit<O()>, ~Edit, ts, hs, es), r) == Rl.Objects.first(es, C.Homes.bodies(ts, hs, r)) : O()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      +obj = Wk.Seen.obj(O(), Hm.Homes.get(Wk.Seen<O()>, h, hs))
      %first.new(obj, h, es, C.Homes.bodies(rest, hs, r)) : {Rl.Objects.first(Be.Edits.new(~O(), ~Be.Edit<O()>, ~Edit, rest, hs, Con{Edit(h, None{}, obj), es}), r) == _ : O()}
      fresh.first(rest, hs, Con{Edit(h, None{}, obj), es}, r)

# the program of a walk
def fresh.bodies(+ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O()>>, +r: O()) ->
  {Rl.Objects.first(Be.Edits.new(~O(), ~Be.Edit<O()>, ~Edit, ts, hs, Nil{}), r) == C.Homes.bodies(ts, hs, r) : O()}:
  fresh.first(ts, hs, Nil{}, r)
