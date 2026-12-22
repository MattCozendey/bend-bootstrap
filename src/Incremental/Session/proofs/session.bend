# The engine: law 1 from its parts
# ================================
#
# A session is right when its engine is the one of some operations, whose book is that of
# the session, and its host has the pieces of the turns that the engine had. One compile
# keeps this, and then the host has the module of a fresh compile (compile.good).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/numbers.bend as Nb
import ../../../Compiler/Link/proofs/num_reg.bend as G
import ../../../Compiler/Link/proofs/num_edit.bend as E
import ../../../Compiler/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as Inc
import ../impl.bend as En
import ../spec.bend as Sp
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La

def Bytes() -> Data:
  List<&2, Word(8n)>

def Mod() -> Data:
  Maybe<&2, Bytes()>

def Pieces() -> Data:
  List<&2, Lk.Piece>

# Engines
# -------

def with.last(st: En.Engine, -la: En.Last, -pl: Bool) -> {En.Engine.last(En.Engine.linked(En.Engine.with(st, la), pl)) == la : En.Last}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _}:
      {==}

def with.with(st: En.Engine, -la: En.Last, -lb: En.Last) -> {En.Engine.with(En.Engine.with(st, la), lb) == En.Engine.with(st, lb) : En.Engine}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _}:
      {==}

def with.runtime(st: En.Engine, -la: En.Last) -> {En.Engine.runtime(En.Engine.with(st, la)) == En.Engine.runtime(st) : Ob.Obj}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _}:
      {==}

def with.defs(st: En.Engine, -la: En.Last) -> {En.Engine.defs(En.Engine.with(st, la)) == En.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _}:
      {==}

def with.known(st: En.Engine, -la: En.Last) -> {En.Engine.known(En.Engine.with(st, la)) == En.Engine.known(st) : Bd.Known}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _}:
      {==}

# the program without the optimizer
def Bare(+st: En.Engine) -> Lk.Step:
  Bd.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st)))

# it does not rest on the last program
def bare.with(+st: En.Engine, +la: En.Last) -> {Bare(st) == Bare(En.Engine.with(st, la)) : Lk.Step}:
  %Equal.sym(Ob.Obj, En.Engine.runtime(En.Engine.with(st, la)), En.Engine.runtime(st), with.runtime(st, la)) : {Bare(st) == Bd.Book.step(_, En.Engine.defs(En.Engine.with(st, la)), Bd.Known.plain(En.Engine.known(En.Engine.with(st, la)))) : Lk.Step}
  %Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(En.Engine.with(st, la)), En.Engine.defs(st), with.defs(st, la)) : {Bare(st) == Bd.Book.step(En.Engine.runtime(st), _, Bd.Known.plain(En.Engine.known(En.Engine.with(st, la)))) : Lk.Step}
  %Equal.sym(Bd.Known, En.Engine.known(En.Engine.with(st, la)), En.Engine.known(st), with.known(st, la)) : {Bare(st) == Bd.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(_)) : Lk.Step}
  {==}

# Modules
# -------

def module.if(+l: Lk.Linked) -> {Lk.Linked.module.if(Lk.Linked.fits(l), l) == Lk.Linked.module(l) : Mod()}:
  {==}

def module.true(+l: Lk.Linked) -> {Some{Lk.Linked.bytes(l)} == Lk.Linked.module.if(True{}, l) : Mod()}:
  {==}

def module.false(+l: Lk.Linked) -> {None{} == Lk.Linked.module.if(False{}, l) : Mod()}:
  {==}

# a program that fits has its bytes as its module
def module.some(+l: Lk.Linked, e: {Lk.Linked.fits(l) == True{} : Bool}) -> {Lk.Linked.module(l) == Some{Lk.Linked.bytes(l)} : Mod()}:
  %module.if(l) : {_ == Some{Lk.Linked.bytes(l)} : Mod()}
  %Equal.sym(Bool, Lk.Linked.fits(l), True{}, e) : {Lk.Linked.module.if(_, l) == Some{Lk.Linked.bytes(l)} : Mod()}
  %module.true(l) : {_ == Some{Lk.Linked.bytes(l)} : Mod()}
  {==}

def module.none(+l: Lk.Linked, e: {Lk.Linked.fits(l) == False{} : Bool}) -> {Lk.Linked.module(l) == None{} : Mod()}:
  %module.if(l) : {_ == None{} : Mod()}
  %Equal.sym(Bool, Lk.Linked.fits(l), False{}, e) : {Lk.Linked.module.if(_, l) == None{} : Mod()}
  %module.false(l) : {_ == None{} : Mod()}
  {==}

# A program from nothing
# ----------------------

# the first turn
def First(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> Tn.Turn:
  Tn.Turn{rt, es, Nm.Trie.empty{}, Nil{}}

def none.linked() -> {Lk.Linked.empty() == Tn.Turns.linked(Nil{}) : Lk.Linked}:
  {==}

# for any ts: so Bend stops at them
def step.first(+rt: Ob.Obj, +es: List<&2, Lk.Edit>, +ts: Tn.Turns()) -> {Tn.Turn.step(First(rt, es), ts) == Lk.Linked.step(Tn.Turns.linked(ts), rt, es) : Lk.Step}:
  {==}

def first.step(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> {Tn.Turn.step(First(rt, es), Nil{}) == Lk.Linked.step(Lk.Linked.empty(), rt, es) : Lk.Step}:
  %Equal.sym(Lk.Linked, Lk.Linked.empty(), Tn.Turns.linked(Nil{}), none.linked()) : {Tn.Turn.step(First(rt, es), Nil{}) == Lk.Linked.step(_, rt, es) : Lk.Step}
  step.first(rt, es, Nil{})

def turns.linked(+t: Tn.Turn, +ts: Tn.Turns()) -> {Tn.Turns.linked(Con{t, ts}) == Lk.Step.linked(Tn.Turn.step(t, ts)) : Lk.Linked}:
  {==}

def first.linked(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> {Tn.Turns.linked(Con{First(rt, es), Nil{}}) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, es)) : Lk.Linked}:
  %first.step(rt, es) : {Tn.Turns.linked(Con{First(rt, es), Nil{}}) == Lk.Step.linked(_) : Lk.Linked}
  turns.linked(First(rt, es), Nil{})

# the program before a step
def Step.before(s: Lk.Step) -> Lk.Linked:
  match s:
    case Lk.Step{o, _, _, _, _}:
      o

# the step s starts from no function
def New(+s: Lk.Step) -> Data:
  {Nat.is_eq(Lk.Linked.count(Step.before(s)), 0n) == True{} : Bool}

def new.if(b: Bool, +l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Lk.Edit>, +deep: Nat, e: {Nat.is_eq(Lk.Linked.count(l), 0n) == True{} : Bool}) -> New(Lk.Step.if(b, l, m, es, deep)):
  match b:
    case True{}:
      e
    case False{}:
      {==}

def new.again(b: Bool, +s: Lk.Step, +deep: Nat, e: New(s)) -> New(Lk.Step.again(b, s, deep)):
  match b:
    case True{}:
      e
    case False{}:
      {==}

def new.step(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, e: {Nat.is_eq(Lk.Linked.count(l), 0n) == True{} : Bool}) -> New(Lk.Linked.step(l, rt, es)):
  +d = Lk.Pages.depth()
  +s = Mk.Tried(l, rt, es, d)
  %Equal.sym(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(s), s, d), Mk.step.is(l, rt, es)) : New(_)
  new.again(Lk.Step.keeps(s), s, d, new.if(Mk.Starts(l, rt, es), l, Lk.Linked.edited(l, rt, es), es, d, e))

def empty.count() -> {Nat.is_eq(Lk.Linked.count(Lk.Linked.empty()), 0n) == True{} : Bool}:
  {==}

# all of a program from nothing goes out
def homes.new(b: Bool, -c: Bool, -l: Lk.Linked, +es: List<&2, Lk.Edit>, -ps: List<&2, Lk.Put>, -us: Tn.Users(), -os: List<&2, Nt.Home>, e: {b == True{} : Bool}) -> {En.Edits.homes(es, Nil{}) == En.Step.homes.if(b, c, l, es, ps, us, os) : List<&2, Nt.Home>}:
  %Equal.sym(Bool, b, True{}, e) : {En.Edits.homes(es, Nil{}) == En.Step.homes.if(_, c, l, es, ps, us, os) : List<&2, Nt.Home>}
  {==}

def whole.is(+s: Lk.Step, +us: Tn.Users(), +os: List<&2, Nt.Home>, e: New(s)) -> {En.Step.whole(s) == Lk.Step.patches(s, En.Step.homes(s, us, os)) : List<&2, Lk.Patch>}:
  match s:
    case Lk.Step{+o, +l, +es, +ps, +cs}:
      %homes.new(Nat.is_eq(Lk.Linked.count(o), 0n), En.Names.same(Lk.Labels.others(Lk.Linked.labels(o)), Lk.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os, e) :
        {En.Step.whole(Lk.Step{o, l, es, ps, cs}) == Lk.Step.patches(Lk.Step{o, l, es, ps, cs}, _) : List<&2, Lk.Patch>}
      {==}

def patches.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {Lk.Step.patches(Tn.Turn.step(t, ts), En.Step.homes(Tn.Turn.step(t, ts), Tn.Turn.users(t), Tn.Turn.odd(t))) == Tn.Turn.patches(t, ts) : List<&2, Lk.Patch>}:
  {==}

# FACT: what an engine sends for a program from nothing is what its turn sends
def whole.first(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == Tn.Turn.patches(First(rt, es), Nil{}) : List<&2, Lk.Patch>}:
  %patches.is(First(rt, es), Nil{}) : {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == _ : List<&2, Lk.Patch>}
  %Equal.sym(Lk.Step, Tn.Turn.step(First(rt, es), Nil{}), Lk.Linked.step(Lk.Linked.empty(), rt, es), first.step(rt, es)) :
    {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == Lk.Step.patches(_, En.Step.homes(_, Tn.Turn.users(First(rt, es)), Tn.Turn.odd(First(rt, es)))) : List<&2, Lk.Patch>}
  whole.is(Lk.Linked.step(Lk.Linked.empty(), rt, es), Tn.Turn.users(First(rt, es)), Tn.Turn.odd(First(rt, es)), new.step(Lk.Linked.empty(), rt, es, empty.count()))
