# The engine: law 1 from its parts
# ================================
#
# A session is right when its engine is the one of some operations, whose book is that of
# the session, and its host has the pieces of the turns that the engine had. One compile
# keeps this, and then the host has the module of a fresh compile (compile.good).

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Targets/Wasm/Build/proofs/walk_orig.bend as Wo
import ../impl.bend as En
import ../core.bend as Co
import ../../../Book/Same/impl.bend as Sm
import ../spec.bend as Sp
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_laws.bend as Li
# the proofs of the laws that are used here
import ./one_module.bend as One
import ./turn_plain.bend as Pl
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./prog_names.bend as Pn
import ./walk_get.bend as Wg

def Bytes() -> Data:
  List<&2, Word(8n)>

def Mod() -> Data:
  Maybe<&2, Bytes()>

def Pieces() -> Data:
  List<&2, Lk.Piece>

# Engines
# -------

def with.last(st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>, -pl: Bool) -> {En.Engine.last(En.Engine.linked(En.Engine.with(st, la), pl)) == la : Co.Last<Ob.Obj, Lk.Linked>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def with.with(-TR: Data, -O: Data, -L: Data, st: Co.Engine<TR, O, L>, -la: Co.Last<O, L>, -lb: Co.Last<O, L>) -> {Co.Engine.with(TR, O, L, Co.Engine.with(TR, O, L, st, la), lb) == Co.Engine.with(TR, O, L, st, lb) : Co.Engine<TR, O, L>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def with.runtime(st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>) -> {En.Engine.runtime(En.Engine.with(st, la)) == En.Engine.runtime(st) : Ob.Obj}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def with.defs(st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>) -> {En.Engine.defs(En.Engine.with(st, la)) == En.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def with.known(st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>) -> {En.Engine.known(En.Engine.with(st, la)) == En.Engine.known(st) : Bd.Known}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

# the program without the optimizer
def Bare(+st: En.Engine) -> Lk.Step:
  Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st)))

# it does not rest on the last program
# the program with no optimizer, s; or, when it is too large, the one that says so
def Plain(b: Bool, +s: Lk.Step, +st: En.Engine) -> En.Compiled:
  En.Compiled{En.Plain.if(b, s, En.Engine.runtime(st)), En.Engine.linked(En.Engine.with(st, En.Last.none()), True{}), True{}}

def bare.with(+st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>) -> {Bare(st) == Bare(En.Engine.with(st, la)) : Lk.Step}:
  %Equal.sym(Ob.Obj, En.Engine.runtime(En.Engine.with(st, la)), En.Engine.runtime(st), with.runtime(st, la)) : {Bare(st) == Bui.Book.step(_, En.Engine.defs(En.Engine.with(st, la)), Bd.Known.plain(En.Engine.known(En.Engine.with(st, la)))) : Lk.Step}
  %Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(En.Engine.with(st, la)), En.Engine.defs(st), with.defs(st, la)) : {Bare(st) == Bui.Book.step(En.Engine.runtime(st), _, Bd.Known.plain(En.Engine.known(En.Engine.with(st, la)))) : Lk.Step}
  %Equal.sym(Bd.Known, En.Engine.known(En.Engine.with(st, la)), En.Engine.known(st), with.known(st, la)) : {Bare(st) == Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(_)) : Lk.Step}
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
def First(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> Tn.Turn(Ob.Obj, Ob.Obj):
  Tu.Turn{rt, es, Nm.Trie.empty{}, Nil{}}

def none.linked() -> {Lk.Linked.empty() == Tn.Turns.linked(Nil{}) : Lk.Linked}:
  {==}

# for any ts: so Bend stops at them
def step.first(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {Tn.Turn.step(First(rt, es), ts) == Lk.Linked.step(Tn.Turns.linked(ts), rt, es) : Lk.Step}:
  {==}

def first.step(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {Tn.Turn.step(First(rt, es), Nil{}) == Lk.Linked.step(Lk.Linked.empty(), rt, es) : Lk.Step}:
  %Equal.sym(Lk.Linked, Lk.Linked.empty(), Tn.Turns.linked(Nil{}), none.linked()) : {Tn.Turn.step(First(rt, es), Nil{}) == Lk.Linked.step(_, rt, es) : Lk.Step}
  step.first(rt, es, Nil{})

def turns.linked(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {Tn.Turns.linked(Con{t, ts}) == Lk.Step.linked(Tn.Turn.step(t, ts)) : Lk.Linked}:
  {==}

def first.linked(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {Tn.Turns.linked(Con{First(rt, es), Nil{}}) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, es)) : Lk.Linked}:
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

def new.if(b: Bool, +l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, e: {Nat.is_eq(Lk.Linked.count(l), 0n) == True{} : Bool}) -> New(Lk.Step.if(b, l, m, es, deep)):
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

def new.step(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, e: {Nat.is_eq(Lk.Linked.count(l), 0n) == True{} : Bool}) -> New(Lk.Linked.step(l, rt, es)):
  +d = Lk.Pages.depth()
  +s = Mk.Tried(l, rt, es, d)
  %Equal.sym(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(s), s, d), Mk.step.is(l, rt, es)) : New(_)
  new.again(Lk.Step.keeps(s), s, d, new.if(Mk.Starts(l, rt, es), l, Lk.Linked.edited(l, rt, es), es, d, e))

def empty.count() -> {Nat.is_eq(Lk.Linked.count(Lk.Linked.empty()), 0n) == True{} : Bool}:
  {==}

# all of a program from nothing goes out
def homes.new(b: Bool, -c: Bool, -l: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, -ps: List<&2, Lk.Put>, -us: Tn.Users(), -os: List<&2, Nt.Home>, e: {b == True{} : Bool}) -> {En.Edits.homes(es, Nil{}) == En.Step.homes.if(b, c, l, es, ps, us, os) : List<&2, Nt.Home>}:
  %Equal.sym(Bool, b, True{}, e) : {En.Edits.homes(es, Nil{}) == En.Step.homes.if(_, c, l, es, ps, us, os) : List<&2, Nt.Home>}
  {==}

def whole.is(+s: Lk.Step, +us: Tn.Users(), +os: List<&2, Nt.Home>, e: New(s)) -> {En.Step.whole(s) == Lk.Step.patches(s, En.Step.homes(s, us, os)) : List<&2, Lk.Patch>}:
  match s:
    case Lk.Step{+o, +l, +es, +ps, +cs}:
      %homes.new(Nat.is_eq(Lk.Linked.count(o), 0n), Sm.Names.same(Lb.Labels.others(Lk.Linked.labels(o)), Lb.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os, e) :
        {En.Step.whole(Lk.Step{o, l, es, ps, cs}) == Lk.Step.patches(Lk.Step{o, l, es, ps, cs}, _) : List<&2, Lk.Patch>}
      {==}

def patches.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {Lk.Step.patches(Tn.Turn.step(t, ts), En.Step.homes(Tn.Turn.step(t, ts), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t))) == Tn.Turn.patches(t, ts) : List<&2, Lk.Patch>}:
  {==}

# FACT: what an engine sends for a program from nothing is what its turn sends
def whole.first(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == Tn.Turn.patches(First(rt, es), Nil{}) : List<&2, Lk.Patch>}:
  %patches.is(First(rt, es), Nil{}) : {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == _ : List<&2, Lk.Patch>}
  %Equal.sym(Lk.Step, Tn.Turn.step(First(rt, es), Nil{}), Lk.Linked.step(Lk.Linked.empty(), rt, es), first.step(rt, es)) :
    {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == Lk.Step.patches(_, En.Step.homes(_, Tn.Turn.users(Ob.Obj, Ob.Obj, First(rt, es)), Tn.Turn.odd(First(rt, es)))) : List<&2, Lk.Patch>}
  whole.is(Lk.Linked.step(Lk.Linked.empty(), rt, es), Tn.Turn.users(Ob.Obj, Ob.Obj, First(rt, es)), Tn.Turn.odd(First(rt, es)), new.step(Lk.Linked.empty(), rt, es, empty.count()))

# Fresh compiles
# --------------

# the walk of a fresh compile, as an edit of no program
def walk.new(-ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -k: Nat, +ts: List<&2, Nt.Home>, -b: Bd.Book) -> {Bui.Edits.new(ts, hs, Nil{}) == La.Walk.edits(Ob.Obj, Bd.Book, Wk.Walk{ns, hs, k, ts, b}) : List<&2, Be.Edit<Ob.Obj>>}:
  {==}

def walk.linked(w: Wk.Walk<Bd.Book, Ob.Obj>, +rt: Ob.Obj) -> {Bui.Walk.linked(w, rt) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, La.Walk.edits(Ob.Obj, Bd.Book, w))) : Lk.Linked}:
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +b}:
      %walk.new(ns, hs, k, ts, b) : {Bui.Walk.linked(Wk.Walk{ns, hs, k, ts, b}, rt) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, _)) : Lk.Linked}
      Mk.eq(Bui.Walk.linked(Wk.Walk{ns, hs, k, ts, b}, rt), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Bui.Edits.new(ts, hs, Nil{}))), ({==}, ({==}, ({==}, ({==}, {==})))))

def book.linked(+rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) ->
  {Bui.Book.linked(rt, t, kn) == Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(Bd.Book{t, kn}), Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{t, kn}), Lk.Runtime.with(rt, Bd.Start.funs(kn))) : Lk.Linked}:
  {==}

def book.module(+rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> {Bui.Book.module(rt, t, kn) == Lk.Linked.module(Bui.Book.linked(rt, t, kn)) : Mod()}:
  {==}

def edits.is(+rt: Ob.Obj, +b: Bd.Book) -> {La.Walk.edits(Ob.Obj, Bd.Book, Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b)) == La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b) : List<&2, Be.Edit<Ob.Obj>>}:
  Equal.cong(Wk.Walk<Bd.Book, Ob.Obj>, List<&2, Be.Edit<Ob.Obj>>, w => La.Walk.edits(Ob.Obj, Bd.Book, w), Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), Wg.walk.same(Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b))

# the program of the book b is a first turn. rt: the runtime with its start
def fresh.linked(+rt: Ob.Obj, +b: Bd.Book) -> {Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt) == Tn.Turns.linked(Con{First(rt, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b)), Nil{}}) : Lk.Linked}:
  %Equal.sym(Lk.Linked, Tn.Turns.linked(Con{First(rt, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b)), Nil{}}), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b))), first.linked(rt, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b))) : {Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt) == _ : Lk.Linked}
  %edits.is(rt, b) : {Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, _)) : Lk.Linked}
  walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt)

def first.runtime(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {Tn.Turn.runtime(Ob.Obj, Ob.Obj, First(rt, es)) == rt : Ob.Obj}:
  {==}

def first.homes(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{First(rt, es), Nil{}}) == G.Reg.edits(Ob.Obj, es, Nil{}) : G.Reg(Ob.Obj)}:
  {==}

# the type of a law, written as here
def as.mod(-a: Mod(), -b: Mod(), h: {a == b : Maybe<&2, La.Bytes()>}) -> {a == b : Mod()}:
  h

# FACT: the module of a first turn is that of its homes
def first.module(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, f: Tu.Fair(Ob.Obj, es, Nil{})) -> {Lk.Linked.module(Tn.Turns.linked(Con{First(rt, es), Nil{}})) == Lk.Linked.module(Nb.Parts.linked(rt, G.Reg.edits(Ob.Obj, es, Nil{}))) : Mod()}:
  %first.homes(rt, es) : {Lk.Linked.module(Tn.Turns.linked(Con{First(rt, es), Nil{}})) == Lk.Linked.module(Nb.Parts.linked(rt, _)) : Mod()}
  %first.runtime(rt, es) : {Lk.Linked.module(Tn.Turns.linked(Con{First(rt, es), Nil{}})) == Lk.Linked.module(Nb.Parts.linked(_, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{First(rt, es), Nil{}}))) : Mod()}
  as.mod(Lk.Linked.module(Tn.Turns.linked(Con{First(rt, es), Nil{}})), Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, First(rt, es)), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{First(rt, es), Nil{}}))), Li.one_module(First(rt, es), Nil{}, Unit{}, f))

def fresh.known(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.of(~Tune.limits(), f, ds) == Op.Fresh(~Tune.limits(), f, ds) : Bd.Known}:
  {==}

def fresh.start(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> {Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(~Tune.limits(), f, ds))) == La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds) : Ob.Obj}:
  {==}

def fresh.homes(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> {G.Reg.edits(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), Op.Fresh.book(~Tune.limits(), f, ds)), Nil{}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds) : G.Reg(Ob.Obj)}:
  {==}

def fresh.book(+f: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Book{Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)} == Op.Fresh.book(~Tune.limits(), f, ds) : Bd.Book}:
  {==}

# l: the program of the book b, whose runtime with its start is rt
def whole.module(+l: Lk.Linked, +rt: Ob.Obj, +b: Bd.Book, e: {l == Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt) : Lk.Linked}, f: Tu.Fair(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b), Nil{})) ->
  {Lk.Linked.module(l) == Lk.Linked.module(Nb.Parts.linked(rt, G.Reg.edits(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b), Nil{}))) : Mod()}:
  %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{First(rt, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b)), Nil{}}), Equal.trans(Lk.Linked, l, Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt), Tn.Turns.linked(Con{First(rt, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b)), Nil{}}), e, fresh.linked(rt, b))) :
    {Lk.Linked.module(_) == Lk.Linked.module(Nb.Parts.linked(rt, G.Reg.edits(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b), Nil{}))) : Mod()}
  first.module(rt, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, rt, b), f)

def linked.module(+rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, f: Tu.Fair(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, Lk.Runtime.with(rt, Bd.Start.funs(kn)), Bd.Book{t, kn}), Nil{})) ->
  {Lk.Linked.module(Bui.Book.linked(rt, t, kn)) == Lk.Linked.module(Nb.Parts.linked(Lk.Runtime.with(rt, Bd.Start.funs(kn)), G.Reg.edits(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, Lk.Runtime.with(rt, Bd.Start.funs(kn)), Bd.Book{t, kn}), Nil{}))) : Mod()}:
  whole.module(Bui.Book.linked(rt, t, kn), Lk.Runtime.with(rt, Bd.Start.funs(kn)), Bd.Book{t, kn}, book.linked(rt, t, kn), f)

# its edits are edits of no program
def new.edits(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> Tu.Fair(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(~Tune.limits(), f, ds))), Bd.Book{Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)}), Nil{}):
  La.a_fresh_program_is_new(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~Pn.names.found, rt, f, ds)

# FACT: a fresh compile gives the module of its homes; None{} when it is too large
def fresh.module(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == Lk.Linked.module(Nb.Parts.linked(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds))) : Mod()}:
  +t = Bd.Defs.of(ds)
  +kn = Op.Fresh(~Tune.limits(), f, ds)
  +R = Lk.Runtime.with(rt, Bd.Start.funs(kn))
  %fresh.homes(rt, f, ds) : {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == Lk.Linked.module(Nb.Parts.linked(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), _)) : Mod()}
  %fresh.book(f, ds) : {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == Lk.Linked.module(Nb.Parts.linked(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), G.Reg.edits(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), _), Nil{}))) : Mod()}
  %fresh.start(rt, f, ds) : {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == Lk.Linked.module(Nb.Parts.linked(_, G.Reg.edits(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, _, Bd.Book{Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)}), Nil{}))) : Mod()}
  Equal.trans(Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), Lk.Linked.module(Bui.Book.linked(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds))),
    Lk.Linked.module(Nb.Parts.linked(Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(~Tune.limits(), f, ds))), G.Reg.edits(Ob.Obj, La.Book.edits(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(~Tune.limits(), f, ds))), Bd.Book{Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)}), Nil{}))),
    book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), linked.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds), new.edits(rt, f, ds)))

# what Build takes of a module that may be missing, for any other one: Bend would evaluate
# the module that ends at once to compare two of its forms
def first.has(+p: Bytes(), -k: Unit -> Bytes()) -> {p == Bd.Module.first(Some{p}, k) : Bytes()}:
  {==}

def first.lacks(+p: Bytes()) -> {p == Bd.Module.first(None{}, u => p) : Bytes()}:
  {==}

def plain.is(+f: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.plain(Op.Fresh(~Tune.limits(), f, ds)) == Op.Fresh(~Tune.limits(), 0n, ds) : Bd.Known}:
  {==}

# the module of the first program that fits
def build.is(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), f, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), f, ds))), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, f, ds) : Bytes()}:
  %Equal.sym(@rt: Ob.Obj -> @n: Nat -> @+ds: List<&2, Bk.Def> -> List<&2, Word(8n)>, Bui.Book.build, (r => m => +es => Bui.Book.build.of(r, Bd.Defs.of(es), Bd.Known.of(~Tune.limits(), m, es))), Wo.build.fun()) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), f, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), f, ds))), v => Bui.Status.module(rt, Nt.Status.memory()))) == _(rt, f, ds) : Bytes()}
  %Equal.sym(@+rt: Ob.Obj -> @+t: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> List<&2, Word(8n)>, Bui.Book.build.of, (+r => +t => +k => Bd.Module.first(Bui.Book.module(r, t, k), u => Bd.Module.first(Bui.Book.module(r, t, Bd.Known.plain(k)), v => Bui.Status.module(r, Nt.Status.memory())))), Wo.build.of()) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), f, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), f, ds))), v => Bui.Status.module(rt, Nt.Status.memory()))) == _(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), f, ds)) : Bytes()}
  {==}

def build.fresh(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, f, ds) : Bytes()}:
  %plain.is(f, ds) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), _), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, f, ds) : Bytes()}
  %fresh.known(rt, f, ds) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), _), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(_)), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, f, ds) : Bytes()}
  build.is(rt, f, ds)

# FACT: what a fresh compile gives when its program fits
def build.some(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, +p: Bytes(), e: {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == Some{p} : Mod()}) -> {p == Bui.Book.build(rt, f, ds) : Bytes()}:
  %build.fresh(rt, f, ds) : {p == _ : Bytes()}
  %Equal.sym(Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), Some{p}, e) : {p == Bd.Module.first(_, u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) : Bytes()}
  first.has(p, u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory())))

# FACT: when it does not, the plain one counts
def build.none(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, e: {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == None{} : Mod()}) -> {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory())) == Bui.Book.build(rt, f, ds) : Bytes()}:
  +q = Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))
  %build.fresh(rt, f, ds) : {q == _ : Bytes()}
  %Equal.sym(Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), None{}, e) : {q == Bd.Module.first(_, u => q) : Bytes()}
  first.lacks(q)

def first.some(-rt: Ob.Obj, -m: Mod(), +p: Bytes(), e: {m == Some{p} : Mod()}) -> {p == Bd.Module.first(m, v => Bui.Status.module(rt, Nt.Status.memory())) : Bytes()}:
  %Equal.sym(Mod(), m, Some{p}, e) : {p == Bd.Module.first(_, v => Bui.Status.module(rt, Nt.Status.memory())) : Bytes()}
  first.has(p, v => Bui.Status.module(rt, Nt.Status.memory()))

def first.none(+rt: Ob.Obj, -m: Mod(), e: {m == None{} : Mod()}) -> {Bui.Status.module(rt, Nt.Status.memory()) == Bd.Module.first(m, v => Bui.Status.module(rt, Nt.Status.memory())) : Bytes()}:
  %Equal.sym(Mod(), m, None{}, e) : {Bui.Status.module(rt, Nt.Status.memory()) == Bd.Module.first(_, v => Bui.Status.module(rt, Nt.Status.memory())) : Bytes()}
  first.lacks(Bui.Status.module(rt, Nt.Status.memory()))
