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
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Wasm/Build/proofs/walk_orig.bend as Wo
import ../../impl.bend as Inc
import ../impl.bend as En
import ../../../Book/Same/impl.bend as Sm
import ../spec.bend as Sp
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
# the proofs of the laws that are used here
import ./one_module.bend as One
import ./turn_plain.bend as Pl
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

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
    case En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def with.with(st: En.Engine, -la: En.Last, -lb: En.Last) -> {En.Engine.with(En.Engine.with(st, la), lb) == En.Engine.with(st, lb) : En.Engine}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def with.runtime(st: En.Engine, -la: En.Last) -> {En.Engine.runtime(En.Engine.with(st, la)) == En.Engine.runtime(st) : Ob.Obj}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

# the program without the optimizer
def Bare(+st: En.Engine) -> Lk.Step:
  Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st)))

# it does not rest on the last program
def bare.with(+st: En.Engine, +la: En.Last) -> {Bare(st) == Bare(En.Engine.with(st, la)) : Lk.Step}:
  %Equal.sym(Ob.Obj, En.Engine.runtime(En.Engine.with(st, la)), En.Engine.runtime(st), with.runtime(st, la)) : {Bare(st) == Bui.Book.step(_, En.Engine.defs(En.Engine.with(st, la)), Bd.Known.plain(En.Engine.known(En.Engine.with(st, la)))) : Lk.Step}
  %Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(En.Engine.with(st, la)), En.Engine.defs(st), {\{En.Engine: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @st2: En.Engine -> {En.Engine.defs(En.Engine.with(st2, la)) == En.Engine.defs(st2) : Nm.Trie<Bk.Def>}}(st)) : {Bare(st) == Bui.Book.step(En.Engine.runtime(st), _, Bd.Known.plain(En.Engine.known(En.Engine.with(st, la)))) : Lk.Step}
  %Equal.sym(Bd.Known, En.Engine.known(En.Engine.with(st, la)), En.Engine.known(st), {\{En.Engine: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @st3: En.Engine -> {En.Engine.known(En.Engine.with(st3, la)) == En.Engine.known(st3) : Bd.Known}}(st)) : {Bare(st) == Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(_)) : Lk.Step}
  {==}

# Modules
# -------

def module.if(+l: Lk.Linked) -> {Lk.Linked.module.if(Lk.Linked.fits(l), l) == Lk.Linked.module(l) : Mod()}:
  {==}

# a program that fits has its bytes as its module
def module.some(+l: Lk.Linked, e: {Lk.Linked.fits(l) == True{} : Bool}) -> {Lk.Linked.module(l) == Some{Lk.Linked.bytes(l)} : Mod()}:
  %module.if(l) : {_ == Some{Lk.Linked.bytes(l)} : Mod()}
  %Equal.sym(Bool, Lk.Linked.fits(l), True{}, e) : {Lk.Linked.module.if(_, l) == Some{Lk.Linked.bytes(l)} : Mod()}
  %{{==} : {Some{Lk.Linked.bytes(l)} == Lk.Linked.module.if(True{}, l) : Mod()}} : {_ == Some{Lk.Linked.bytes(l)} : Mod()}
  {==}

def module.none(+l: Lk.Linked, e: {Lk.Linked.fits(l) == False{} : Bool}) -> {Lk.Linked.module(l) == None{} : Mod()}:
  %module.if(l) : {_ == None{} : Mod()}
  %Equal.sym(Bool, Lk.Linked.fits(l), False{}, e) : {Lk.Linked.module.if(_, l) == None{} : Mod()}
  %{{==} : {None{} == Lk.Linked.module.if(False{}, l) : Mod()}} : {_ == None{} : Mod()}
  {==}

# A program from nothing
# ----------------------

# the first turn
def First(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> Tn.Turn:
  Tn.Turn{rt, es, Nm.Trie.empty{}, Nil{}}

def first.step(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> {Tn.Turn.step(First(rt, es), Nil{}) == Lk.Linked.step(Lk.Linked.empty(), rt, es) : Lk.Step}:
  %Equal.sym(Lk.Linked, Lk.Linked.empty(), Tn.Turns.linked(Nil{}), {==}) : {Tn.Turn.step(First(rt, es), Nil{}) == Lk.Linked.step(_, rt, es) : Lk.Step}
  {==}

def first.linked(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> {Tn.Turns.linked(Con{First(rt, es), Nil{}}) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, es)) : Lk.Linked}:
  %first.step(rt, es) : {Tn.Turns.linked(Con{First(rt, es), Nil{}}) == Lk.Step.linked(_) : Lk.Linked}
  {==}

# the program before a step
def Step.before(s: Lk.Step) -> Lk.Linked:
  match s:
    case Lk.Step{o, _, _, _, _}:
      o

# the step s starts from no function
def New(+s: Lk.Step) -> Data:
  {Nat.is_eq(Lk.Linked.count(Step.before(s)), 0n) == True{} : Bool}

def whole.is(+s: Lk.Step, +us: Tn.Users(), +os: List<&2, Nt.Home>, e: New(s)) -> {En.Step.whole(s) == Lk.Step.patches(s, En.Step.homes(s, us, os)) : List<&2, Lk.Patch>}:
  match s:
    case Lk.Step{+o, +l, +es, +ps, +cs}:
      %{(%Equal.sym(Bool, Nat.is_eq(Lk.Linked.count(o), 0n), True{}, e) : {En.Edits.homes(es, Nil{}) == En.Step.homes.if(_, Sm.Names.same(Lk.Labels.others(Lk.Linked.labels(o)), Lk.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os) : List<&2, Nt.Home>}; {==}) : {En.Edits.homes(es, Nil{}) == En.Step.homes.if(Nat.is_eq(Lk.Linked.count(o), 0n), Sm.Names.same(Lk.Labels.others(Lk.Linked.labels(o)), Lk.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os) : List<&2, Nt.Home>}} :
        {En.Step.whole(s) == Lk.Step.patches(s, _) : List<&2, Lk.Patch>}
      {==}

# FACT: what an engine sends for a program from nothing is what its turn sends
def whole.first(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == Tn.Turn.patches(First(rt, es), Nil{}) : List<&2, Lk.Patch>}:
  %{{==} : {Lk.Step.patches(Tn.Turn.step(First(rt, es), Nil{}), En.Step.homes(Tn.Turn.step(First(rt, es), Nil{}), Tn.Turn.users(First(rt, es)), Tn.Turn.odd(First(rt, es)))) == Tn.Turn.patches(First(rt, es), Nil{}) : List<&2, Lk.Patch>}} : {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == _ : List<&2, Lk.Patch>}
  %Equal.sym(Lk.Step, Tn.Turn.step(First(rt, es), Nil{}), Lk.Linked.step(Lk.Linked.empty(), rt, es), first.step(rt, es)) :
    {En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)) == Lk.Step.patches(_, En.Step.homes(_, Tn.Turn.users(First(rt, es)), Tn.Turn.odd(First(rt, es)))) : List<&2, Lk.Patch>}
  whole.is(Lk.Linked.step(Lk.Linked.empty(), rt, es), Tn.Turn.users(First(rt, es)), Tn.Turn.odd(First(rt, es)), (+d = Lk.Pages.depth(); +s = Mk.Tried(Lk.Linked.empty(), rt, es, d); %Equal.sym(Lk.Step, Lk.Linked.step(Lk.Linked.empty(), rt, es), Lk.Step.again(Lk.Step.keeps(s), s, d), Mk.step.is(Lk.Linked.empty(), rt, es)) : New(_); By.bool(Lk.Step.keeps(s), b2 => New(Lk.Step.again(b2, s, d)), By.bool(Mk.Starts(Lk.Linked.empty(), rt, es), b => New(Lk.Step.if(b, Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, d)), {==}, {==}), {==})))

def walk.linked(w: Bui.Walk<Bd.Book>, +rt: Ob.Obj) -> {Bui.Walk.linked(w, rt) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, La.Walk.edits(Bd.Book, w))) : Lk.Linked}:
  match w:
    case Bui.Walk{+ns, +hs, +k, +ts, +b}:
      %{{==} : {Bui.Edits.new(ts, hs, Nil{}) == La.Walk.edits(Bd.Book, Bui.Walk{ns, hs, k, ts, b}) : List<&2, Lk.Edit>}} : {Bui.Walk.linked(w, rt) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, _)) : Lk.Linked}
      Mk.eq(Bui.Walk.linked(w, rt), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Bui.Edits.new(ts, hs, Nil{}))), ({==}, ({==}, ({==}, ({==}, {==})))))

# the type of a law, written as here
def as.mod(-a: Mod(), -b: Mod(), h: {a == b : Maybe<&2, La.Bytes()>}) -> {a == b : Mod()}:
  h

# FACT: the module of a first turn is that of its homes
def first.module(+rt: Ob.Obj, +es: List<&2, Lk.Edit>, f: E.Fair(es, Nil{})) -> {Lk.Linked.module(Tn.Turns.linked(Con{First(rt, es), Nil{}})) == Lk.Linked.module(Nb.Parts.linked(rt, G.Reg.edits(es, Nil{}))) : Mod()}:
  %{{==} : {Tn.Turns.homes(Con{First(rt, es), Nil{}}) == G.Reg.edits(es, Nil{}) : G.Reg()}} : {Lk.Linked.module(Tn.Turns.linked(Con{First(rt, es), Nil{}})) == Lk.Linked.module(Nb.Parts.linked(rt, _)) : Mod()}
  %{{==} : {Tn.Turn.runtime(First(rt, es)) == rt : Ob.Obj}} : {Lk.Linked.module(Tn.Turns.linked(Con{First(rt, es), Nil{}})) == Lk.Linked.module(Nb.Parts.linked(_, Tn.Turns.homes(Con{First(rt, es), Nil{}}))) : Mod()}
  as.mod(Lk.Linked.module(Tn.Turns.linked(Con{First(rt, es), Nil{}})), Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(First(rt, es)), Tn.Turns.homes(Con{First(rt, es), Nil{}}))), La.one_module(First(rt, es), Nil{}, Unit{}, f))

# l: the program of the book b, whose runtime with its start is rt
def whole.module(+l: Lk.Linked, +rt: Ob.Obj, +b: Bd.Book, e: {l == Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt) : Lk.Linked}, f: E.Fair(La.Book.edits(rt, b), Nil{})) ->
  {Lk.Linked.module(l) == Lk.Linked.module(Nb.Parts.linked(rt, G.Reg.edits(La.Book.edits(rt, b), Nil{}))) : Mod()}:
  %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{First(rt, La.Book.edits(rt, b)), Nil{}}), Equal.trans(Lk.Linked, l, Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt), Tn.Turns.linked(Con{First(rt, La.Book.edits(rt, b)), Nil{}}), e, (%Equal.sym(Lk.Linked, Tn.Turns.linked(Con{First(rt, La.Book.edits(rt, b)), Nil{}}), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, La.Book.edits(rt, b))), first.linked(rt, La.Book.edits(rt, b))) : {Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt) == _ : Lk.Linked}; %{{==} : {La.Walk.edits(Bd.Book, Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b)) == La.Book.edits(rt, b) : List<&2, Lk.Edit>}} : {Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, _)) : Lk.Linked}; walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b), rt)))) :
    {Lk.Linked.module(_) == Lk.Linked.module(Nb.Parts.linked(rt, G.Reg.edits(La.Book.edits(rt, b), Nil{}))) : Mod()}
  first.module(rt, La.Book.edits(rt, b), f)

# FACT: a fresh compile gives the module of its homes; None{} when it is too large
def fresh.module(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)) == Lk.Linked.module(Nb.Parts.linked(La.Start(rt, f, ds), La.Fresh.homes(rt, f, ds))) : Mod()}:
  +t = Bd.Defs.of(ds)
  +kn = Op.Fresh(f, ds)
  +R = Lk.Runtime.with(rt, Bd.Start.funs(kn))
  %{{==} : {G.Reg.edits(La.Book.edits(La.Start(rt, f, ds), Op.Fresh.book(f, ds)), Nil{}) == La.Fresh.homes(rt, f, ds) : G.Reg()}} : {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)) == Lk.Linked.module(Nb.Parts.linked(La.Start(rt, f, ds), _)) : Mod()}
  %{{==} : {Bd.Book{Bd.Defs.of(ds), Op.Fresh(f, ds)} == Op.Fresh.book(f, ds) : Bd.Book}} : {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)) == Lk.Linked.module(Nb.Parts.linked(La.Start(rt, f, ds), G.Reg.edits(La.Book.edits(La.Start(rt, f, ds), _), Nil{}))) : Mod()}
  %{{==} : {Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(f, ds))) == La.Start(rt, f, ds) : Ob.Obj}} : {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)) == Lk.Linked.module(Nb.Parts.linked(_, G.Reg.edits(La.Book.edits(_, Bd.Book{Bd.Defs.of(ds), Op.Fresh(f, ds)}), Nil{}))) : Mod()}
  Equal.trans(Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)), Lk.Linked.module(Bui.Book.linked(rt, Bd.Defs.of(ds), Op.Fresh(f, ds))),
    Lk.Linked.module(Nb.Parts.linked(Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(f, ds))), G.Reg.edits(La.Book.edits(Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(f, ds))), Bd.Book{Bd.Defs.of(ds), Op.Fresh(f, ds)}), Nil{}))),
    {==}, whole.module(Bui.Book.linked(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)), Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(f, ds))), Bd.Book{Bd.Defs.of(ds), Op.Fresh(f, ds)}, {==}, La.a_fresh_program_is_new(rt, f, ds)))

# what Build takes of a module that may be missing, for any other one: Bend would evaluate
# the module that ends at once to compare two of its forms
def first.has(+p: Bytes(), -k: Unit -> Bytes()) -> {p == Bd.Module.first(Some{p}, k) : Bytes()}:
  {==}

def first.lacks(+p: Bytes()) -> {p == Bd.Module.first(None{}, u => p) : Bytes()}:
  {==}

def build.fresh(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, f, ds) : Bytes()}:
  %{{==} : {Bd.Known.plain(Op.Fresh(f, ds)) == Op.Fresh(0n, ds) : Bd.Known}} : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), _), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, f, ds) : Bytes()}
  %{{==} : {Bd.Known.of(f, ds) == Op.Fresh(f, ds) : Bd.Known}} : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), _), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(_)), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, f, ds) : Bytes()}
  %Equal.sym(@rt2: Ob.Obj -> @n: Nat -> @+ds2: List<&2, Bk.Def> -> List<&2, Word(8n)>, Bui.Book.build, (r => m => +es => Bui.Book.build.of(r, Bd.Defs.of(es), Bd.Known.of(m, es))), Wo.build.fun()) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(f, ds)), u2 => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(f, ds))), v2 => Bui.Status.module(rt, Nt.Status.memory()))) == _(rt, f, ds) : Bytes()}
  %Equal.sym(@+rt2: Ob.Obj -> @+t: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> List<&2, Word(8n)>, Bui.Book.build.of, (+r => +t => +k => Bd.Module.first(Bui.Book.module(r, t, k), u2 => Bd.Module.first(Bui.Book.module(r, t, Bd.Known.plain(k)), v2 => Bui.Status.module(r, Nt.Status.memory())))), Wo.build.of()) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(f, ds)), u2 => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(f, ds))), v2 => Bui.Status.module(rt, Nt.Status.memory()))) == _(rt, Bd.Defs.of(ds), Bd.Known.of(f, ds)) : Bytes()}
  {==}

# FACT: what a fresh compile gives when its program fits
def build.some(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, +p: Bytes(), e: {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)) == Some{p} : Mod()}) -> {p == Bui.Book.build(rt, f, ds) : Bytes()}:
  %build.fresh(rt, f, ds) : {p == _ : Bytes()}
  %Equal.sym(Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)), Some{p}, e) : {p == Bd.Module.first(_, u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) : Bytes()}
  first.has(p, u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory())))

# FACT: when it does not, the plain one counts
def build.none(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, e: {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)) == None{} : Mod()}) -> {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory())) == Bui.Book.build(rt, f, ds) : Bytes()}:
  +q = Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))
  %build.fresh(rt, f, ds) : {q == _ : Bytes()}
  %Equal.sym(Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(f, ds)), None{}, e) : {q == Bd.Module.first(_, u => q) : Bytes()}
  first.lacks(q)

def first.some(-rt: Ob.Obj, -m: Mod(), +p: Bytes(), e: {m == Some{p} : Mod()}) -> {p == Bd.Module.first(m, v => Bui.Status.module(rt, Nt.Status.memory())) : Bytes()}:
  %Equal.sym(Mod(), m, Some{p}, e) : {p == Bd.Module.first(_, v => Bui.Status.module(rt, Nt.Status.memory())) : Bytes()}
  first.has(p, v => Bui.Status.module(rt, Nt.Status.memory()))

def first.none(+rt: Ob.Obj, -m: Mod(), e: {m == None{} : Mod()}) -> {Bui.Status.module(rt, Nt.Status.memory()) == Bd.Module.first(m, v => Bui.Status.module(rt, Nt.Status.memory())) : Bytes()}:
  %Equal.sym(Mod(), m, None{}, e) : {Bui.Status.module(rt, Nt.Status.memory()) == Bd.Module.first(_, v => Bui.Status.module(rt, Nt.Status.memory())) : Bytes()}
  first.lacks(Bui.Status.module(rt, Nt.Status.memory()))
