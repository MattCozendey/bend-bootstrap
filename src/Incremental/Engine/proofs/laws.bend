# The engine: the parts of the incremental law
# ============================================
#
# Law 1 (spec.bend) follows from these laws (proof.bend). They do not rest on each other:
#
#   A  one_module                a program has one module, whatever the turns were
#   B  the_host_has_the_module   what a turn does not send is as it was
#   C  a_compile_is_a_turn       a compile links the program of its book
#      a_move_keeps_the_turns    and a load or an edit keeps this so
#      the_plain_program         the same without the optimizer
#      a_fresh_program_is_new    a fresh compile has each home once
#
# A and B are about the linker, C is about the engine. C follows from these:
#
#   D  the tables                the engine has what a fresh compile of its book makes
#   E  one_program               homes that the start reaches, and that miss none, are one set
#      the_fresh_program, the_walked_program, a_tested_program
#                                each compile finds such homes
#      the_search_only_asks      what the search proposes needs no proof: it is tested
#
# and A and B from what a program is after any turns:
#
#   F  the_turns_*               its homes, objects, labels, pages and numbers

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
import ../../../Targets/Wasm/Link/proofs/num_func.bend as F
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../impl.bend as En
import ../core.bend as Co
import ../spec.bend as Sp
import ./sets.bend as St
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt

def Bytes() -> Data:
  List<&2, Word(8n)>

# A. One module for a program
# ---------------------------

# LAW: after any turns the module is that of the homes and the runtime alone. None{} when it
# is too large
law one_module:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for right: Tn.Right(ts)
  for fair: E.Fair(Tn.Turn.edits(t), Tn.Turns.homes(ts))
  {Lk.Linked.module(Tn.Turns.linked(Con{t, ts})) == Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}))) : Maybe<&2, Bytes()>}

# B. The host has it
# ------------------

# LAW: after any turns the pieces of the host are the module, whatever it had before (ps)
law the_host_has_the_module:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for right: Tn.Right(Con{t, ts})
  for +ps: List<&2, Lk.Piece>
  {Sp.Host.join(Tn.Turns.pieces(Con{t, ts}, ps)) == Lk.Linked.bytes(Tn.Turns.linked(Con{t, ts})) : Bytes()}

# C. The engine
# -------------

def Got.obj(-S: Data, g: Wk.Got<S, Ob.Obj>) -> Maybe<&2, Ob.Obj>:
  match g:
    case Wk.Got{Some{Wk.Out{ob, _, _}}, _}:
      Some{ob}
    case Wk.Got{None{}, _}:
      None{}

# the object of the home h in a fresh compile of the book ds, with the fuel f
def Object(+f: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home) -> Maybe<&2, Ob.Obj>:
  Got.obj(Bd.Book, Bui.Book.get(Op.Fresh.book(f, ds), h))

# the runtime with the functions that start the book ds
def Start(rt: Ob.Obj, f: Nat, +ds: List<&2, Bk.Def>) -> Ob.Obj:
  Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(f, ds)))

def Walk.edits(-S: Data, w: Wk.Walk<S, Ob.Obj>) -> List<&2, Be.Edit<Ob.Obj>>:
  match w:
    case Wk.Walk{_, +hs, _, ts, _}:
      Bui.Edits.new(ts, hs, Nil{})

# the edits that make the program of the book b from nothing. rt: the runtime with its start
def Book.edits(rt: Ob.Obj, +b: Bd.Book) -> List<&2, Be.Edit<Ob.Obj>>:
  Walk.edits(Bd.Book, Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b))

# its homes
def Book.homes(rt: Ob.Obj, +b: Bd.Book) -> G.Reg(Ob.Obj):
  G.Reg.edits(Ob.Obj, Book.edits(rt, b), Nil{})

# those of the book ds, with the fuel f
def Fresh.homes(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> G.Reg(Ob.Obj):
  Book.homes(Start(rt, f, ds), Op.Fresh.book(f, ds))

# What an engine keeps of its last program
# ----------------------------------------

def Unless(b: Bool, p: Data) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      p

# the home h, with the object o, is there for the start or for a home before it that names
# it. When its def did not change since then, the engine has the same object, and the homes
# that it names are there or have no def
def Stays(+h: Nt.Home, +o: Ob.Obj, +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine) -> Data:
  K.P2({Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, En.Last.homes(la))) == Some{o} : Maybe<&2, Ob.Obj>}, K.P2({En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, En.Last.homes(la)), h, En.Last.homes(la), En.Last.start(la)) == True{} : Bool},
    Unless(Co.Picked.has(En.Last.changes(la), Be.Home.name(h)), K.P2({En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}, {En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(la), En.Engine.defs(st)) == True{} : Bool}))))

def Stay(g: G.Reg(Ob.Obj), +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{+h, +o}, rest}:
      K.P2(Stays(h, o, la, st), Stay(rest, la, st))

# a home of the side s that is in hs, and has its name in the table t, is in the program g
def Only(t: Nm.Trie<Wk.Seen<Ob.Obj>>, +s: Nt.Side, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +g: G.Reg(Ob.Obj)) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, +k, _, lo, hi}:
      K.P2(Unless(Bool.not(Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, k}, hs)), {Maybe.is_some(&2, Ob.Obj, G.Get(Ob.Obj, g, Nt.Home.def{s, k})) == True{} : Bool}), K.P2(Only(lo, s, hs, g), Only(hi, s, hs, g)))

# the homes of hs are in the program g
def Table(hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +g: G.Reg(Ob.Obj)) -> Data:
  match hs:
    case Hm.Homes{+cs, +vs, +ts}:
      K.P2(Only(cs, Nt.Side.call{}, Hm.Homes{cs, vs, ts}, g), K.P2(Only(vs, Nt.Side.value{}, Hm.Homes{cs, vs, ts}, g), Only(ts, Nt.Side.tree{}, Hm.Homes{cs, vs, ts}, g)))

# the engine st, whose last program is la, had these turns since it made one from nothing
def Kept.in(ts: Tn.Turns(), +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine) -> Data:
  match ts:
    case Nil{}:
      {En.Last.rank(la) == 0n : Nat}
    case Con{+t, +rest}:
      K.P2({En.Last.linked(la) == Tn.Turns.linked(Con{t, rest}) : Lk.Linked}, K.P2(Tn.Right(Con{t, rest}), K.P2(Tn.Odd(Tn.Turns.homes(Con{t, rest}), En.Last.odd(la)),
        K.P2({En.Last.start(la) == Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}) : List<&2, Nt.Home>}, K.P2(St.Good(En.Last.changes(la)), K.P2(Table(En.Last.homes(la), Tn.Turns.homes(Con{t, rest})), Stay(Tn.Turns.homes(Con{t, rest}), la, st)))))))

def Kept(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ts: Tn.Turns()) -> Data:
  Kept.in(ts, En.Engine.last(Op.run(h, n)), Op.run(h, n))

# LAW: a load or an edit keeps the turns
law a_move_keeps_the_turns:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +m: Mv.Move
  for +ts: Tn.Turns()
  for kept: Kept(n, h, ts)
  Kept(n, Con{Op.Op.move{m}, h}, ts)

# the turn t comes after the turns ts, or it starts from nothing
def After(us: Tn.Turns(), +ts: Tn.Turns()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, +rest}:
      {Con{u, rest} == ts : Tn.Turns()}

# the engine st has the objects of the program g
def Had(g: G.Reg(Ob.Obj), +st: En.Engine) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, o}, rest}:
      K.P2({En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}, Had(rest, st))

# the operations g are h and requests for objects, and the engine has the objects of the program
# of the book ds then, also when this program is too large
def Asked(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +g: Op.Ops(Ob.Obj, Lk.Linked)) -> Data:
  K.P2(Sigma<&2, &2, List<&2, Nt.Home>, as => {g == Op.asks(Ob.Obj, Lk.Linked, as, h) : Op.Ops(Ob.Obj, Lk.Linked)}>, Had(Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Op.run(g, n)))

# How a compile goes on
# ---------------------

# a step of the linker to a new program, before the test whether it fits
def Tried() -> Data:
  Co.Compiled<Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch>

def Compiled.engine(c: En.Compiled) -> En.Engine:
  match c:
    case En.Compiled{_, st, _}:
      st

def Compiled.walked(w: Wk.Walk<En.Engine, Ob.Obj>, +l: Lk.Linked, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Tried():
  Co.Compiled.walked(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~En.Link.step, w, l, rt, ss)

def Compiled.fresh(+st: En.Engine, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Tried():
  Co.Compiled.fresh(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, ~En.Link.step, st, rt, ss)

def Compiled.if(fine: Bool, +ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Tried():
  Co.Compiled.if(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, ~En.Link.step, fine, ts, hs, k, st, la, rt, ss)

def Compiled.reach(r: Wk.Walk<En.Engine, Ob.Obj>, +la: Co.Last<Ob.Obj, Lk.Linked>, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Tried():
  Co.Compiled.reach(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~En.Link.none, ~En.Link.step, r, la, rt, ss)

def Compiled.start(k: Nat, +st: En.Engine, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Tried():
  Co.Compiled.start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~En.Link.none, ~En.Link.step, k, st, rt, ss)

# the turn t after the turns us, which gives the patches qs, and the engine with the last
# program la after the operations g
def Turned(+qs: List<&2, Lk.Patch>, +st: En.Engine, +ok: Bool, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn, +us: Tn.Turns()) -> Data:
  K.P2({st == En.Engine.with(Op.run(g, n), la) : En.Engine}, K.P2({Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, K.P2(After(us, ts), K.P2({qs == Tn.Turn.patches(t, us) : List<&2, Lk.Patch>},
    K.P2({ok == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool}, K.P2(E.Fair(Tn.Turn.edits(t), Tn.Turns.homes(us)), K.P2(Tn.Chosen(t, us), K.P2(Tn.Right(us),
      K.P2({Tn.Turn.runtime(t) == Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, K.P2({Tn.Turns.homes(Con{t, us}) == Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)},
        K.P2(Asked(n, h, ds, g), Unless(Bool.not(ok), Kept(n, Con{Op.Op.last{False{}, la}, g}, Con{t, us})))))))))))))

def Ends(c: Tried(), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns()) -> Data:
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      Sigma<&2, &2, Op.Ops(Ob.Obj, Lk.Linked), g => Sigma<&2, &2, Co.Last<Ob.Obj, Lk.Linked>, la => Sigma<&2, &2, Tn.Turn, t => Sigma<&2, &2, Tn.Turns(), us => Turned(qs, st, ok, n, h, ds, ts, g, la, t, us)>>>>

# LAW: a compile is one turn more, or the first one of a program from nothing. The program
# has the homes that a fresh compile of the book has
law a_compile_is_a_turn:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  for +ts: Tn.Turns()
  for kept: Kept(n, h, ts)
  Ends(En.Engine.try(Op.run(h, n)), n, h, ds, ts)

# the program of the engine st without the optimizer is this step from nothing
def Plain(+st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>) -> Data:
  K.P2({Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st))) == Lk.Linked.step(Lk.Linked.empty(), Start(Op.Seed.runtime(Ob.Obj, n), 0n, ds), es) : Lk.Step},
    K.P2(E.Fair(es, Nil{}), {G.Reg.edits(Ob.Obj, es, Nil{}) == Fresh.homes(Op.Seed.runtime(Ob.Obj, n), 0n, ds) : G.Reg(Ob.Obj)}))

# LAW: without the optimizer an engine makes the program of a fresh compile too
law the_plain_program:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  Sigma<&2, &2, List<&2, Be.Edit<Ob.Obj>>, es => Plain(Op.run(h, n), n, ds, es)>

# LAW: a fresh compile has each home once
law a_fresh_program_is_new:
  for +rt: Ob.Obj
  for +f: Nat
  for +ds: List<&2, Bk.Def>
  E.Fair(Book.edits(Start(rt, f, ds), Op.Fresh.book(f, ds)), Nil{})

# D. The tables of the engine
# ---------------------------

# LAW: after any operations the engine has the defs of its book
law the_defs:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  for +k: List<&2, Word(8n)>
  {Nm.Trie.get(Bk.Def, k, En.Engine.defs(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}

# LAW: the runtime with the functions that start the book
law the_start:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  {Lk.Runtime.with(En.Engine.runtime(Op.run(h, n)), Bd.Start.funs(En.Engine.known(Op.run(h, n)))) == Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}

# LAW: the same without the optimizer
law the_plain_start:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  {Lk.Runtime.with(En.Engine.runtime(Op.run(h, n)), Bd.Start.funs(Bd.Known.plain(En.Engine.known(Op.run(h, n))))) == Start(Op.Seed.runtime(Ob.Obj, n), 0n, ds) : Ob.Obj}

# LAW: the object that the engine gives for a home is the one of a fresh compile
law an_object:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  for +i: Nt.Home
  {Got.obj(En.Engine, En.Engine.get(Op.run(h, n), i)) == Object(Op.Seed.fuel(Ob.Obj, n), ds, i) : Maybe<&2, Ob.Obj>}

# what the engine compiles without the optimizer
def Bare(-R: Data, -O: Data, -L: Data, +st: Co.Engine<R, O, L>) -> Bd.Book:
  Bd.Book{Co.Engine.defs(R, O, L, st), Bd.Known.plain(Co.Engine.known(R, O, L, st))}

# LAW: the same without the optimizer
law a_plain_object:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  for +i: Nt.Home
  {Got.obj(Bd.Book, Bui.Book.get(Bare(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n)), i)) == Object(0n, ds, i) : Maybe<&2, Ob.Obj>}

# LAW: a def is among the users of each def that one of its objects names
law the_users:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +i: Nt.Home
  for +o: Ob.Obj
  for has: {En.Engine.object(i, Op.run(h, n)) == Some{o} : Maybe<&2, Ob.Obj>}
  Tn.Uses(Ob.Obj.homes(o, Nil{}), Be.Home.name(i), En.Engine.users(Op.run(h, n)))

# LAW: the engine keeps the object that it was asked for
law an_object_is_kept:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +s: Nt.Side
  for +k: List<&2, Word(8n)>
  {En.Engine.object(Nt.Home.def{s, k}, Op.run(Con{Op.Op.made{s, k}, h}, n)) == Got.obj(En.Engine, En.Engine.get(Op.run(h, n), Nt.Home.def{s, k})) : Maybe<&2, Ob.Obj>}

# LAW: and those that it had
law an_object_stays:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +s: Nt.Side
  for +k: List<&2, Word(8n)>
  for +i: Nt.Home
  for +o: Ob.Obj
  for has: {En.Engine.object(i, Op.run(h, n)) == Some{o} : Maybe<&2, Ob.Obj>}
  {En.Engine.object(i, Op.run(Con{Op.Op.made{s, k}, h}, n)) == Some{o} : Maybe<&2, Ob.Obj>}

# the homes js that have no def in ds have none in es
def Free(js: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Bk.Def>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(Unless(Bool.not(Be.Home.is_free(j, ds)), {Be.Home.is_free(j, es) == True{} : Bool}), Free(rest, ds, es))

# LAW: a load or an edit marks each def whose objects go, and each one that names a home that
# had no def and has one now
law a_quiet_def_stays:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +m: Mv.Move
  for +i: Nt.Home
  for +o: Ob.Obj
  for has: {En.Engine.object(i, Op.run(h, n)) == Some{o} : Maybe<&2, Ob.Obj>}
  for quiet: {Co.Picked.has(En.Last.changes(En.Engine.last(Op.run(Con{Op.Op.move{m}, h}, n))), Be.Home.name(i)) == False{} : Bool}
  K.P2({En.Engine.object(i, Op.run(Con{Op.Op.move{m}, h}, n)) == Some{o} : Maybe<&2, Ob.Obj>}, Free(Ob.Obj.homes(o, Nil{}), En.Engine.defs(Op.run(h, n)), En.Engine.defs(Op.run(Con{Op.Op.move{m}, h}, n))))

# E. Programs
# -----------

# the homes js are in g, or a compile of ds has no object for them
def There(js: List<&2, Nt.Home>, +g: G.Reg(Ob.Obj), +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(Unless(Maybe.is_some(&2, Ob.Obj, G.Get(Ob.Obj, g, j)), {Object(f, ds, j) == None{} : Maybe<&2, Ob.Obj>}), There(rest, g, f, ds))

# each home of gs has the object that a compile of ds gives. In the table t it is there for the
# start ss, or for a home of a smaller rank that names it. And g misses no home that it names
def Reached(gs: G.Reg(Ob.Obj), +g: G.Reg(Ob.Obj), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Pt.Part{+h, +o}, rest}:
      K.P2({Object(f, ds, h) == Some{o} : Maybe<&2, Ob.Obj>}, K.P2({Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t)) == Some{o} : Maybe<&2, Ob.Obj>},
        K.P2({En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t), h, t, ss) == True{} : Bool}, K.P2(There(Ob.Obj.homes(o, Nil{}), g, f, ds), Reached(rest, g, t, ss, f, ds)))))

# g is the program of the book ds with the fuel f that starts with the homes ss
def Program(+g: G.Reg(Ob.Obj), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  K.P2(G.Is(Ob.Obj, g), K.P2(Table(t, g), K.P2(There(ss, g, f, ds), Reached(g, g, t, ss, f, ds))))

# LAW: there is one
law one_program:
  for +f: Nat
  for +ds: List<&2, Bk.Def>
  for +ss: List<&2, Nt.Home>
  for +g: G.Reg(Ob.Obj)
  for +t: Hm.Homes<Wk.Seen<Ob.Obj>>
  for +e: G.Reg(Ob.Obj)
  for +u: Hm.Homes<Wk.Seen<Ob.Obj>>
  for one: Program(g, t, ss, f, ds)
  for two: Program(e, u, ss, f, ds)
  {g == e : G.Reg(Ob.Obj)}

def Walk.table(-O: Data, -S: Data, w: Wk.Walk<S, O>) -> Hm.Homes<Wk.Seen<O>>:
  match w:
    case Wk.Walk{_, hs, _, _, _}:
      hs

def Walk.state(-O: Data, -S: Data, w: Wk.Walk<S, O>) -> S:
  match w:
    case Wk.Walk{_, _, _, _, st}:
      st

# the walk of a fresh compile
def Fresh.walk(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> Wk.Walk<Bd.Book, Ob.Obj>:
  Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), Ob.Obj.homes(Start(rt, f, ds), Nil{}), Op.Fresh.book(f, ds))

# LAW: a fresh compile finds it
law the_fresh_program:
  for +rt: Ob.Obj
  for +f: Nat
  for +ds: List<&2, Bk.Def>
  Program(Fresh.homes(rt, f, ds), Walk.table(Ob.Obj, Bd.Book, Fresh.walk(rt, f, ds)), Ob.Obj.homes(Start(rt, f, ds), Nil{}), f, ds)

# the walk of the engine after the operations h
def Engine.walk(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ss: List<&2, Nt.Home>) -> Wk.Walk<En.Engine, Ob.Obj>:
  Wk.Program.walk(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), En.Engine.defs(Op.run(h, n)), ss, Op.run(h, n))

def Walked(+w: Wk.Walk<En.Engine, Ob.Obj>, +as: List<&2, Nt.Home>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>) -> Data:
  +g = G.Reg.edits(Ob.Obj, Walk.edits(En.Engine, w), Nil{})
  +st = Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n)
  K.P2({Walk.state(Ob.Obj, En.Engine, w) == st : En.Engine}, K.P2(E.Fair(Walk.edits(En.Engine, w), Nil{}), K.P2(Program(g, Walk.table(Ob.Obj, En.Engine, w), ss, Op.Seed.fuel(Ob.Obj, n), ds), Had(g, st))))

# LAW: an engine that starts from nothing finds it too, and only asks for objects
law the_walked_program:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  for +ss: List<&2, Nt.Home>
  Sigma<&2, &2, List<&2, Nt.Home>, as => Walked(Engine.walk(n, h, ss), as, n, h, ds, ss)>

# LAW: the search of the engine only asks for objects
law the_search_only_asks:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ss: List<&2, Nt.Home>
  Sigma<&2, &2, List<&2, Nt.Home>, as => {Walk.state(Ob.Obj, En.Engine, En.Engine.reach(Op.run(h, n), ss)) == Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n) : En.Engine}>

# the homes that the search looked at (js) and those of the defs that changed since la
def Looked(-O: Data, -L: Data, +la: Co.Last<O, L>, +js: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  Hm.Homes.once(Be.Names.homes(Co.Picked.names(Co.Last.changes(O, L, la)), js), Hm.Homes.none(Unit))

# hs is the program of the book ds after la, whose turns were ts. us: the homes that were
# looked at; st: the engine now
def Tested(+us: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, +ts: Tn.Turns(), +f: Nat, +ds: List<&2, Bk.Def>, +l: Lk.Linked, +k: Nat, +os: List<&2, Nt.Home>) -> Data:
  +es = En.Edits.of(us, En.Last.homes(la), hs, En.Last.changes(la), Nil{})
  +g = G.Reg.edits(Ob.Obj, es, Tn.Turns.homes(ts))
  K.P2(E.Fair(es, Tn.Turns.homes(ts)), K.P2(Program(g, hs, ss, f, ds), K.P2(Tn.Odd(g, En.Edits.odd(es, En.Last.odd(la))), Stay(g, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, st))))

# LAW: whatever the search proposes (js, ps), it is the program when it passes the test
law a_tested_program:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for kept: Kept(n, h, Con{t, ts})
  for +as: List<&2, Nt.Home>
  for +js: List<&2, Nt.Home>
  for +ps: Hm.Homes<Wk.Seen<Ob.Obj>>
  for +ss: List<&2, Nt.Home>
  for fine: {En.Homes.are_program(Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), En.Homes.renew(Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), ps, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), En.Last.homes(En.Engine.last(Op.run(h, n)))),
    En.Last.homes(En.Engine.last(Op.run(h, n))), En.Last.start(En.Engine.last(Op.run(h, n))), ss, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n)) == True{} : Bool}
  for +l: Lk.Linked
  for +k: Nat
  for +os: List<&2, Nt.Home>
  Tested(Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), En.Homes.renew(Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), ps, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), En.Last.homes(En.Engine.last(Op.run(h, n)))), ss,
    En.Engine.last(Op.run(h, n)), Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), Con{t, ts}, Op.Seed.fuel(Ob.Obj, n), ds, l, k, os)

# F. After any turns
# ------------------
#
# The turn t comes after turns ts that are right. Its own program can be too large

def Comes(+t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  K.P2(Tn.Right(ts), E.Fair(Tn.Turn.edits(t), Tn.Turns.homes(ts)))

# the program l has fewer than 2^27 functions
def Few(+l: Lk.Linked) -> Data:
  {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}

# the program of these homes from nothing
def Alone(+t: Tn.Turn, +ts: Tn.Turns()) -> Lk.Linked:
  Nb.Parts.linked(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}))

# LAW: the homes are in their order
law the_turns_order:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  G.Is(Ob.Obj, Tn.Turns.homes(Con{t, ts}))

# LAW: each of them is there once, and none is the runtime
law the_turns_new:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  {Nb.Parts.are_new(Tn.Turns.homes(Con{t, ts}), [Pt.Part{Nt.Home.rt{}, Tn.Turn.runtime(t)}]) == True{} : Bool}

# LAW: from nothing they make the same homes
law the_turns_homes:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  {Sa.Homes.of(Tn.Turns.homes(Con{t, ts})) == Tn.Turns.homes(Con{t, ts}) : G.Reg(Ob.Obj)}

# LAW: the program has the runtime of the last turn
law the_turns_runtime:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  {Lk.Linked.runtime(Tn.Turns.linked(Con{t, ts})) == Tn.Turn.runtime(t) : Ob.Obj}

# LAW: it has the object of each home
law the_turns_objects:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  for +h: Nt.Home
  for side: {E.Def.is(h) == True{} : Bool}
  {Me.Its(Lk.Linked.members(Tn.Turns.linked(Con{t, ts})), h) == G.Get(Ob.Obj, Tn.Turns.homes(Con{t, ts}), h) : Maybe<&2, Ob.Obj>}

# LAW: it has as many functions as they have
law the_turns_count:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Sa.Count(Tn.Turns.homes(Con{t, ts})) : Nat}

# LAW: the labels with the bits c are those of the homes and the runtime
law the_turns_labels:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  for +c: U32
  {Lb.Labels.at(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts})), c) == Lb.Labels.at(Lk.Linked.labels(Alone(t, ts)), c) : List<&2, Lb.Use>}

# LAW: and so are those that are not the first with their bits
law the_turns_others:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  {Lb.Labels.others(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts}))) == Lb.Labels.others(Lk.Linked.labels(Alone(t, ts))) : List<&2, List<&2, Word(8n)>>}

# LAW: the pages are those of the homes
law the_turns_pages:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  for few: Few(Tn.Turns.linked(Con{t, ts}))
  Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(Con{t, ts}), Tn.Turns.linked(Con{t, ts}))

# LAW: each function has the number of its slot; 0 when the program does not have it
law the_turns_numbers:
  for +t: Tn.Turn
  for +ts: Tn.Turns()
  for comes: Comes(t, ts)
  for few: Few(Tn.Turns.linked(Con{t, ts}))
  for +h: Nt.Home
  for side: {E.Def.is(h) == True{} : Bool}
  for +u: Nat
  for low: {N.fits(32n, u) == True{} : Bool}
  for +b: Ob.Body
  {Nb.Num.fn(Tn.Turns.linked(Con{t, ts}), h, u) == Sa.Where(Tn.Turns.linked(Con{t, ts}), F.Fn(h, u, b)) : U32}
