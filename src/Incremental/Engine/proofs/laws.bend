# The engine: the parts of the incremental law
# ============================================
#
# Law 1 (spec.bend) follows from these laws and from those of the linker (link_laws.bend).
# They do not rest on each other:
#
#   C  a_compile_is_a_turn       a compile links the program of its book
#      a_move_keeps_the_turns    and a load or an edit keeps this so
#      a_fresh_program_is_new    a fresh compile has each home once
#
# These speak of the engine alone. They follow from these:
#
#   D  the tables                the engine has what a fresh compile of its book makes
#   E  one_program               homes that the start reaches, and that miss none, are one set
#      the_fresh_program, the_walked_program, a_tested_program
#                                each compile finds such homes
#      the_search_only_asks      what the search proposes needs no proof: it is tested

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Co
import ./sets.bend as St
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./told.bend as Tt
import ../../../Compiler/shared.bend as Cfg
import ./owed.bend as Ow

def Bytes() -> Data:
  List<&2, Word(8n)>

# C. The engine
# -------------

def Got.obj(-TO: Data, -S: Data, g: Wk.Got<S, TO>) -> Maybe<&2, TO>:
  match g:
    case Wk.Got{Some{Wk.Out{ob, _, _}}, _}:
      Some{ob}
    case Wk.Got{None{}, _}:
      None{}

# the object of the home h in a fresh compile of the book ds, with the fuel f
def Object(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, +f: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home) -> Maybe<&2, TO>:
  Got.obj(TO, Bd.Book, Wk.Book.get(~lim, ~TO, ~mk, Op.Fresh.book(~lim, f, ds), h))

# the runtime with the functions that start the book ds
def Start(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~str: TR -> List<&2, Nt.Fun> -> TR, rt: TR, f: Nat, +ds: List<&2, Bk.Def>) -> TR:
  str(rt, Bd.Start.funs(Op.Fresh(~lim, f, ds)))

def Walk.edits(-TO: Data, -S: Data, w: Wk.Walk<S, TO>) -> List<&2, Be.Edit<TO>>:
  match w:
    case Wk.Walk{_, +hs, _, ts, _}:
      Be.Edits.new(TO, ts, hs, Nil{})

# the edits that make the program of the book b from nothing. rt: the runtime with its start
def Book.edits(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~sth: TR -> List<&2, Nt.Home>, rt: TR, +b: Bd.Book) -> List<&2, Be.Edit<TO>>:
  Walk.edits(TO, Bd.Book, Wk.Program.walk(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), Bd.Book.defs(b), sth(rt), b))

# its homes
def Book.homes(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~sth: TR -> List<&2, Nt.Home>, rt: TR, +b: Bd.Book) -> G.Reg(TO):
  G.Reg.edits(TO, Book.edits(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, rt, b), Nil{})

# those of the book ds, with the fuel f
def Fresh.homes(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, +rt: TR, +f: Nat, +ds: List<&2, Bk.Def>) -> G.Reg(TO):
  Book.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, Start(~lim, ~TR, ~TO, ~str, rt, f, ds), Op.Fresh.book(~lim, f, ds))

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
def Stays(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +h: Nt.Home, +o: TO, +la: Co.Last<TO, TL>, +st: Co.Engine<TR, TO, TL>) -> Data:
  K.P2({Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, Co.Last.homes(TO, TL, la))) == Some{o} : Maybe<&2, TO>}, K.P2({Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, h, Co.Last.homes(TO, TL, la)), h, Co.Last.homes(TO, TL, la), Co.Last.start(TO, TL, la)) == True{} : Bool}, Unless(Co.Picked.has(Co.Last.changes(TO, TL, la), Be.Home.name(h)), K.P2({Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>}, {Co.Homes.are_there(TO, hom(o), Co.Last.homes(TO, TL, la), Co.Engine.defs(TR, TO, TL, st)) == True{} : Bool}))))

def Stay(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, g: G.Reg(TO), +la: Co.Last<TO, TL>, +st: Co.Engine<TR, TO, TL>) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{+h, +o}, rest}:
      K.P2(Stays(~TR, ~TO, ~TL, ~hom, ~nam, h, o, la, st), Stay(~TR, ~TO, ~TL, ~hom, ~nam, rest, la, st))

# a home of the side s that is in hs, and has its name in the table t, is in the program g
def Only(-TO: Data, t: Nm.Trie<Wk.Seen<TO>>, +s: Nt.Side, +hs: Hm.Homes<Wk.Seen<TO>>, +g: G.Reg(TO)) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, +k, _, lo, hi}:
      K.P2(Unless(Bool.not(Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, k}, hs)), {Maybe.is_some(&2, TO, G.Get(TO, g, Nt.Home.def{s, k})) == True{} : Bool}), K.P2(Only(TO, lo, s, hs, g), Only(TO, hi, s, hs, g)))

# the homes of hs are in the program g
def Table(-TO: Data, hs: Hm.Homes<Wk.Seen<TO>>, +g: G.Reg(TO)) -> Data:
  match hs:
    case Hm.Homes{+cs, +vs, +ts}:
      K.P2(Only(TO, cs, Nt.Side.call{}, Hm.Homes{cs, vs, ts}, g), K.P2(Only(TO, vs, Nt.Side.value{}, Hm.Homes{cs, vs, ts}, g), Only(TO, ts, Nt.Side.tree{}, Hm.Homes{cs, vs, ts}, g)))

# the engine st, whose last program is la, had these turns since it made one from nothing. rt:
# the runtime that it was opened with
def Kept.in(~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ts: Tn.Turns(TR, TO), +la: Co.Last<TO, TL>, +st: Co.Engine<TR, TO, TL>, +rt: TR) -> Data:
  match ts:
    case Nil{}:
      {Co.Last.rank(TO, TL, la) == 0n : Nat}
    case Con{+t, +rest}:
      K.P2({Co.Last.linked(TO, TL, la) == Tt.Linked(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, Con{t, rest}, rt) : TL}, K.P2(Tt.Right(~TR, ~TO, ~TL, ~P, ~mk, ~str, ~emp, ~lnk, Con{t, rest}, rt), K.P2(Tt.Told(~TR, ~TO, ~TL, ~P, ~hom, ~emp, ~lnk, Con{t, rest}, rt), K.P2({Co.Last.odd(TO, TL, la) == Tt.Odd(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, Con{t, rest}, rt) : List<&2, Nt.Home>}, K.P2({Co.Last.start(TO, TL, la) == sth(Tn.Turn.runtime(TR, TO, t)) : List<&2, Nt.Home>}, K.P2(St.Good(Co.Last.changes(TO, TL, la)), K.P2(Table(TO, Co.Last.homes(TO, TL, la), Tn.Turns.homes(TR, TO, Con{t, rest})), Stay(~TR, ~TO, ~TL, ~hom, ~nam, Tn.Turns.homes(TR, TO, Con{t, rest}), la, st))))))))

def Kept(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ts: Tn.Turns(TR, TO)) -> Data:
  Kept.in(~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ts, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), Op.Seed.runtime(TR, n))

# LAW: a load or an edit keeps the turns
law a_move_keeps_the_turns:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~P: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~nam: TO -> Nt.Home -> Bool
  for ~sth: TR -> List<&2, Nt.Home>
  for ~str: TR -> List<&2, Nt.Fun> -> TR
  for ~emp: TR -> TL
  for ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +m: Mv.Move
  for +ts: Tn.Turns(TR, TO)
  for kept: Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, ts)
  Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, Con{Op.Op.move{m}, h}, ts)

# the turn t comes after the turns ts, or it starts from nothing
def After(-TR: Data, -TO: Data, us: Tn.Turns(TR, TO), +ts: Tn.Turns(TR, TO)) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, +rest}:
      {Con{u, rest} == ts : Tn.Turns(TR, TO)}

# the engine st has the objects of the program g
def Had(-TR: Data, -TO: Data, -TL: Data, g: G.Reg(TO), +st: Co.Engine<TR, TO, TL>) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, o}, rest}:
      K.P2({Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>}, Had(TR, TO, TL, rest, st))

# the operations g are h and requests for objects, and the engine has the objects of the program
# of the book ds then, also when this program is too large
def Asked(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +g: Op.Ops(TO, TL)) -> Data:
  K.P2(Sigma<&2, &2, List<&2, Nt.Home>, as => {g == Op.asks(TO, TL, as, h) : Op.Ops(TO, TL)}>, Had(TR, TO, TL, Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n)))

# How a compile goes on
# ---------------------

# a step of the linker to a new program, before the test whether it fits
def Tried(-TR: Data, -TO: Data, -TL: Data, -P: Data) -> Data:
  Co.Compiled<TR, TO, TL, P>

def Compiled.walked(~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, +l: TL, +rt: TR, +ss: List<&2, Nt.Home>) -> Tried(TR, TO, TL, P):
  Co.Compiled.walked(~TR, ~TO, ~TL, ~P, ~lnk, w, l, rt, ss)

def Compiled.fresh(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, +st: Co.Engine<TR, TO, TL>, +rt: TR, +ss: List<&2, Nt.Home>) -> Tried(TR, TO, TL, P):
  Co.Compiled.fresh(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~emp, ~lnk, st, rt, ss)

def Compiled.if(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, fine: Bool, +ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +st: Co.Engine<TR, TO, TL>, +la: Co.Last<TO, TL>, +rt: TR, +ss: List<&2, Nt.Home>) -> Tried(TR, TO, TL, P):
  Co.Compiled.if(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~emp, ~lnk, fine, ts, hs, k, st, la, rt, ss)

def Compiled.reach(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, r: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, +la: Co.Last<TO, TL>, +rt: TR, +ss: List<&2, Nt.Home>) -> Tried(TR, TO, TL, P):
  Co.Compiled.reach(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~emp, ~lnk, r, la, rt, ss)

def Compiled.start(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, k: Nat, +st: Co.Engine<TR, TO, TL>, +rt: TR, +ss: List<&2, Nt.Home>) -> Tried(TR, TO, TL, P):
  Co.Compiled.start(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~emp, ~lnk, k, st, rt, ss)

# the turn t after the turns us, which gives the patches qs, and the engine with the last
# program la after the operations g
def Turned(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, +qs: List<&2, P>, +st: Co.Engine<TR, TO, TL>, +ok: Bool, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(TR, TO), +g: Op.Ops(TO, TL), +la: Co.Last<TO, TL>, +t: Tn.Turn(TR, TO), +us: Tn.Turns(TR, TO)) -> Data:
  +rt = Op.Seed.runtime(TR, n)
  K.P2({st == Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la) : Co.Engine<TR, TO, TL>}, K.P2({Op.book(TO, TL, g) == Op.book(TO, TL, h) : List<&2, Bk.Def>}, K.P2(After(TR, TO, us, ts), K.P2({qs == Tu.Out.patches(TL, P, Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, rt)) : List<&2, P>}, K.P2({ok == Tu.Out.fits(TL, P, Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, rt)) : Bool}, K.P2(Tt.Asked(~TR, ~TO, ~mk, ~str, t, us, rt), K.P2(Tt.Right(~TR, ~TO, ~TL, ~P, ~mk, ~str, ~emp, ~lnk, us, rt), K.P2(Tt.Told(~TR, ~TO, ~TL, ~P, ~hom, ~emp, ~lnk, Con{t, us}, rt), K.P2({Tn.Turn.runtime(TR, TO, t) == Start(~lim, ~TR, ~TO, ~str, rt, Op.Seed.fuel(TR, n), ds) : TR}, K.P2({Tn.Turns.homes(TR, TO, Con{t, us}) == Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, rt, Op.Seed.fuel(TR, n), ds) : G.Reg(TO)}, K.P2(Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~sth, ~str, ~emp, n, h, ds, g), Unless(Bool.not(ok), Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, Con{Op.Op.last{False{}, la}, g}, Con{t, us})))))))))))))

def Ends(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, c: Tried(TR, TO, TL, P), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(TR, TO)) -> Data:
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      Sigma<&2, &2, Op.Ops(TO, TL), g => Sigma<&2, &2, Co.Last<TO, TL>, la => Sigma<&2, &2, Tn.Turn(TR, TO), t => Sigma<&2, &2, Tn.Turns(TR, TO), us => Turned(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, qs, st, ok, n, h, ds, ts, g, la, t, us)>>>>

# LAW: a compile is one turn more, or the first one of a program from nothing. The program
# has the homes that a fresh compile of the book has
law a_compile_is_a_turn:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~P: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~nam: TO -> Nt.Home -> Bool
  for ~sth: TR -> List<&2, Nt.Home>
  for ~str: TR -> List<&2, Nt.Fun> -> TR
  for ~emp: TR -> TL
  for ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>
  for ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}
  for ~hdefs: @o: TO -> Ow.All.defs(hom(o))
  for ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}
  for ~none: @r: TR -> @-fs: List<&2, Nt.Fun> -> {emp(str(r, fs)) == emp(r) : TL}
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(TO, TL, ds, h)
  for +ts: Tn.Turns(TR, TO)
  for kept: Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, ts)
  Ends(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Co.Engine.try(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~str, ~sth, ~emp, ~lnk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), n, h, ds, ts)

# LAW: a fresh compile has each home once
law a_fresh_program_is_new:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~nam: TO -> Nt.Home -> Bool
  for ~sth: TR -> List<&2, Nt.Home>
  for ~str: TR -> List<&2, Nt.Fun> -> TR
  for ~emp: TR -> TL
  for ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}
  for +rt: TR
  for +f: Nat
  for +ds: List<&2, Bk.Def>
  Tu.Fair(TO, Book.edits(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, Start(~lim, ~TR, ~TO, ~str, rt, f, ds), Op.Fresh.book(~lim, f, ds)), Nil{})

# D. The tables of the engine
# ---------------------------

# LAW: after any operations the engine has the defs of its book
law the_defs:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(TO, TL, ds, h)
  for +k: List<&2, Word(8n)>
  {Nm.Trie.get(Bk.Def, k, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}

# LAW: the runtime with the functions that start the book
law the_start:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~str: TR -> List<&2, Nt.Fun> -> TR
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(TO, TL, ds, h)
  {str(Co.Engine.runtime(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Start.funs(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) == Start(~lim, ~TR, ~TO, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds) : TR}

# LAW: the same without the optimizer
law the_plain_start:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~str: TR -> List<&2, Nt.Fun> -> TR
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(TO, TL, ds, h)
  {str(Co.Engine.runtime(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Start.funs(Bd.Known.plain(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))))) == Start(~lim, ~TR, ~TO, ~str, Op.Seed.runtime(TR, n), 0n, ds) : TR}

# LAW: the object that the engine gives for a home is the one of a fresh compile
law an_object:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(TO, TL, ds, h)
  for +i: Nt.Home
  {Got.obj(TO, Co.Engine<TR, TO, TL>, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), i)) == Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, i) : Maybe<&2, TO>}

# what the engine compiles without the optimizer
def Bare(-R: Data, -O: Data, -L: Data, +st: Co.Engine<R, O, L>) -> Bd.Book:
  Bd.Book{Co.Engine.defs(R, O, L, st), Bd.Known.plain(Co.Engine.known(R, O, L, st))}

# LAW: the same without the optimizer
law a_plain_object:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(TO, TL, ds, h)
  for +i: Nt.Home
  {Got.obj(TO, Bd.Book, Wk.Book.get(~lim, ~TO, ~mk, Bare(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), i)) == Object(~lim, ~TO, ~mk, 0n, ds, i) : Maybe<&2, TO>}

# LAW: a def is among the users of each def that one of its objects names
law the_users:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~emp: TR -> TL
  for ~hdefs: @o: TO -> Ow.All.defs(hom(o))
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +i: Nt.Home
  for +o: TO
  for has: {Co.Engine.object(TR, TO, TL, i, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == Some{o} : Maybe<&2, TO>}
  Tt.Uses(hom(o), Be.Home.name(i), Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))

# LAW: the engine keeps the object that it was asked for
law an_object_is_kept:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +s: Nt.Side
  for +k: List<&2, Word(8n)>
  {Co.Engine.object(TR, TO, TL, Nt.Home.def{s, k}, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.made{s, k}, h}, n)) == Got.obj(TO, Co.Engine<TR, TO, TL>, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), Nt.Home.def{s, k})) : Maybe<&2, TO>}

# LAW: and those that it had
law an_object_stays:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +s: Nt.Side
  for +k: List<&2, Word(8n)>
  for +i: Nt.Home
  for +o: TO
  for has: {Co.Engine.object(TR, TO, TL, i, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == Some{o} : Maybe<&2, TO>}
  {Co.Engine.object(TR, TO, TL, i, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.made{s, k}, h}, n)) == Some{o} : Maybe<&2, TO>}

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
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +m: Mv.Move
  for +i: Nt.Home
  for +o: TO
  for has: {Co.Engine.object(TR, TO, TL, i, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == Some{o} : Maybe<&2, TO>}
  for quiet: {Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.move{m}, h}, n))), Be.Home.name(i)) == False{} : Bool}
  K.P2({Co.Engine.object(TR, TO, TL, i, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.move{m}, h}, n)) == Some{o} : Maybe<&2, TO>}, Free(hom(o), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.move{m}, h}, n))))

# E. Programs
# -----------

# the homes js are in g, or a compile of ds has no object for them
def There(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, js: List<&2, Nt.Home>, +g: G.Reg(TO), +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(Unless(Maybe.is_some(&2, TO, G.Get(TO, g, j)), {Object(~lim, ~TO, ~mk, f, ds, j) == None{} : Maybe<&2, TO>}), There(~lim, ~TO, ~mk, rest, g, f, ds))

# each home of gs has the object that a compile of ds gives. In the table t it is there for the
# start ss, or for a home of a smaller rank that names it. And g misses no home that it names
def Reached(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, gs: G.Reg(TO), +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Pt.Part{+h, +o}, rest}:
      K.P2({Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}, K.P2({Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, t)) == Some{o} : Maybe<&2, TO>}, K.P2({Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, h, t), h, t, ss) == True{} : Bool}, K.P2(There(~lim, ~TO, ~mk, hom(o), g, f, ds), Reached(~lim, ~TO, ~mk, ~hom, ~nam, rest, g, t, ss, f, ds)))))

# g is the program of the book ds with the fuel f that starts with the homes ss
def Program(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  K.P2(G.Is(TO, g), K.P2(Table(TO, t, g), K.P2(There(~lim, ~TO, ~mk, ss, g, f, ds), Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, t, ss, f, ds))))

# LAW: there is one
law one_program:
  for ~lim: Cfg.Limits
  for ~TO: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~nam: TO -> Nt.Home -> Bool
  for ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}
  for +f: Nat
  for +ds: List<&2, Bk.Def>
  for +ss: List<&2, Nt.Home>
  for +g: G.Reg(TO)
  for +t: Hm.Homes<Wk.Seen<TO>>
  for +e: G.Reg(TO)
  for +u: Hm.Homes<Wk.Seen<TO>>
  for one: Program(~lim, ~TO, ~mk, ~hom, ~nam, g, t, ss, f, ds)
  for two: Program(~lim, ~TO, ~mk, ~hom, ~nam, e, u, ss, f, ds)
  {g == e : G.Reg(TO)}

def Walk.table(-O: Data, -S: Data, w: Wk.Walk<S, O>) -> Hm.Homes<Wk.Seen<O>>:
  match w:
    case Wk.Walk{_, hs, _, _, _}:
      hs

def Walk.state(-O: Data, -S: Data, w: Wk.Walk<S, O>) -> S:
  match w:
    case Wk.Walk{_, _, _, _, st}:
      st

# the walk of a fresh compile
def Fresh.walk(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, +rt: TR, +f: Nat, +ds: List<&2, Bk.Def>) -> Wk.Walk<Bd.Book, TO>:
  Wk.Program.walk(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), Bd.Defs.of(ds), sth(Start(~lim, ~TR, ~TO, ~str, rt, f, ds)), Op.Fresh.book(~lim, f, ds))

# LAW: a fresh compile finds it
law the_fresh_program:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~nam: TO -> Nt.Home -> Bool
  for ~sth: TR -> List<&2, Nt.Home>
  for ~str: TR -> List<&2, Nt.Fun> -> TR
  for ~emp: TR -> TL
  for ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}
  for +rt: TR
  for +f: Nat
  for +ds: List<&2, Bk.Def>
  Program(~lim, ~TO, ~mk, ~hom, ~nam, Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, rt, f, ds), Walk.table(TO, Bd.Book, Fresh.walk(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, rt, f, ds)), sth(Start(~lim, ~TR, ~TO, ~str, rt, f, ds)), f, ds)

# the walk of the engine after the operations h
def Engine.walk(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ss: List<&2, Nt.Home>) -> Wk.Walk<Co.Engine<TR, TO, TL>, TO>:
  Wk.Program.walk(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ss, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))

def Walked(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, +w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, +as: List<&2, Nt.Home>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>) -> Data:
  +g = G.Reg.edits(TO, Walk.edits(TO, Co.Engine<TR, TO, TL>, w), Nil{})
  +st = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n)
  K.P2({Walk.state(TO, Co.Engine<TR, TO, TL>, w) == st : Co.Engine<TR, TO, TL>}, K.P2(Tu.Fair(TO, Walk.edits(TO, Co.Engine<TR, TO, TL>, w), Nil{}), K.P2(Program(~lim, ~TO, ~mk, ~hom, ~nam, g, Walk.table(TO, Co.Engine<TR, TO, TL>, w), ss, Op.Seed.fuel(TR, n), ds), Had(TR, TO, TL, g, st))))

# LAW: an engine that starts from nothing finds it too, and only asks for objects
law the_walked_program:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~nam: TO -> Nt.Home -> Bool
  for ~emp: TR -> TL
  for ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(TO, TL, ds, h)
  for +ss: List<&2, Nt.Home>
  Sigma<&2, &2, List<&2, Nt.Home>, as => Walked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, Engine.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, ss), as, n, h, ds, ss)>

# LAW: the search of the engine only asks for objects
law the_search_only_asks:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~nam: TO -> Nt.Home -> Bool
  for ~emp: TR -> TL
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ss: List<&2, Nt.Home>
  Sigma<&2, &2, List<&2, Nt.Home>, as => {Walk.state(TO, Co.Engine<TR, TO, TL>, Co.Engine.reach(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), ss)) == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n) : Co.Engine<TR, TO, TL>}>

# the homes that the search looked at (js) and those of the defs that changed since la
def Looked(-O: Data, -L: Data, +la: Co.Last<O, L>, +js: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  Hm.Homes.once(Be.Names.homes(Co.Picked.names(Co.Last.changes(O, L, la)), js), Hm.Homes.none(Unit))

# hs is the program of the book ds after la, whose turns were ts. us: the homes that were
# looked at; st: the engine now
def Tested(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +us: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +la: Co.Last<TO, TL>, +st: Co.Engine<TR, TO, TL>, +ts: Tn.Turns(TR, TO), +f: Nat, +ds: List<&2, Bk.Def>, +l: TL, +k: Nat, +os: List<&2, Nt.Home>) -> Data:
  +es = Be.Edits.of(~TO, ~Co.Picked, ~Co.Picked.has, us, Co.Last.homes(TO, TL, la), hs, Co.Last.changes(TO, TL, la), Nil{})
  +g = G.Reg.edits(TO, es, Tn.Turns.homes(TR, TO, ts))
  K.P2(Tu.Fair(TO, es, Tn.Turns.homes(TR, TO, ts)), K.P2(Program(~lim, ~TO, ~mk, ~hom, ~nam, g, hs, ss, f, ds), Stay(~TR, ~TO, ~TL, ~hom, ~nam, g, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, st)))

# LAW: whatever the search proposes (js, ps), it is the program when it passes the test
law a_tested_program:
  for ~lim: Cfg.Limits
  for ~TR: Data
  for ~TO: Data
  for ~TL: Data
  for ~P: Data
  for ~mk: List<&2, Nt.Fun> -> TO
  for ~hom: TO -> List<&2, Nt.Home>
  for ~nam: TO -> Nt.Home -> Bool
  for ~sth: TR -> List<&2, Nt.Home>
  for ~str: TR -> List<&2, Nt.Fun> -> TR
  for ~emp: TR -> TL
  for ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>
  for ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}
  for ~hdefs: @o: TO -> Ow.All.defs(hom(o))
  for ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}
  for +n: Op.Seed<TR>
  for +h: Op.Ops(TO, TL)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(TO, TL, ds, h)
  for +t: Tn.Turn(TR, TO)
  for +ts: Tn.Turns(TR, TO)
  for kept: Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, Con{t, ts})
  for +as: List<&2, Nt.Home>
  for +js: List<&2, Nt.Home>
  for +ps: Hm.Homes<Wk.Seen<TO>>
  for +ss: List<&2, Nt.Home>
  for fine: {Co.Homes.are_program(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Looked(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), js), Co.Homes.renew(~Co.Engine<TR, TO, TL>, ~TO, ~(h => s => Co.Engine.object(TR, TO, TL, h, s)), Looked(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), js), ps, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), Co.Last.homes(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Co.Last.homes(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Last.start(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), ss, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n)), Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n))) == True{} : Bool}
  for +l: TL
  for +k: Nat
  for +os: List<&2, Nt.Home>
  Tested(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, Looked(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), js), Co.Homes.renew(~Co.Engine<TR, TO, TL>, ~TO, ~(h => s => Co.Engine.object(TR, TO, TL, h, s)), Looked(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), js), ps, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), Co.Last.homes(TO, TL, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), ss, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), Con{t, ts}, Op.Seed.fuel(TR, n), ds, l, k, os)

