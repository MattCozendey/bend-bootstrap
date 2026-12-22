# build: the laws of the log and of the origins
# =============================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Wasm/shared/decode.bend as Dc
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Naive/impl.bend as Nv
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ../Face/impl.bend as Fc
import ../Drive/impl.bend as Dr
import ../Select/impl.bend as Sl
import ../Object/impl.bend as Ob
import ../Link/impl.bend as Lk
import ./impl.bend as Bd

# Logs
# ----

def Opt.blocks(o: Dr.Opt) -> List<&2, Fl.Block>:
  match o:
    case Dr.Opt{bs, _}:
      bs

# the blocks of the side s of the def with the code d, when the optimizer takes all
# its decisions from the log lg: Some{} when these are the ones that it asks for, no
# more and no less. A log None{} says that the def has its plain code
def Side.replay(s: Nt.Side, lg: Maybe<&2, List<&2, Dr.Choice>>, ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Maybe<&2, List<&2, Fl.Block>>:
  match s lg:
    case Nt.Side.call{} Some{cs}:
      Dr.Blocks.replayed(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{cs}, Dr.Acts.of(Fc.Def.size(d))))
    case Nt.Side.value{} Some{cs}:
      Dr.Blocks.replayed(Dr.Def.values(d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{cs}, Dr.Acts.of(Fc.Def.size(d))))
    case s0 _:
      Some{Opt.blocks(Bd.Side.opt(s0, 0n, ns, i, d))}

# the object of the side s of the def d that the log lg gives
def Known.replay(+kn: Bd.Known, s: Nt.Side, lg: Maybe<&2, List<&2, Dr.Choice>>, +d: Bk.Def) -> Maybe<&2, Ob.Obj>:
  Maybe.map(&2, List<&2, Fl.Block>, Ob.Obj, bs => Ob.Obj.of(Sl.Blocks.funs(bs)),
    Side.replay(s, lg, Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), Bd.Known.ifaces(kn))),
      Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), Bd.Known.ifaces(kn))), Nv.Def.code(Bd.Known.sigs(kn), d)))

# LAW, the log is the truth: whoever replays the log of the compile of a def, on
# the source of this def, gets exactly the object that the compile made of it. The
# replay has no fuel (it knows what a compile with the fuel 0 knows), and it wants
# a log with the choices that it asks for and no others: so a choice that the log
# does not show, shows wrong, or shows without need breaks the law
law the_log_is_the_truth:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +s: Nt.Side
  for +d: Bk.Def
  {Known.replay(Bd.Known.of(0n, ds), s, Bd.Out.log(Bd.Known.out(Bd.Known.of(n, ds), s, d)), d) == Some{Bd.Out.obj(Bd.Known.out(Bd.Known.of(n, ds), s, d))} : Maybe<&2, Ob.Obj>}

# Names of functions
# ------------------

def Name.home.at(call: Bool, value: Bool, tree: Bool, digit: Bool, rest: List<&2, Word(8n)>, more: Unit -> Nt.Home) -> Nt.Home:
  match call value tree digit:
    case True{} _ _ _:
      Nt.Home.def{Nt.Side.call{}, List.reverse(&2, Word(8n), rest)}
    case False{} True{} _ _:
      Nt.Home.def{Nt.Side.value{}, List.reverse(&2, Word(8n), rest)}
    case False{} False{} True{} _:
      Nt.Home.def{Nt.Side.tree{}, List.reverse(&2, Word(8n), rest)}
    case False{} False{} False{} True{}:
      more(Unit{})
    case False{} False{} False{} False{}:
      Nt.Home.rt{}

# bs: a name from its last byte on
def Name.home.back(bs: List<&2, Word(8n)>) -> Nt.Home:
  match bs:
    case Nil{}:
      Nt.Home.rt{}
    case Con{b, +rest}:
      +x = Sd.Byte.to_u32(b)
      Name.home.at(U32.is_eq(x, 58), U32.is_eq(x, 61), U32.is_eq(x, 126), U32.is_ge(x, 48) && U32.is_le(x, 57), rest, u => Name.home.back(rest))

# where the function with the name bs comes from. The name of a def k, one of the
# bytes : = ~ and digits say that it is of the calls, the value or the plain code of
# k; any other name says that it is the compiler's own
def Name.home(bs: List<&2, Word(8n)>) -> Nt.Home:
  Name.home.back(List.reverse(&2, Word(8n), bs))

# Functions of a module
# ---------------------

# a function: where its name says that it comes from, and its code
type Function is Data:
  Function{h: Nt.Home, code: List<&2, Word(8n)>}

type Named is Data:
  Named{i: U32, name: List<&2, Word(8n)>}

# an entry of a name map (WASM spec, appendix 7.4.1): a function, and its name
def Named.read(bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<Named>>:
  Dc.Wasm.decode.bind(U32, Named, Dc.Wasm.decode.u32(bs), i => r =>
    Dc.Wasm.decode.map(List<&2, Word(8n)>, Named, k => Named{i, k}, Dc.Wasm.decode.bytes(r)))

def Bytes.sections(+bs: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Dc.Wasm.Section>>:
  Dc.Wasm.decode.sections(List.length(&2, Word(8n), bs), bs)

# the content of the section id among the bytes bs of some sections
def Bytes.section(bs: List<&2, Word(8n)>, +id: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  Maybe.bind(&2, List<&2, Dc.Wasm.Section>, List<&2, Word(8n)>, Bytes.sections(bs), ss => Dc.Wasm.sections.find(ss, id))

def Names.section.if(ok: Bool, rest: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Named>>:
  match ok:
    case True{}:
      Maybe.bind(&2, List<&2, Word(8n)>, List<&2, Named>, Bytes.section(rest, 1n), c =>
        Dc.Wasm.decode.done(List<&2, Named>, Dc.Wasm.decode.list(~Named, ~(f => b => Named.read(b)), 0n, c)))
    case False{}:
      None{}

def Names.section.of(r: Dc.Wasm.Decoded<List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Named>>:
  match r:
    case Dc.Wasm.Decoded{k, rest}:
      Names.section.if(Sd.Name.is_eq(k, [Sd.Byte.from_u32(110), Sd.Byte.from_u32(97), Sd.Byte.from_u32(109), Sd.Byte.from_u32(101)]), rest)

# the names of functions in the content c of the custom section "name"
def Names.section(c: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Named>>:
  Maybe.bind(&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>, List<&2, Named>, Dc.Wasm.decode.bytes(c), r => Names.section.of(r))

# the codes of the functions, from the content c of the code section
def Codes.section(c: List<&2, Word(8n)>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  Dc.Wasm.decode.done(List<&2, List<&2, Word(8n)>>, Dc.Wasm.decode.list(~List<&2, Word(8n)>, ~(f => b => Dc.Wasm.decode.bytes(b)), 0n, c))

def Functions.con(h: Maybe<&2, Nt.Home>, c: List<&2, Word(8n)>, r: Maybe<&2, List<&2, Function>>) -> Maybe<&2, List<&2, Function>>:
  match h r:
    case Some{h0} Some{fs}:
      Some{Con{Function{h0, c}, fs}}
    case _ _:
      None{}

def Names.next(is_it: Bool, n: Named, ns: List<&2, Named>) -> List<&2, Named>:
  match is_it:
    case True{}:
      ns
    case False{}:
      Con{n, ns}

def Home.next(is_it: Bool, k: List<&2, Word(8n)>, h: Maybe<&2, Nt.Home>) -> Maybe<&2, Nt.Home>:
  match is_it:
    case True{}:
      Some{Name.home(k)}
    case False{}:
      h

# the functions with the codes cs, from the number i on. A function without a name
# comes from where the one before it does (h). None{}: the first function has no
# name, or there is a name without a function
def Functions.zip(cs: List<&2, List<&2, Word(8n)>>, ns: List<&2, Named>, +i: U32, +h: Maybe<&2, Nt.Home>) -> Maybe<&2, List<&2, Function>>:
  match cs ns:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{c, cs2} Con{Named{+j, +k}, ns2}:
      +is_it = U32.is_eq(j, i)
      +h2 = Home.next(is_it, k, h)
      Functions.con(h2, c, Functions.zip(cs2, Names.next(is_it, Named{j, k}, ns2), U32.inc(i), h2))
    case Con{c, cs2} Nil{}:
      Functions.con(h, c, Functions.zip(cs2, Nil{}, U32.inc(i), h))
    case Nil{} Con{_, _}:
      None{}

def Module.functions.of(+p: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Function>>:
  Maybe.bind(&2, List<&2, Named>, List<&2, Function>, Maybe.bind(&2, List<&2, Word(8n)>, List<&2, Named>, Bytes.section(p, 0n), c => Names.section(c)), ns =>
    Maybe.bind(&2, List<&2, List<&2, Word(8n)>>, List<&2, Function>, Maybe.bind(&2, List<&2, Word(8n)>, List<&2, List<&2, Word(8n)>>, Bytes.section(p, 10n), c => Codes.section(c)), cs =>
      Functions.zip(cs, ns, 0, None{})))

# the functions of the module with the bytes p, in the order of their numbers
def Module.functions(p: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Function>>:
  Module.functions.of(List.drop(&2, Word(8n), p, 8n))

# Functions of a book
# -------------------

# the numbers of a program: of the first function of each side of a def, and of the
# labels
type Numbering is Data:
  Numbering{fs: Lk.Firsts, ls: Nm.Trie<Nat>}

# the functions of h with the codes cs
def Functions.of(cs: List<&2, List<&2, Word(8n)>>, +h: Nt.Home) -> List<&2, Function>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{Function{h, c}, Functions.of(rest, h)}

# the codes of the functions bs, the last one first, then r. t: the numbers of the
# names in the tables of their object
def Bodies.codes(bs: List<&2, Ob.Body>, +t: Lk.Rows, r: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match bs:
    case Nil{}:
      r
    case Con{Ob.Body{_, _, ps}, rest}:
      Bodies.codes(rest, t, Con{Lk.Parts.link(ps, t, Nil{}), r})

# the codes of the functions of o in a program with the numbers t
def Obj.codes(o: Ob.Obj, t: Numbering) -> List<&2, List<&2, Word(8n)>>:
  match o t:
    case Ob.Obj{_, _, bs, tb} Numbering{fs, ls}:
      Bodies.codes(bs, Lk.Tables.rows(tb, fs, ls), Nil{})

def Objs.first(os: List<&2, Lk.Placed>) -> Maybe<&2, Ob.Obj>:
  match os:
    case Nil{}:
      None{}
    case Con{Lk.Placed{_, _, o}, _}:
      Some{o}

def Linker.first(l: Lk.Linker) -> Maybe<&2, Ob.Obj>:
  match l:
    case Lk.Linker{os, _, _, _, _}:
      Objs.first(os)

def Got.obj(g: Bd.Got<Bd.Book>) -> Maybe<&2, Ob.Obj>:
  match g:
    case Bd.Got{o, _}:
      Maybe.map(&2, Bd.Out, Ob.Obj, x => Bd.Out.obj(x), o)

# the object of h for the book b. The compiler's own one has the runtime, the
# functions that start the program of b, and the exports: a linker starts with it
def Home.obj(h: Nt.Home, +b: Bd.Book) -> Maybe<&2, Ob.Obj>:
  match h b:
    case Nt.Home.rt{} Bd.Book{_, kn}:
      Linker.first(Lk.Linker.start(Bd.Runtime.obj(), Bd.Start.funs(kn)))
    case Nt.Home.def{s, k} Bd.Book{ds, kn}:
      Got.obj(Bd.Book.get(Bd.Book{ds, kn}, Nt.Home.def{s, k}))

def Home.functions(o: Maybe<&2, Ob.Obj>, h: Nt.Home, t: Numbering) -> List<&2, Function>:
  match o:
    case Some{o0}:
      Functions.of(Obj.codes(o0, t), h)
    case None{}:
      Nil{}

# what the compiler makes for each of hs, from the book b
def Homes.functions(hs: List<&2, Nt.Home>, +b: Bd.Book, +t: Numbering) -> List<&2, Function>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{+h, rest}:
      List.append(&2, Function, Home.functions(Home.obj(h, b), h, t), Homes.functions(rest, b, t))

# LAW, every function has the right origin: the functions of a program, read back
# from its bytes with their names, are those of the compiler's own object, which are
# marked as such, and then, for each of some hs, those that the compiler makes of
# the def that their names say. m: the fuel: n, or 0 when the program is too large
# for a module and is linked from plain code
law every_function_has_the_right_origin:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for has: {Bd.Book.build(Bd.Runtime.obj(), n, ds) != Nil{} : List<&2, Word(8n)>}
  exs m: Nat
  exs hs: List<&2, Nt.Home>
  exs t: Numbering
  {Module.functions(Bd.Book.build(Bd.Runtime.obj(), n, ds)) == Some{Homes.functions(Con{Nt.Home.rt{}, hs}, Bd.Book{Bd.Defs.of(ds), Bd.Known.of(m, ds)}, t)} : Maybe<&2, List<&2, Function>>}
