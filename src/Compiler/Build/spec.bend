# build: the laws of the log and of the origins
# =============================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Wasm/shared/decode.bend as Dc
import ../Names/impl.bend as Nm
import ../Emit/impl.bend as Em
import ../Link/impl.bend as Lk
import ../Drive/impl.bend as Dr
import ./impl.bend as Bd

# Logs
# ----

def Opt.log(o: Dr.Opt) -> Maybe<&2, List<&2, Dr.Choice>>:
  match o:
    case Dr.Opt{_, lg}:
      lg

# what the compile of the book ds with the fuel n knows of its defs
def Book.known(n: Nat, ds: List<&2, Bk.Def>) -> Bd.Known:
  Bd.Known.of(n, Bd.Defs.of(ds))

# LAW, the log is the truth: whoever replays the log of the compile of a def, on
# the source of this def, gets exactly the optimized def; and the replay makes the
# choices of the log, all of them and no others. The replay gets no fuel (it is a
# compile with the fuel 0), so a choice that the log does not show, or shows
# wrong, breaks the law
law the_log_is_the_truth:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +d: Bk.Def
  {Bd.Known.replay(Opt.log(Bd.Known.opt(Book.known(n, ds), d)), Book.known(0n, ds), d) == Bd.Known.opt(Book.known(n, ds), d) : Dr.Opt}

# Origins
# -------

# where a function of a module comes from
type Origin is Data:
  Origin.def{k: List<&2, Word(8n)>}
  # the compiler itself
  Origin.own{}

def Name.origin.at(colon: Bool, digit: Bool, rest: List<&2, Word(8n)>, more: Unit -> Origin) -> Origin:
  match colon digit:
    case True{} _:
      Origin.def{List.reverse(&2, Word(8n), rest)}
    case False{} True{}:
      more(Unit{})
    case False{} False{}:
      Origin.own{}

def Name.origin.back(bs: List<&2, Word(8n)>) -> Origin:
  match bs:
    case Nil{}:
      Origin.own{}
    case Con{b, +rest}:
      +x = Sd.Byte.to_u32(b)
      Name.origin.at(U32.is_eq(x, 58), U32.is_ge(x, 48) && U32.is_le(x, 57), rest, u => Name.origin.back(rest))

# what the name bs of a function says: the def k for k, a colon and digits; for
# any other name, the compiler
def Name.origin(bs: List<&2, Word(8n)>) -> Origin:
  Name.origin.back(List.reverse(&2, Word(8n), bs))

type Function is Data:
  Function{o: Origin, code: List<&2, Word(8n)>}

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

def Name.section.if(ok: Bool, rest: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Named>>:
  match ok:
    case True{}:
      Maybe.bind(&2, List<&2, Word(8n)>, List<&2, Named>, Bytes.section(rest, 1n), c =>
        Dc.Wasm.decode.done(List<&2, Named>, Dc.Wasm.decode.list(~Named, ~(f => b => Named.read(b)), 0n, c)))
    case False{}:
      None{}

def Name.section.of(r: Dc.Wasm.Decoded<List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Named>>:
  match r:
    case Dc.Wasm.Decoded{k, rest}:
      Name.section.if(Sd.Name.is_eq(k, [Sd.Byte.from_u32(110), Sd.Byte.from_u32(97), Sd.Byte.from_u32(109), Sd.Byte.from_u32(101)]), rest)

# the function names in the content c of the custom section "name"
def Name.section(c: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Named>>:
  Maybe.bind(&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>, List<&2, Named>, Dc.Wasm.decode.bytes(c), r => Name.section.of(r))

# the codes of the functions, from the content c of the code section
def Code.section(c: List<&2, Word(8n)>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  Dc.Wasm.decode.done(List<&2, List<&2, Word(8n)>>, Dc.Wasm.decode.list(~List<&2, Word(8n)>, ~(f => b => Dc.Wasm.decode.bytes(b)), 0n, c))

def Functions.cons(ok: Bool, f: Function, r: Maybe<&2, List<&2, Function>>) -> Maybe<&2, List<&2, Function>>:
  match ok r:
    case True{} Some{fs}:
      Some{Con{f, fs}}
    case _ _:
      None{}

# the functions from the number i on: each one has a name, and no other names are
# there
def Functions.zip(ns: List<&2, Named>, cs: List<&2, List<&2, Word(8n)>>, +i: U32) -> Maybe<&2, List<&2, Function>>:
  match ns cs:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{Named{j, k}, ns2} Con{c, cs2}:
      Functions.cons(U32.is_eq(j, i), Function{Name.origin(k), c}, Functions.zip(ns2, cs2, U32.inc(i)))
    case _ _:
      None{}

def Module.functions.of(+p: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Function>>:
  Maybe.bind(&2, List<&2, Named>, List<&2, Function>, Maybe.bind(&2, List<&2, Word(8n)>, List<&2, Named>, Bytes.section(p, 0n), c => Name.section(c)), ns =>
    Maybe.bind(&2, List<&2, List<&2, Word(8n)>>, List<&2, Function>, Maybe.bind(&2, List<&2, Word(8n)>, List<&2, List<&2, Word(8n)>>, Bytes.section(p, 10n), c => Code.section(c)), cs =>
      Functions.zip(ns, cs, 0)))

# the functions of the module of the bytes p, in the order of their numbers: what
# the name of each says, and its code
def Module.functions(p: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Function>>:
  Module.functions.of(List.drop(&2, Word(8n), p, 8n))

# functions of the origin o, with the codes cs
def Functions.of(cs: List<&2, List<&2, Word(8n)>>, +o: Origin) -> List<&2, Function>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{Function{o, c}, Functions.of(rest, o)}

# the codes of the functions of an object. t: the numbers of the functions and of
# the labels
def Bodies.codes(bs: List<&2, Em.Body>, +t: Lk.Table) -> List<&2, List<&2, Word(8n)>>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Em.Body{_, _, ps}, rest}:
      Con{Lk.Pieces.link(ps, t, Nil{}), Bodies.codes(rest, t)}

# the functions that the compiler makes of the defs ds, def by def
def Defs.functions(ds: List<&2, Bk.Def>, +kn: Bd.Known, +t: Lk.Table) -> List<&2, Function>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      List.append(&2, Function, Functions.of(Bodies.codes(Lk.Obj.bodies(Bd.Out.obj(Bd.Known.out(kn, d))), t), Origin.def{Bd.Def.name(d)}), Defs.functions(rest, kn, t))

# the defs of a book, each name once, in the order of their names
def Book.defs(ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Lk.Trie.values(Bk.Def, Bd.Defs.of(ds), Nil{})

# LAW, every function has the right origin: the functions of a program, read back
# from its bytes with their names, are some of the compiler's own (cs), which are
# marked as such, and then those that the compiler makes of each def of the book,
# with the name of this def. small: the sizes in a module are numbers of 32 bits
law every_function_has_the_right_origin:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for small: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), Bd.Book.build(n, ds)))) == List.length(&2, Word(8n), Bd.Book.build(n, ds)) : Nat}
  exs cs: List<&2, List<&2, Word(8n)>>
  exs t: Lk.Table
  {Module.functions(Bd.Book.build(n, ds)) == Some{List.append(&2, Function, Functions.of(cs, Origin.own{}), Defs.functions(Book.defs(ds), Book.known(n, ds), t))} : Maybe<&2, List<&2, Function>>}
