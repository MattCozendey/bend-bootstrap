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
import ../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../Link/impl.bend as Lk
import ../Link/numbers.bend as Nu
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

# Short names
# -----------
#
# When the names of a program would take too many bytes, each function of a def but the
# first one of its home has only the number of that first one, in decimal digits
# (Link/numbers.bend: Name.short). The full name of a function of a def has one of the
# bytes : = ~ in it, so it is no such number.

def Name.number.at(is_digit: Bool, x: U32, n: Nat, more: Nat -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match is_digit:
    case True{}:
      more(Nat.add(Nat.sub(U32.to_nat(x), 48n), Nat.mul(n, 10n)))
    case False{}:
      None{}

# the number with the digits bs after those of n; None{}: bs has another byte
def Name.number(bs: List<&2, Word(8n)>, n: Nat) -> Maybe<&2, Nat>:
  match bs:
    case Nil{}:
      Some{n}
    case Con{b, rest}:
      +x = Sd.Byte.to_u32(b)
      Name.number.at(U32.is_ge(x, 48) && U32.is_le(x, 57), x, n, m => Name.number(rest, m))

def Names.at.if(here: Bool, k: List<&2, Word(8n)>, more: Unit -> Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match here:
    case True{}:
      Some{k}
    case False{}:
      more(Unit{})

# the name of the function i
def Names.at(ns: List<&2, Named>, +i: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  match ns:
    case Nil{}:
      None{}
    case Con{Named{j, k}, rest}:
      Names.at.if(U32.is_eq(j, i), k, u => Names.at(rest, i))

def Name.full.of(n: Maybe<&2, Nat>, k: List<&2, Word(8n)>, ns: List<&2, Named>) -> List<&2, Word(8n)>:
  match n:
    case Some{m}:
      Maybe.default(&2, List<&2, Word(8n)>, Names.at(ns, U32.from_nat(m)), k)
    case None{}:
      k

# a full name for the home of the function with the name k: when k is a number, it is the
# name of the function with this number. ns: all names
def Name.full(+k: List<&2, Word(8n)>, ns: List<&2, Named>) -> List<&2, Word(8n)>:
  Name.full.of(Name.number(k, 0n), k, ns)

# the names ms with full ones for the short ones
def Names.full(ms: List<&2, Named>, +ns: List<&2, Named>) -> List<&2, Named>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Named{i, k}, rest}:
      Con{Named{i, Name.full(k, ns)}, Names.full(rest, ns)}

# ELF64 decoding
# --------------

def Read.u32(bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<U32>>:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, rest}}}}:
      Some{Dc.Wasm.Decoded{U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))}, rest}}
    case _:
      None{}

def Read.take(n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>:
  match n bs:
    case 0n r:
      Some{Dc.Wasm.Decoded{Nil{}, r}}
    case 1n+p Con{b, rest}:
      Dc.Wasm.decode.map(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => Con{b, xs}, Read.take(p, rest))
    case 1n+_ Nil{}:
      None{}

def Read.body(bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>:
  Dc.Wasm.decode.bind(U32, List<&2, Word(8n)>, Read.u32(bs), lo => r1 =>
    Dc.Wasm.decode.bind(U32, List<&2, Word(8n)>, Read.u32(r1), hi => r2 =>
      Dc.Wasm.decode.bind(U32, List<&2, Word(8n)>, Read.u32(r2), _ => r3 =>
        Dc.Wasm.decode.bind(U32, List<&2, Word(8n)>, Read.u32(r3), _ => r4 =>
          Read.take(Nat.add(U32.to_nat(lo), Lk.Nat.twice(32n, U32.to_nat(hi))), r4)))))

def Read.bodies(n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, List<&2, Word(8n)>>>>:
  match n:
    case 0n:
      Some{Dc.Wasm.Decoded{Nil{}, bs}}
    case 1n+p:
      Dc.Wasm.decode.bind(List<&2, Word(8n)>, List<&2, List<&2, Word(8n)>>, Read.body(bs), c => r =>
        Dc.Wasm.decode.map(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, cs => Con{c, cs}, Read.bodies(p, r)))

def Names.section.of(r: Dc.Wasm.Decoded<U32>) -> Maybe<&2, List<&2, Named>>:
  match r:
    case Dc.Wasm.Decoded{z, payload}:
      Maybe.bind(&2, List<&2, Word(8n)>, List<&2, Named>, Dc.Wasm.decode.done(List<&2, Word(8n)>, Read.take(U32.to_nat(z), payload)), c =>
        Dc.Wasm.decode.done(List<&2, Named>, Dc.Wasm.decode.list(~Named, ~(f => b => Named.read(b)), 0n, c)))

def Names.section.if(ok: Bool, rest: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Named>>:
  match ok:
    case True{}:
      Maybe.bind(&2, Dc.Wasm.Decoded<U32>, List<&2, Named>, Read.u32(rest), r => Names.section.of(r))
    case False{}:
      None{}

# the names of functions in the trailing debug section [0x00, u32 len, uleb(count), ...]
def Names.section(c: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Named>>:
  match c:
    case Con{b, rest}:
      Names.section.if(U32.is_zero(Sd.Byte.to_u32(b)), rest)
    case Nil{}:
      None{}

def Functions.con(h: Nt.Home, c: List<&2, Word(8n)>, r: Maybe<&2, List<&2, Function>>) -> Maybe<&2, List<&2, Function>>:
  match r:
    case Some{fs}:
      Some{Con{Function{h, c}, fs}}
    case None{}:
      None{}

def Names.next(is_it: Bool, n: Named, ns: List<&2, Named>) -> List<&2, Named>:
  match is_it:
    case True{}:
      ns
    case False{}:
      Con{n, ns}

def Named.home(is_it: Bool, k: List<&2, Word(8n)>) -> Nt.Home:
  match is_it:
    case True{}:
      Name.home(k)
    case False{}:
      Nt.Home.rt{}

# the functions with the codes cs, from the number i on. One without a name is the
# compiler's own. None{}: there is a name without a function
def Functions.zip(cs: List<&2, List<&2, Word(8n)>>, ns: List<&2, Named>, +i: U32) -> Maybe<&2, List<&2, Function>>:
  match cs ns:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{c, cs2} Con{Named{+j, +k}, ns2}:
      +is_it = U32.is_eq(j, i)
      Functions.con(Named.home(is_it, k), c, Functions.zip(cs2, Names.next(is_it, Named{j, k}, ns2), U32.inc(i)))
    case Con{c, cs2} Nil{}:
      Functions.con(Nt.Home.rt{}, c, Functions.zip(cs2, Nil{}, U32.inc(i)))
    case Nil{} Con{_, _}:
      None{}

def Module.functions.of(r: Dc.Wasm.Decoded<List<&2, List<&2, Word(8n)>>>) -> Maybe<&2, List<&2, Function>>:
  match r:
    case Dc.Wasm.Decoded{cs, tail}:
      Maybe.bind(&2, List<&2, Named>, List<&2, Function>, Names.section(tail), +ns =>
        Functions.zip(cs, Names.full(ns, ns), 0))

def Module.functions.go(r: Dc.Wasm.Decoded<U32>, body: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Function>>:
  match r:
    case Dc.Wasm.Decoded{n, _}:
      Maybe.bind(&2, Dc.Wasm.Decoded<List<&2, List<&2, Word(8n)>>>, List<&2, Function>, Read.bodies(U32.to_nat(n), body), x => Module.functions.of(x))

# the functions of the ELF64 module with the bytes p, in the order of their numbers
def Module.functions(+p: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Function>>:
  Maybe.bind(&2, Dc.Wasm.Decoded<U32>, List<&2, Function>, Read.u32(List.drop(&2, Word(8n), p, 206n)), r => Module.functions.go(r, List.drop(&2, Word(8n), p, 2048n)))

# Functions of a book
# -------------------

# what the compiler makes the functions of a program of
type Made is Data:
  # of a book of which kn is known
  Made.book{kn: Bd.Known}
  # of no book: it runs out of memory at once
  Made.none{}

# the compiler's own functions: the runtime, whose object is rt, those that start the
# program, and the exports
def Made.own(m: Made, rt: Ob.Obj) -> Ob.Obj:
  match m:
    case Made.book{kn}:
      Lk.Runtime.with(rt, Bd.Start.funs(kn))
    case Made.none{}:
      Bd.Status.runtime(rt, Nt.Status.memory())

def Def.obj(kn: Bd.Known, s: Nt.Side, d: Maybe<&2, Bk.Def>) -> Maybe<&2, Ob.Obj>:
  match d:
    case Some{+d0}:
      Some{Bd.Out.obj(Bd.Known.out(kn, s, d0))}
    case None{}:
      None{}

# the functions that the compiler makes of the def that h names, for its side of h
def Made.obj(m: Made, h: Nt.Home, ds: Nm.Trie<Bk.Def>) -> Maybe<&2, Ob.Obj>:
  match m h:
    case Made.book{kn} Nt.Home.def{s, k}:
      Def.obj(kn, s, Nm.Trie.get(Bk.Def, k, ds))
    case _ _:
      None{}

# each home of ps has the functions that the compiler makes of its def in ds
def Parts.are_made(ps: List<&2, Nu.Part>, -m: Made, -ds: Nm.Trie<Bk.Def>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nu.Part{h, o}, rest}:
      Sigma<&2, &2, {Made.obj(m, h, ds) == Some{o} : Maybe<&2, Ob.Obj>}, _ => Parts.are_made(rest, m, ds)>

def Body.code(b: Ob.Body, t: Ob.Rows) -> List<&2, Word(8n)>:
  match b:
    case Ob.Body{_, _, ps}:
      Ob.Parts.bytes(ps, t, Nil{})

# the function at a number, with the numbers that its code names: a def's own, or the
# compiler's own
def Slot.function(s: Nu.Slot, t: Ob.Rows) -> Function:
  match s:
    case Nu.Slot.fn{h, _, b}:
      Function{h, Body.code(b, t)}
    case Nu.Slot.empty{}:
      Function{Nt.Home.rt{}, Body.code(Ob.Body.filler(), t)}

def Slots.functions(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked) -> List<&2, Function>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, rest}:
      Con{Slot.function(s, Nu.Slot.rows(s, rt, ps, l)), Slots.functions(rest, rt, ps, l)}

# the functions of l, the program of the homes ps with the compiler's own functions rt
def Linked.functions(+l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nu.Part>) -> List<&2, Function>:
  Slots.functions(Nu.Linked.slots(l), rt, ps, l)

# each function of ss is the function u of the object that ps has for its home h: none is
# an old one that was left at its number, and none has the wrong home
def Slots.are_of(ss: List<&2, Nu.Slot>, -ps: List<&2, Nu.Part>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Nu.Slot.empty{}, rest}:
      Slots.are_of(rest, ps)
    case Con{Nu.Slot.fn{h, u, b}, rest}:
      Sigma<&2, &2, Ob.Obj, o => Sigma<&2, &2, {Nu.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}, _ =>
        Sigma<&2, &2, {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}, _ => Slots.are_of(rest, ps)>>>

# what a compile links: the book; the book without the optimizer, when that is too large;
# or no book, when this is still too large
type Tried is Data:
  Tried.book{}
  Tried.plain{}
  Tried.none{}

def Tried.made(c: Tried, n: Nat, ds: List<&2, Bk.Def>) -> Made:
  match c:
    case Tried.book{}:
      Made.book{Bd.Known.of(n, ds)}
    case Tried.plain{}:
      Made.book{Bd.Known.of(0n, ds)}
    case Tried.none{}:
      Made.none{}

# LAW, every function has the right origin: read back from the bytes of a program with its
# name, each function is one that the compiler makes of the def that this name says, or one
# of the compiler's own, which are marked as such. A number that no function has is that of
# one that does nothing, which counts as the compiler's own. ps: the homes in the program
law every_function_has_the_right_origin:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  exs c: Tried
  exs ps: List<&2, Nu.Part>
  Parts.are_made(ps, Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Made.own(Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs()))}]) == True{} : Bool} &
    Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Made.own(Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs())), ps)), Con{Nu.Part{Nt.Home.rt{}, Made.own(Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs()))}, ps}) &
    {Module.functions(Bd.Book.build(Ob.Obj.of(Rt.Runtime.funs()), n, ds)) ==
      Some{Linked.functions(Nu.Parts.linked(Made.own(Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs())), ps), Made.own(Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs())), ps)} : Maybe<&2, List<&2, Function>>}
