import Base
import ../../../Shared/bittree.bend as Bt
import ../../../Shared/ctrl.bend as Ct
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/calls.bend as Nc
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/lanes.bend as Rl
import ../../../Compiler/Runtime/program.bend as Rp
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Select/forks.bend as Fk
import ../../../Compiler/Build/impl.bend as Bd
import ../../shared/walk.bend as Wk
import ../../shared/build.bend as Tb
import ../tuning.bend as Tune
import ../Machine/impl.bend as Ma
import ../Machine/group.bend as Gr
import ../Code/impl.bend as Cd
import ../Link/impl.bend as Lk
import ./impl.bend as Bui

# The program of a book for many lanes
# ====================================
#
# UNFINISHED (../Machine/group.bend): ./impl.bend with the flags of forks in the headers of frames, with
# a mark on each jump to a function of a def, and with room for the helpers.

# The first lane starts with the memory of the program for one lane, and has the same numbers
def Layout() -> Rt.Layout:
  Tune.layout()

# Flags
# -----

def Rejoins.has(ws: List<&2, Nc.Rejoin>, +g: Nt.Fn) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Nc.Rejoin{h, _}, rest}:
      Bool.or(Nt.Fn.is_eq(g, h), Rejoins.has(rest, g))

def Entry.is_some(e: Maybe<&2, Fk.Entry>) -> Bool:
  Maybe.is_some(&2, Fk.Entry, e)

def Flag.of(b: Bool, x: U32) -> U32:
  Bool.pick(U32, b, x, 0)

# whether x is the high half of a header of two words or more
def High.is_frame(+x: U32) -> Bool:
  Bool.and(U32.is_eq(U32.and(x, 8191), 1920), U32.is_lt(8191, x))

def Words.flags(ws: List<&2, Cd.Word32>, +t: Bt.BitTree<Fk.Entry>, +gs: List<&2, Nc.Rejoin>) -> List<&2, Cd.Word32>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{Cd.Word32.fn{+g}, Con{Cd.Word32.k{+x}, rest}}:
      Con{Cd.Word32.fn{g}, Con{Cd.Word32.k{Bool.pick(U32, High.is_frame(x), U32.or(x, U32.or(Flag.of(Entry.is_some(Fk.Frames.at(t, g)), 1), Flag.of(Rejoins.has(gs, g), 2))), x)}, Words.flags(rest, t, gs)}}
    case Con{w, rest}:
      Con{w, Words.flags(rest, t, gs)}

# whether the first word x is of a jump that says where it goes
def Word.is_jump(+x: U32) -> Bool:
  U32.is_lt(U32.sub(U32.and(x, 255), 62), 3)

# the instructions ws, with a mark on each jump to a function of a def
def Words.marks(ws: List<&2, Cd.Word32>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{Cd.Word32.k{+o}, Con{a, Con{b, Con{Cd.Word32.fn{Nt.Fn.def{s, k, u}}, rest}}}}:
      Con{Cd.Word32.k{Bool.pick(U32, Word.is_jump(o), U32.or(o, 128), o)}, Con{a, Con{b, Con{Cd.Word32.fn{Nt.Fn.def{s, k, u}}, Words.marks(rest)}}}}
    case Con{o, Con{a, Con{b, Con{d, rest}}}}:
      Con{o, Con{a, Con{b, Con{d, Words.marks(rest)}}}}
    case vs:
      vs

def Body.marks(ws: List<&2, Cd.Word32>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{n, rest}:
      Con{n, Words.marks(rest)}
    case Nil{}:
      Nil{}

def Bodies.flags(bs: List<&2, Cd.Body>, +t: Bt.BitTree<Fk.Entry>) -> List<&2, Cd.Body>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Cd.Body{+f, top, n, ws}, rest}:
      Con{Cd.Body{f, top, n, Body.marks(Words.flags(ws, t, Fk.Frames.first(t, f)))}, Bodies.flags(rest, t)}

def Obj.of(+bs: List<&2, Fl.Block>) -> List<&2, Cd.Body>:
  Bodies.flags(Bui.Obj.of(Sl.Home.funs(~Tune.limits(), bs)), Fk.Frames.index(Sl.Home.blocks(~Tune.limits(), bs), Bt.BitTree.none{}))

# Walk
# ----
#
# As in ../../shared/walk.bend, with objects that are made of the blocks

def Out.of(o: Dr.Opt, ks: List<&2, List<&2, Word(8n)>>) -> Wk.Out<List<&2, Cd.Body>>:
  match o:
    case Dr.Opt{bs, lg}:
      Wk.Out{Obj.of(bs), lg, ks}

def Def.out(s: Nt.Side, n: Nat, fd: Bool, sg: Nm.Trie<Nv.Sig>, +r: Bd.Scope, i: Fc.Info, d: Bk.Def) -> Wk.Out<List<&2, Cd.Body>>:
  Out.of(Bd.Def.opt(~Tune.limits(), s, n, fd, sg, r, i, d), Bd.Scope.names(r))

def Known.out(kn: Bd.Known, s: Nt.Side, +d: Bk.Def) -> Wk.Out<List<&2, Cd.Body>>:
  match kn:
    case Bd.Known{n, sg, +ifs, fd}:
      Def.out(s, n, fd, sg, Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d)

def Known.made(d: Maybe<&2, Bk.Def>, kn: Bd.Known, s: Nt.Side) -> Maybe<&2, Wk.Out<List<&2, Cd.Body>>>:
  match d:
    case Some{d0}:
      Some{Known.out(kn, s, d0)}
    case None{}:
      None{}

def Book.made(+b: Bd.Book, s: Nt.Side, +k: List<&2, Word(8n)>) -> Wk.Got<Bd.Book, List<&2, Cd.Body>>:
  match b:
    case Bd.Book{ds, kn}:
      Wk.Got{Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), b}

def Book.get(b: Bd.Book, h: Nt.Home) -> Wk.Got<Bd.Book, List<&2, Cd.Body>>:
  match h:
    case Nt.Home.def{s, k}:
      Book.made(b, s, k)
    case Nt.Home.rt{}:
      Wk.Got{None{}, b}

def Start.bodies(+bs: List<&2, Cd.Body>, +b: Bd.Book) -> List<&2, Cd.Body>:
  Bui.Walk.bodies(Wk.Program.walk(~Bd.Book, ~List<&2, Cd.Body>, ~Bui.Bodies.homes, ~Book.get, Bd.Book.defs(b), Bui.Bodies.homes(bs), b), bs)

def Book.bodies(rs: List<&2, Nt.Fun>, ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Cd.Body>:
  Start.bodies(Bui.Funs.bodies(rs, Bui.Funs.bodies(Bd.Start.funs(kn), Nil{})), Bd.Book{ds, kn})

# Start
# -----

# the pages of control for the slices of all lanes, with frames of n words, and for the counts of their collections
def Slices.pages(+n: U32) -> U32:
  U32.inc(U32.shrn(U32.mul(Gr.Lanes(), U32.add(257, U32.mul(64, n))), 14n))

# as in ../Link/impl.bend, where a program ends that does not get what one lane needs. n: the pages of control for one lane.
# Then it asks for the slices of the others, goes on with any answer, and keeps for ../Machine/group.bend whether it got them. A program
# without forks asks for none
def Boot.out(+n: U32, +all: U32, forks: Bool) -> Cd.Out:
  +y = Layout()
  +pages = U32.from_nat(Rt.Layout.pages(y))
  +turn = Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))
  +more = Bool.pick(Cd.Out, forks, Cd.Host.put(Cd.Status.pages(), Cd.Const(0, 0), Cd.Const(U32.sub(all, n), 0),
    Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(all, 0), 1, Cd.Reg.put(U32.shrn(Gr.Wait.wide(), 1n), Cd.Const(1, 0), turn))), turn)
  +o1 = Lk.Regs.fill(Rp.Start.regs(~Tune.layout()), 8, Lk.Regs.fill([Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{Rt.Layout.old(y)}], 20, Lk.Regs.fill([Nt.Wd.adr{Rt.Layout.lim(y)}], 25, Lk.Regs.fill([Nt.Wd.adr{Rt.Layout.start(y)}], 27, more))))
  +o2 = Lk.Pages.ask(1, pages, pages, Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(),
    Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o1))))))
  Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, o2), o2)

def Fn.collects() -> Nt.Fn:
  Nt.Fn.rt{4002n}

def Collects.words(n: Nat, +i: Nat) -> List<&2, Cd.Word32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(i)}}, Collects.words(p, 1n+i)}

def Backs.words(n: Nat, +i: Nat) -> List<&2, Cd.Word32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Cd.Word32.fn{Nt.Fn.rt{Rl.Back.fn(i)}}, Backs.words(p, 1n+i)}

# where the collector is for each number of words, and then the way back to a checkpoint, which the machine reads
def Collects.body() -> Cd.Body:
  Cd.Body.of(Fn.collects(), 0n, Con{Cd.Word32.k{0}, List.append(&2, Cd.Word32, Collects.words(41n, 0n), Backs.words(41n, 0n))})

def Code.head(ws: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Con{a, Con{_, rest}}:
      Con{a, Con{5, rest}}
    case vs:
      vs

# the code starts at the function after the table of the collector
def Code.skip(ws: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Con{a, Con{b, Con{c, Con{U32.add(d, 83), rest}}}}
    case vs:
      vs

# whether the high half x of a header says that its frame is a fork
def High.is_fork(+x: U32) -> Bool:
  Bool.and(Bool.and(U32.is_eq(U32.and(x, 8188), 1920), U32.is_lt(8191, x)), U32.is_eq(U32.and(x, 1), 1))

def Words.fork(ws: List<&2, Cd.Word32>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.k{x}, rest}}:
      Ct.Or.then(High.is_fork(x), u => Words.fork(rest))
    case Con{_, rest}:
      Words.fork(rest)

def Bodies.fork(bs: List<&2, Cd.Body>) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Ct.Or.then(Words.fork(ws), u => Bodies.fork(rest))

# the functions of the collector that the machine does in bulk, by the number that their first instruction has then
def Bulk.number(f: Nt.Fn) -> U32:
  match f:
    case Nt.Fn.rt{12n}:
      1
    case Nt.Fn.rt{11n}:
      2
    case _:
      0

def Bulk.words(+k: U32, ws: List<&2, Cd.Word32>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{h, rest}:
      Con{h, Con{Cd.Word32.k{U32.or(Ma.Op.number(Ma.Op.go{}), 128)}, Con{Cd.Word32.k{k}, Con{Cd.Word32.k{0}, Con{Cd.Word32.k{4}, rest}}}}}
    case Nil{}:
      Nil{}

def Bulk.body(+k: U32, b: Cd.Body) -> Cd.Body:
  match b:
    case Cd.Body{f, top, n, ws}:
      Cd.Body{f, top, U32.add(n, 4), Bulk.words(k, ws)}

def Bulk.if(+k: U32, +b: Cd.Body) -> Cd.Body:
  Bool.pick(Cd.Body, U32.is_eq(k, 0), b, Bulk.body(k, b))

def Bulk.of(+b: Cd.Body) -> Cd.Body:
  match b:
    case Cd.Body{f, top, n, ws}:
      Bulk.if(Bulk.number(f), Cd.Body{f, top, n, ws})

def Bodies.bulk(bs: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Bulk.of(b), Bodies.bulk(rest)}

def Program.code(+bs: List<&2, Cd.Body>, forks: Bool) -> Maybe<&2, List<&2, U32>>:
  +n = U32.from_nat(Lk.Bodies.top(bs, 8n))
  Maybe.map(&2, List<&2, U32>, List<&2, U32>, ws => Code.skip(Code.head(ws)),
    Lk.Bodies.code(Con{Collects.body(), Con{Cd.Out.body(Boot.out(Lk.Frames.pages(n), Slices.pages(n), forks), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}}, n))

# the bytes of a program with the modules ms
def Modules.sizes(ms: List<&2, List<&2, U32>>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ms:
    case Nil{}:
      r
    case Con{m, rest}:
      Bui.U32.bytes(U32.from_nat(List.length(&2, U32, m)), Modules.sizes(rest, r))

def Modules.words(ms: List<&2, List<&2, U32>>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ms:
    case Nil{}:
      r
    case Con{m, rest}:
      Bui.Words.bytes(m, Modules.words(rest, r))

def Modules.bytes(+ms: List<&2, List<&2, U32>>, code: List<&2, U32>) -> List<&2, Word(8n)>:
  Bui.U32.bytes(U32.from_nat(List.length(&2, List<&2, U32>, ms)), Modules.sizes(ms, Modules.words(ms, Bui.Words.bytes(code, Nil{}))))

# a program without a fork has the machine for one lane only
def Modules.of(forks: Bool) -> List<&2, List<&2, U32>>:
  match forks:
    case True{}:
      [Gr.Wait.words(), Gr.Group.words()]
    case False{}:
      [Ma.Machine.words()]

def Bodies.bytes.of(+forks: Bool, bs: List<&2, Cd.Body>) -> Maybe<&2, List<&2, Word(8n)>>:
  Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Modules.bytes(Modules.of(forks), ws), Program.code(bs, forks))

def Bodies.bytes(+bs: List<&2, Cd.Body>) -> Maybe<&2, List<&2, Word(8n)>>:
  Bodies.bytes.of(Bodies.fork(bs), Bodies.bulk(bs))

def Fast(rs: List<&2, Nt.Fun>, ds: Nm.Trie<Bk.Def>, kn: Bd.Known) -> Maybe<&2, List<&2, Word(8n)>>:
  Bodies.bytes(Book.bodies(rs, ds, kn))

def Status(rs: List<&2, Nt.Fun>, s: Nt.Wd) -> List<&2, Word(8n)>:
  Maybe.default(&2, List<&2, Word(8n)>, Bodies.bytes(Bui.Funs.bodies(rs, Bui.Funs.bodies(Tb.Status.funs(s), Nil{}))), Nil{})

def Own.funs(o: Bd.Own) -> List<&2, Nt.Fun>:
  match o:
    case Bd.Own{}:
      Rl.Runtime.funs(Layout())

def Compiler.compile(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Tb.Bytes.build(~Tune.limits(), ~Bd.Own, ~List<&2, Nt.Fun>, ~Own.funs, ~Fast, ~Fast, ~Status, Bd.Own{}, 1000n, p)
