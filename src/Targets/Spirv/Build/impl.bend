import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Build/impl.bend as Bui
import ../Machine/impl.bend as Ma
import ../Code/impl.bend as Cd
import ../Link/impl.bend as Lk

# The program of a book
# =====================

def Funs.bodies(fs: List<&2, Nt.Fun>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      Con{Cd.Fun.body(f), Funs.bodies(rest, r)}

def Opt.funs(o: Dr.Opt) -> List<&2, Nt.Fun>:
  match o:
    case Dr.Opt{bs, _}:
      Sl.Home.funs(bs)

# the functions of the side s of the def d
def Def.funs(kn: Bui.Known, s: Nt.Side, +d: Bk.Def) -> List<&2, Nt.Fun>:
  match kn:
    case Bui.Known{n, sg, +ifs, fd}:
      Opt.funs(Bui.Def.opt(s, n, fd, sg, Bui.Scope.of(Bui.Def.names(d), ifs), Bui.Iface.info(Nm.Trie.get(Bui.Iface, Bui.Def.name(d), ifs)), d))

def Defs.bodies(d: Maybe<&2, Bk.Def>, kn: Bui.Known, s: Nt.Side) -> List<&2, Cd.Body>:
  match d:
    case None{}:
      Nil{}
    case Some{d0}:
      Funs.bodies(Def.funs(kn, s, d0), Nil{})

# Walk
# ----
#
# A program has the homes that its start names, those that the functions of these name, and so on.

def Home.key(s: Nt.Side, k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(Lk.Side.byte(s)), k}

def Words.homes(ws: List<&2, Cd.Word32>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match ws:
    case Nil{}:
      r
    case Con{Cd.Word32.fn{Nt.Fn.def{s, k, _}}, rest}:
      Words.homes(rest, Con{Nt.Home.def{s, k}, r})
    case Con{_, rest}:
      Words.homes(rest, r)

def Bodies.homes(bs: List<&2, Cd.Body>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match bs:
    case Nil{}:
      r
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Bodies.homes(rest, Words.homes(ws, r))

# the homes that are there, the functions so far, and the homes of the next round
type Walk is Data:
  Walk{has: Nm.Trie<Unit>, bs: List<&2, Cd.Body>, ns: List<&2, Nt.Home>}

def Walk.with(+bs: List<&2, Cd.Body>, has: Nm.Trie<Unit>, cs: List<&2, Cd.Body>, ns: List<&2, Nt.Home>) -> Walk:
  Walk{has, List.append(&2, Cd.Body, bs, cs), Bodies.homes(bs, ns)}

def Walk.add(old: Maybe<&2, Unit>, +s: Nt.Side, +k: List<&2, Word(8n)>, w: Walk, ds: Nm.Trie<Bk.Def>, kn: Bui.Known) -> Walk:
  match old w:
    case Some{_} w0:
      w0
    case None{} Walk{has, bs, ns}:
      Walk.with(Defs.bodies(Nm.Trie.get(Bk.Def, k, ds), kn, s), Nm.Trie.set(Unit, Home.key(s, k), Some{Unit{}}, has), bs, ns)

def Walk.has(w: Walk) -> Nm.Trie<Unit>:
  match w:
    case Walk{has, _, _}:
      has

def Walk.round(hs: List<&2, Nt.Home>, +w: Walk, +ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> Walk:
  match hs:
    case Nil{}:
      w
    case Con{Nt.Home.def{+s, +k}, rest}:
      Walk.round(rest, Walk.add(Nm.Trie.get(Unit, Home.key(s, k), Walk.has(w)), s, k, w, ds, kn), ds, kn)
    case Con{Nt.Home.rt{}, rest}:
      Walk.round(rest, w, ds, kn)

# each round but the last one adds a home
def Walk.go(n: Nat, w: Walk, +ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> List<&2, Cd.Body>:
  match n w:
    case 1n+p Walk{has, bs, Con{h, ns}}:
      Walk.go(p, Walk.round(Con{h, ns}, Walk{has, bs, Nil{}}, ds, kn), ds, kn)
    case _ Walk{_, bs, _}:
      bs

def Start.walk(+bs: List<&2, Cd.Body>) -> Walk:
  Walk{Nm.Trie.empty{}, bs, Bodies.homes(bs, Nil{})}

def Book.bodies.of(rs: List<&2, Nt.Fun>, +ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> List<&2, Cd.Body>:
  Walk.go(1n+Nat.mul(3n, Bui.Trie.size(Bk.Def, ds, 0n)), Start.walk(Funs.bodies(rs, Funs.bodies(Bui.Start.funs(kn), Nil{}))), ds, kn)

def Book.bodies(+ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> List<&2, Cd.Body>:
  Book.bodies.of(Rt.Runtime.funs(), ds, kn)

# Bytes
# -----

def U32.bytes(x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(16n, 16n, w)
      +h = Sd.Word.high(16n, 16n, w)
      Con{Sd.Word.low(8n, 8n, l), Con{Sd.Word.high(8n, 8n, l), Con{Sd.Word.low(8n, 8n, h), Con{Sd.Word.high(8n, 8n, h), r}}}}

def Words.bytes(ws: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ws:
    case Nil{}:
      r
    case Con{x, rest}:
      U32.bytes(x, Words.bytes(rest, r))

# the bytes of a program (Targets/Spirv/Model/impl.bend): one module, the machine, and the code
def Code.bytes(+ms: List<&2, U32>, code: List<&2, U32>) -> List<&2, Word(8n)>:
  match code:
    case Nil{}:
      U32.bytes(1, U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Words.bytes(ms, Nil{})))
    case Con{x, rest}:
      U32.bytes(1, U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Words.bytes(ms, U32.bytes(x, Words.bytes(rest, Nil{})))))

def Code.bytes.box(b: Lk.Box, code: List<&2, U32>) -> List<&2, Word(8n)>:
  match code:
    case Nil{}:
      Code.bytes(Lk.Box.words(b), Nil{})
    case Con{x, rest}:
      Code.bytes(Lk.Box.words(b), Con{x, rest})

# most: how many locals a function may use
def Bodies.bytes.of(+b: Lk.Box, bs: List<&2, Cd.Body>, most: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Code.bytes.box(b, ws), Lk.Program.code.box(b, bs, most))

def Bodies.bytes(bs: List<&2, Cd.Body>, most: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Bodies.bytes.of(Lk.Box{}, bs, most)

# with so many locals, the frames take no more memory than each program may have (Session.need)
def Locals.few() -> U32:
  65536

# with so many, they take all that a driver gives
def Locals.most() -> U32:
  16777216

def Locals.most.of(b: Lk.Box) -> U32:
  match b:
    case Lk.Box{}:
      Locals.most()

# a program that ends at once with the status s
def Status.bytes.of(b: Lk.Box, rs: List<&2, Nt.Fun>, s: Nt.Wd) -> List<&2, Word(8n)>:
  Maybe.default(&2, List<&2, Word(8n)>, Bodies.bytes.of(b, Funs.bodies(rs, Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{s}}}], Nil{})), Locals.few()), Nil{})

def Status.bytes(s: Nt.Wd) -> List<&2, Word(8n)>:
  Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), s)

# a program that is too large is compiled again without the optimizer; when it is still too large, it
# is one that runs out of memory at once
def Book.build.of(+b: Lk.Box, +o: Bui.Own, +t: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> List<&2, Word(8n)>:
  +rt = Bui.Own.funs(o)
  Bui.Module.first(Bodies.bytes.of(b, Book.bodies.of(rt, t, kn), Locals.few()),
    u => Bui.Module.first(Bodies.bytes.of(b, Book.bodies.of(rt, t, Bui.Known.plain(kn)), Locals.most.of(b)),
      v => Status.bytes.of(b, rt, Nt.Status.memory())))

# n: how many defs the optimizer may put in place of calls, in each def
def Book.build(b: Lk.Box, o: Bui.Own, n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  +t = Bui.Defs.of(ds)
  Book.build.of(b, o, t, Bui.Known.of.in(n, ds, t))

def Bytes.build.of(+b: Lk.Box, +o: Bui.Own, few: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match few ds:
    case False{} _:
      Status.bytes.of(b, Bui.Own.funs(o), Nt.Status.memory())
    case True{} None{}:
      Status.bytes.of(b, Bui.Own.funs(o), Nt.Status.none())
    case True{} Some{ds0}:
      Book.build(b, o, n, ds0)

# the program of the book whose bytes are p. A book of 2^26 bytes or more needs more memory than a
# program can have; bytes that are no book give no result
def Bytes.build(n: Nat, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bytes.build.of(Lk.Box{}, Bui.Own{}, Bui.Bytes.are_few(p, 0), n, Bk.Book.read(p))

# the program of the book ds, given its core trie t = Bui.Defs.of(ds) and found flag fd
def Bytes.build.in(+b: Lk.Box, +o: Bui.Own, few: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  match few:
    case False{}:
      Status.bytes.of(b, Bui.Own.funs(o), Nt.Status.memory())
    case True{}:
      Book.build.of(b, o, t, Bui.Known.of.with(n, ds, t, fd))
