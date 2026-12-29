import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Build/impl.bend as Bui
import ../Code/impl.bend as Cd
import ../Link/impl.bend as Lk
import ../../shared/homes.bend as Wl
import ../../shared/walk.bend as Wk
import ../../shared/build.bend as Tb

# The program of a book
# =====================

def Funs.bodies(fs: List<&2, Nt.Fun>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      Con{Cd.Fun.body(f), Funs.bodies(rest, r)}

# Walk
# ----
#
# The object of a home is its functions in the code of the machine (Targets/shared/walk.bend).

def Obj.of(fs: List<&2, Nt.Fun>) -> List<&2, Cd.Body>:
  Funs.bodies(fs, Nil{})

def Words.homes(ws: List<&2, Cd.Word32>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match ws:
    case Nil{}:
      r
    case Con{Cd.Word32.fn{Nt.Fn.def{s, k, _}}, rest}:
      Con{Nt.Home.def{s, k}, Words.homes(rest, r)}
    case Con{_, rest}:
      Words.homes(rest, r)

# the homes that the functions bs name
def Bodies.homes(bs: List<&2, Cd.Body>) -> List<&2, Nt.Home>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Words.homes(ws, Bodies.homes(rest))

# the functions of the homes ts of hs, then r
def Homes.bodies(ts: List<&2, Nt.Home>, +hs: Wl.Homes<Wk.Seen<List<&2, Cd.Body>>>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match ts:
    case Nil{}:
      r
    case Con{h, rest}:
      List.append(&2, Cd.Body, Maybe.default(&2, List<&2, Cd.Body>, Wk.Seen.obj(List<&2, Cd.Body>, Wl.Homes.get(Wk.Seen<List<&2, Cd.Body>>, h, hs)), Nil{}), Homes.bodies(rest, hs, r))

def Walk.bodies(w: Wk.Walk<Bui.Book, List<&2, Cd.Body>>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match w:
    case Wk.Walk{_, hs, _, ts, _}:
      Homes.bodies(ts, hs, r)

# bs: the functions of the runtime, and those that start the program
def Start.bodies(+bs: List<&2, Cd.Body>, +b: Bui.Book) -> List<&2, Cd.Body>:
  Walk.bodies(Wk.Program.walk(~Bui.Book, ~List<&2, Cd.Body>, ~Bodies.homes, ~(st => h => Wk.Book.get(~List<&2, Cd.Body>, ~Obj.of, st, h)), Bui.Book.defs(b), Bodies.homes(bs), b), bs)

def Book.bodies.of(rs: List<&2, Nt.Fun>, ds: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> List<&2, Cd.Body>:
  Start.bodies(Funs.bodies(rs, Funs.bodies(Bui.Start.funs(kn), Nil{})), Bui.Book{ds, kn})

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
  Maybe.default(&2, List<&2, Word(8n)>, Bodies.bytes.of(b, Funs.bodies(rs, Funs.bodies(Tb.Status.funs(s), Nil{})), Locals.few()), Nil{})

def Status.bytes(s: Nt.Wd) -> List<&2, Word(8n)>:
  Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), s)

type BoxOwn is Data:
  BoxOwn{b: Lk.Box, o: Bui.Own}

type BoxFuns is Data:
  BoxFuns{b: Lk.Box, rt: List<&2, Nt.Fun>}

def BoxOwn.funs(x: BoxOwn) -> BoxFuns:
  match x:
    case BoxOwn{b, o}:
      BoxFuns{b, Bui.Own.funs(o)}

def BoxFuns.fast(r: BoxFuns, ds: Nm.Trie<Bk.Def>, kn: Bui.Known) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case BoxFuns{b, rt}:
      Bodies.bytes.of(b, Book.bodies.of(rt, ds, kn), Locals.few())

def BoxFuns.plain(r: BoxFuns, ds: Nm.Trie<Bk.Def>, kn: Bui.Known) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case BoxFuns{+b, rt}:
      Bodies.bytes.of(b, Book.bodies.of(rt, ds, kn), Locals.most.of(b))

def BoxFuns.status(r: BoxFuns, s: Nt.Wd) -> List<&2, Word(8n)>:
  match r:
    case BoxFuns{b, rt}:
      Status.bytes.of(b, rt, s)

# a program that is too large is compiled again without the optimizer; when it is still too large, it
# is one that runs out of memory at once (Targets/shared/build.bend)
def Book.build.of(+b: Lk.Box, +o: Bui.Own, +t: Nm.Trie<Bk.Def>, +kn: Bui.Known) -> List<&2, Word(8n)>:
  Tb.Book.build.of(~BoxFuns, ~BoxFuns.fast, ~BoxFuns.plain, ~BoxFuns.status, BoxOwn.funs(BoxOwn{b, o}), t, kn)

# n: how many defs the optimizer may put in place of calls, in each def
def Book.build(b: Lk.Box, o: Bui.Own, n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Tb.Book.build(~BoxFuns, ~BoxFuns.fast, ~BoxFuns.plain, ~BoxFuns.status, BoxOwn.funs(BoxOwn{b, o}), n, ds)

def Bytes.build.of(+b: Lk.Box, +o: Bui.Own, few: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  Tb.Bytes.build.of(~BoxOwn, ~BoxFuns, ~BoxOwn.funs, ~BoxFuns.fast, ~BoxFuns.plain, ~BoxFuns.status, BoxOwn{b, o}, few, n, ds)

# the program of the book whose bytes are p. A book of 2^26 bytes or more needs more memory than a
# program can have; bytes that are no book give no result
def Bytes.build(n: Nat, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Tb.Bytes.build(~BoxOwn, ~BoxFuns, ~BoxOwn.funs, ~BoxFuns.fast, ~BoxFuns.plain, ~BoxFuns.status, BoxOwn{Lk.Box{}, Bui.Own{}}, n, p)

# the program of the book ds, given its core trie t = Bui.Defs.of(ds) and found flag fd
def Bytes.build.in(+b: Lk.Box, +o: Bui.Own, few: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, fd: Bool) -> List<&2, Word(8n)>:
  Tb.Bytes.build.in(~BoxOwn, ~BoxFuns, ~BoxOwn.funs, ~BoxFuns.fast, ~BoxFuns.plain, ~BoxFuns.status, BoxOwn{b, o}, few, n, ds, t, fd)
