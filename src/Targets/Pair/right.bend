# Pair: the law of README 2.5 for the target of README 3.3
# ========================================================
#
# A pair is a target like the others (../shared/target.bend says what Right is): the programs that ./make.bend makes of a book, with the ordinary
# module of the book, give what Eval gives. The pair has the limits of its ordinary program and no others, and enough memory for that one is
# enough for the pair: when a role gives up, or the coordinator stops, the ordinary program runs.
# The ordinary module in the pair is the one of our own builder (../Wasm/Build/impl.bend, Bytes.build).

import Base
import ../../Shared/tree.bend as Tr
import ../../Shared/tree_nat.bend as Tn
import ../../Book/impl.bend as Bk
import ../../Compiler/Build/impl.bend as Bd
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ../Wasm/Model/impl.bend as W
import ../Wasm/Model/host.bend as Wh
import ../Wasm/spec.bend as Ws
import ../Wasm/Build/impl.bend as Bui
import ../Spirv/Model/impl.bend as S
import ../Spirv/Model/host.bend as Sh
import ../Spirv/spec.bend as Ss
import ./Model/impl.bend as F
import ./Model/raw.bend as Raw
import ./Model/target.bend as Tg
import ./instances.bend as I
import ./make.bend as Mk

# The target
# ----------

# ordinary, main: the engines of the ordinary module and of main; helper: the driver of the helper; seen: what the clocks showed and which
# machines were lost; stop: how many inputs the coordinator answers before it stops without a result
type Driver<-H: Data> is Data:
  Driver{ordinary: W.Wasm.Engine, main: W.Wasm.Engine, helper: H, seen: List<&2, Raw.Raw.Seen>, stop: Nat}

# one fuel is enough for all drivers with these sizes. A coordinator that stops earlier needs no more
type Size<-Z: Data> is Data:
  Size{ordinary: Word(64n), main: Word(64n), helper: Z, seen: Nat}

def Driver.size(~H: Data, ~Z: Data, ~size: H -> Z, d: Driver<H>) -> Size<Z>:
  match d:
    case Driver{o, m, h, vs, _}: Size{Ws.Engine.pages(o), Ws.Engine.pages(m), size(h), List.length(&2, Raw.Raw.Seen, vs)}

# the ordinary program is the way out of each failure, so only its engine must be open
def Driver.is_open(~H: Data, d: Driver<H>) -> Bool:
  match d:
    case Driver{o, _, _, _, _}: Ws.Engine.is_open(o)

def Driver.seen(~H: Data, d: Driver<H>) -> List<&2, Raw.Raw.Seen>:
  match d:
    case Driver{_, _, _, vs, _}: vs

def Size.is_enough(~Z: Data, p: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, ns: List<&2, Nat>, s: Size<Z>) -> Bool:
  match s:
    case Size{m, _, _, _}: Ws.Pages.are_enough(p, i, rs, ns, m)

def roles(a: I.X, b: I.X) -> Tr.Tree<Maybe<&2, I.X>>:
  Tn.Tree.nat.add(~I.X, Tn.Tree.nat.add(~I.X, Tr.Tree.none{}, 0n, a), 1n, b)

# the bytes of the pair: the ordinary module, main and the helper
def Pair.pack(w: T.Bytes(), a: T.Bytes(), b: T.Bytes()) -> T.Bytes():
  F.Bytes.pack(w, F.Bytes.pack(a, b))

def run.of(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, w: T.Bytes(), ms: Maybe<&2, F.Modules>, i: T.Bytes(), rs: List<&2, T.Bytes()>, d: Driver<H>) -> Oc.Outcome:
  match ms d:
    case Some{F.Modules{a, b}} Driver{o, m, h, vs, n}:
      Tg.run(f, w, i, rs, Tg.Driver{o, roles(I.X.wasm{f, Wh.Wasm.resident(a, m)}, machine(f)(b)(h)), vs, n})
    case None{} _: Oc.Outcome.unsupported{}

def run.in(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, ms: Maybe<&2, F.Modules>, i: T.Bytes(), rs: List<&2, T.Bytes()>, d: Driver<H>) -> Oc.Outcome:
  match ms:
    case Some{F.Modules{w, r}}: run.of(~H, ~machine, f, w, F.Bytes.unpack(r), i, rs, d)
    case None{}: Oc.Outcome.unsupported{}

# each step of a role has the fuel f, and so has the ordinary program
def run(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, v: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, d: Driver<H>) -> Oc.Outcome:
  run.in(~H, ~machine, f, F.Bytes.unpack(v), i, rs, d)

# the pair v is right for the book bytes p
def Right(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, v: T.Bytes(), p: T.Bytes()) -> Type:
  T.Right(Driver<H>, Size<Z>, d => Driver.size(~H, ~Z, ~size, d), d => Driver.is_open(~H, d), o => Ws.Outcome.is_limit(o),
    q => i => rs => ns => s => Size.is_enough(~Z, q, i, rs, ns, s), f => x => i => rs => d => run(~H, ~machine, f, x, i, rs, d), v, p)

# The helpers
# -----------

def Wasm.machine(f: Nat, w: T.Bytes(), d: W.Wasm.Engine) -> I.X:
  I.X.wasm{f, Wh.Wasm.resident(w, d)}

def Spirv.machine(f: Nat, w: T.Bytes(), d: S.Spirv.Driver) -> I.X:
  I.X.spirv{f, Sh.Spirv.resident(w, d)}

# The statements
# --------------
#
# p is a book that a module can run. n, m: how many defs the optimizer may put in place of calls, in the roles and in the ordinary module.
# The premises main and helper say that the book has a pair

# w is right for p, n times. A premise that is a function can be used only once, and each of the four laws of the pair takes it
def Rights(w: T.Bytes(), p: T.Bytes(), n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Ws.Right(w, p) & Rights(w, p, m)

def Wasm.is_right() -> Type:
  @+n: Nat -> @+p: T.Bytes() -> @+ds: List<&2, Bk.Def> -> @+read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> @+few: {Bd.Bytes.are_few(p, 0) == True{} : Bool} ->
  @+m: Nat -> @+a: T.Bytes() -> @+b: T.Bytes() -> @+main: {Mk.Wasm.main(Mk.Book.prog(n, ds)) == Some{a} : Maybe<&2, T.Bytes()>} -> @+helper: {Mk.Wasm.helper(Mk.Book.prog(n, ds)) == Some{b} : Maybe<&2, T.Bytes()>} ->
  Right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Wasm.machine, Pair.pack(Bui.Bytes.build(m, p), a, b), p)

def Spirv.is_right() -> Type:
  @+n: Nat -> @+p: T.Bytes() -> @+ds: List<&2, Bk.Def> -> @+read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> @+few: {Bd.Bytes.are_few(p, 0) == True{} : Bool} ->
  @+m: Nat -> @+a: T.Bytes() -> @+b: T.Bytes() -> @+main: {Mk.Wasm.main(Mk.Book.prog(n, ds)) == Some{a} : Maybe<&2, T.Bytes()>} -> @+helper: {Mk.Spirv.helper(Mk.Book.prog(n, ds)) == Some{b} : Maybe<&2, T.Bytes()>} ->
  Right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~Spirv.machine, Pair.pack(Bui.Bytes.build(m, p), a, b), p)

# THE SAME FOR EACH ORDINARY MODULE w THAT IS RIGHT FOR p, whoever made it. The two statements above are the case of the module of our own builder
def Wasm.is_right.any() -> Type:
  @+n: Nat -> @+p: T.Bytes() -> @+ds: List<&2, Bk.Def> -> @+read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> @+few: {Bd.Bytes.are_few(p, 0) == True{} : Bool} ->
  @+w: T.Bytes() -> (@+k: Nat -> Rights(w, p, k)) -> @+a: T.Bytes() -> @+b: T.Bytes() -> @+main: {Mk.Wasm.main(Mk.Book.prog(n, ds)) == Some{a} : Maybe<&2, T.Bytes()>} -> @+helper: {Mk.Wasm.helper(Mk.Book.prog(n, ds)) == Some{b} : Maybe<&2, T.Bytes()>} ->
  Right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Wasm.machine, Pair.pack(w, a, b), p)

def Spirv.is_right.any() -> Type:
  @+n: Nat -> @+p: T.Bytes() -> @+ds: List<&2, Bk.Def> -> @+read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> @+few: {Bd.Bytes.are_few(p, 0) == True{} : Bool} ->
  @+w: T.Bytes() -> (@+k: Nat -> Rights(w, p, k)) -> @+a: T.Bytes() -> @+b: T.Bytes() -> @+main: {Mk.Wasm.main(Mk.Book.prog(n, ds)) == Some{a} : Maybe<&2, T.Bytes()>} -> @+helper: {Mk.Spirv.helper(Mk.Book.prog(n, ds)) == Some{b} : Maybe<&2, T.Bytes()>} ->
  Right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~Spirv.machine, Pair.pack(w, a, b), p)
