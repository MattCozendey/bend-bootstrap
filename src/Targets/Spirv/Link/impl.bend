import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/ctrl.bend as Ct
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rp
import ../../shared/place.bend as Pl
import ../../shared/label.bend as Lb
import ../Machine/impl.bend as Ma
import ../Code/impl.bend as Cd

# Link
# ====
#
# The code of a program: the words that the machine starts with, the functions of the start, then
# the others. Each function gets its place, and each label its number.

# The start
# ---------
#
# boot makes room for the frames, gets the first pages and fills the registers. turn is a turn of
# the program: it takes the input, or the next response, and runs; and goes on when that asks for
# something.

def Fn.boot() -> Nt.Fn:
  Nt.Fn.rt{4000n}

def Fn.turn() -> Nt.Fn:
  Nt.Fn.rt{4001n}

def Reg.answer() -> Cd.Ref:
  Cd.Ref.reg{2}

def End() -> Cd.Out:
  Cd.Out{0, 0n, Nil{}}

# ends of the program that say no more than the status s
def Stop(s: U32, r: Cd.Out) -> Cd.Out:
  Cd.Host.put(s, Cd.Ref.any{}, Cd.Ref.any{}, r)

# n more pages for the buffer b, which has k then; with fewer, the last instruction ends the program
def Pages.ask(b: U32, n: U32, k: U32, r: Cd.Out) -> Cd.Out:
  Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Const(n, 0), Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Reg.answer(), Cd.Const(k, 0), 1, r))

def Regs.fill(ws: List<&2, Nt.Wd>, +i: U32, r: Cd.Out) -> Cd.Out:
  match ws:
    case Nil{}:
      r
    case Con{w, rest}:
      Cd.Reg.put(i, Cd.Wd.ref(w), Regs.fill(rest, U32.inc(i), r))

# n: the pages of control that the frames need
def Boot.out.of(regs: List<&2, Nt.Wd>, +n: U32) -> Cd.Out:
  +pages = U32.from_nat(Rt.Start.pages())
  +o1 = Regs.fill(regs, 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Fn.turn()}, 0n, 0n, Stop(5, End())))
  +o2 = Pages.ask(1, pages, pages, Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Reg.answer(),
    Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Reg.answer(), o1))))))
  Bool.pick(Cd.Out, U32.is_lt(1, n), Pages.ask(0, U32.sub(n, 1), n, o2), o2)

def Boot.out(+n: U32) -> Cd.Out:
  Boot.out.of(Rp.Start.regs(), n)

def Runtime.ref(u: Nat) -> Cd.Ref:
  Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}

# go on when the local i is not the number n, else with the last k instructions
def Unless(i: Nat, n: Nat, k: U32, r: Cd.Out) -> Cd.Out:
  Cd.Test(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(i), Cd.Num(n), k, r)

# the locals: 0 how many bytes the input has; 1 its address; 2 the status of the run; 3 and 4 the
# address and the number of bytes of what it gives, which the first word of the memory has
def Turn.out() -> Cd.Out:
  +none = Stop(6, Stop(5, End()))
  +halt = Cd.Host.put(2, Cd.Local(3n), Cd.Local(4n), none)
  +more = Cd.Host.put(3, Cd.Local(3n), Cd.Local(4n), Cd.Jump.put(Nil{}, Cd.Word32.fn{Fn.turn()}, 0n, 0n, halt))
  +said = Unless(2n, 0n, Cd.Out.count(halt), Unless(2n, 1n, 1, Cd.Test(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more)))
  +read = Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, said))
  +runs = Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n, read)
  +puts = Unless(0n, 0n, Cd.Out.count(runs), Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), runs)))
  +room = Cd.Call.put([Nt.Exp.loc{0n}], Runtime.ref(Rt.Rt.alloc()), 1n, 0n, 5n, Cd.Test(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts))
  Cd.Host.put(1, Cd.Zero(), Cd.Zero(), Cd.Give(Ma.Op.move{}, Reg.answer(), Cd.Ref.any{}, 0n, room))

# Places
# ------

def Side.byte(s: Nt.Side) -> U32:
  match s:
    case Nt.Side.call{}:
      0
    case Nt.Side.value{}:
      1
    case Nt.Side.tree{}:
      2

def Key.of(s: U32, +u: U32, k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(s), Con{Sd.Byte.from_u32(u), Con{Sd.Byte.from_u32(U32.shrn(u, 8n)), Con{Sd.Byte.from_u32(U32.shrn(u, 16n)), k}}}}

# a name for each function
def Fn.key(f: Nt.Fn) -> List<&2, Word(8n)>:
  match f:
    case Nt.Fn.def{s, k, u}:
      Key.of(Side.byte(s), U32.from_nat(u), k)
    case Nt.Fn.rt{u}:
      Key.of(3, U32.from_nat(u), Nil{})

def Body.key(b: Cd.Body) -> List<&2, Word(8n)>:
  match b:
    case Cd.Body{f, _, _, _}: Fn.key(f)

def Body.size(b: Cd.Body) -> U32:
  match b:
    case Cd.Body{_, _, n, _}: n

def Bodies.unique(bs: List<&2, Cd.Body>, p: Pl.Places) -> Maybe<&2, Pl.Places>:
  Pl.Places.unique(~Cd.Body, ~Body.key, ~Body.size, bs, p)

# the names and the sizes of the functions bs. A new size of one function changes one path of the tree
def Bodies.parts(bs: List<&2, Cd.Body>) -> List<&2, Pl.Part>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Cd.Body{f, _, n, _}, rest}:
      Con{Pl.Part{Fn.key(f), n}, Bodies.parts(rest)}

def Bodies.places(bs: List<&2, Cd.Body>) -> Pl.Places:
  Pl.Places.adds(Bodies.parts(bs), Pl.Places.none())

# Labels
# ------
#
# False and True have the fixed numbers 64 and 65, which the machine knows; all other labels get
# order-independent numbers in [2^22, 2^24) from shared/label.bend.

def Labels.with(ls: Lb.Labels, +k: List<&2, Word(8n)>) -> Lb.Labels:
  Lb.Label.more(Lb.Label.cell(Nm.Name.hash(k)), k, ls)

def Labels.words(ws: List<&2, Cd.Word32>, ls: Lb.Labels) -> Lb.Labels:
  match ws:
    case Nil{}:
      ls
    case Con{Cd.Word32.label{k}, rest}:
      Labels.words(rest, Labels.with(ls, k))
    case Con{Cd.Word32.high{k, _}, rest}:
      Labels.words(rest, Labels.with(ls, k))
    case Con{_, rest}:
      Labels.words(rest, ls)

def Labels.of(bs: List<&2, Cd.Body>, ls: Lb.Labels) -> Lb.Labels:
  match bs:
    case Nil{}:
      ls
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Labels.of(rest, Labels.words(ws, ls))

def Labels.fit.go(ks: List<&2, List<&2, Word(8n)>>, +i: U32) -> Bool:
  match ks:
    case Nil{}:
      U32.is_lt(i, 8388608)
    case Con{_, rest}:
      Ct.And.then(U32.is_lt(i, 8388608), u => Labels.fit.go(rest, U32.inc(i)))

# whether fewer than 2^23 labels collide into others, so every number is below 2^24
def Labels.fit(ls: Lb.Labels) -> Bool:
  Labels.fit.go(Lb.Labels.others(ls), 0)

def Label.of.if(b: Bool, x: U32, more: Unit -> U32) -> U32:
  match b:
    case True{}:
      x
    case False{}:
      more(Unit{})

def Label.of(+k: List<&2, Word(8n)>, ls: Lb.Labels) -> U32:
  Label.of.if(Sd.Name.is_eq(k, Nt.Name.bool(False{})), 64,
    u => Label.of.if(Sd.Name.is_eq(k, Nt.Name.bool(True{})), 65,
      v => Lb.Label.number(Nm.Name.hash(k), k, ls)))

# Programs
# --------

def Found(x: Maybe<&2, U32>) -> U32:
  Maybe.default(&2, U32, x, 0)

def Word32.number(w: Cd.Word32, ps: Pl.Places, ls: Lb.Labels) -> U32:
  match w:
    case Cd.Word32.k{x}:
      x
    case Cd.Word32.label{k}:
      Label.of(k, ls)
    case Cd.Word32.high{k, flags}:
      U32.or(U32.shln(Label.of(k, ls), 7n), flags)
    case Cd.Word32.fn{f}:
      Found(Pl.Places.get(ps, Fn.key(f), 5))

def Words.link(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels, r: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Nil{}:
      r
    case Con{w, rest}:
      Con{Word32.number(w, ps, ls), Words.link(rest, ps, ls, r)}

def Bodies.link(bs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels) -> List<&2, U32>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Words.link(ws, ps, ls, Bodies.link(rest, ps, ls))

def Bodies.top(bs: List<&2, Cd.Body>, m: Nat) -> Nat:
  match bs:
    case Nil{}:
      m
    case Con{Cd.Body{_, k, _, _}, rest}:
      Bodies.top(rest, Nat.max(k, m))

# whether a function that one of the words names has no place: no program of the compiler has one
def Words.lack(ws: List<&2, Cd.Word32>, +ps: Pl.Places) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Cd.Word32.fn{f}, rest}:
      Ct.Or.then(Maybe.is_none(&2, Nat, Pl.Places.slot(ps, Fn.key(f))), u => Words.lack(rest, ps))
    case Con{_, rest}:
      Words.lack(rest, ps)

def Bodies.lack(bs: List<&2, Cd.Body>, +ps: Pl.Places) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Ct.Or.then(Words.lack(ws, ps), u => Bodies.lack(rest, ps))

# the most calls that have not returned at once, and the one that turn makes
def Depth() -> U32:
  16

# the pages of 8192 words that control needs for frames of n words
def Frames.pages(n: U32) -> U32:
  U32.inc(U32.shrn(U32.add(63, U32.mul(U32.mul(2, Depth()), n)), 13n))

# whether every body in bs has a distinct Fn.key
def Places.distinct(bs: List<&2, Cd.Body>, +t: Nm.Trie<Unit>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Cd.Body{+f, _, _, _}, rest}:
      +k = Fn.key(f)
      Ct.And.then(Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, k, t)),
        u => Places.distinct(rest, Nm.Trie.set(Unit, k, Some{Unit{}}, t)))

def Bodies.code.if(ok: Bool, bs: List<&2, Cd.Body>, ps: Pl.Places, ls: Lb.Labels, n: U32) -> Maybe<&2, List<&2, U32>>:
  match ok:
    case True{}:
      Some{Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Bodies.link(bs, ps, ls)}}}}}}
    case False{}:
      None{}

def Bodies.code.placed(m: Maybe<&2, Pl.Places>, +bs: List<&2, Cd.Body>, n: U32) -> Maybe<&2, List<&2, U32>>:
  match m:
    case None{}:
      None{}
    case Some{+ps}:
      Ct.If(~Maybe<&2, List<&2, U32>>, Bodies.lack(bs, ps), u => None{}, u =>
        +ls = Labels.of(bs, Lb.Labels.none())
        Bodies.code.if(Labels.fit(ls), bs, ps, ls, n))

def Bodies.code(+bs: List<&2, Cd.Body>, n: U32) -> Maybe<&2, List<&2, U32>>:
  Bodies.code.placed(Bodies.unique(bs, Pl.Places.none()), bs, n)

# the most words of 32 bits that the host takes as code (Targets/Spirv/Model/impl.bend)
def Code.limit() -> U32:
  1073725440

def Code.fit.in(+ws: List<&2, U32>, lim: U32) -> Maybe<&2, List<&2, U32>>:
  Bool.pick(Maybe<&2, List<&2, U32>>, Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)), Some{ws}, None{})

def Code.fit(+ws: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  Code.fit.in(ws, Code.limit())

# the code of a program of the functions bs, when it is not too large and no function uses more than
# most locals: the frames are memory too
def Program.code.go(ok: Bool, regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +n: U32, lim: U32) -> Maybe<&2, List<&2, U32>>:
  match ok:
    case True{}:
      Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Bodies.code(Con{Cd.Out.body(Boot.out.of(regs, Frames.pages(n)), Fn.boot(), 0n), Con{Cd.Out.body(Turn.out(), Fn.turn(), 0n), bs}}, n), ws => Code.fit.in(ws, lim))
    case False{}:
      None{}

def Program.code.with(regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, lim: U32) -> Maybe<&2, List<&2, U32>>:
  +top = Bodies.top(bs, 8n)
  +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
  Program.code.go(Nat.is_le(top, U32.to_nat(cap)), regs, bs, U32.from_nat(top), lim)

# opaque handle for large constants so proofs never reduce Machine.words, Start.regs, or Code.limit
type Box is Data:
  Box{}

def Box.words(b: Box) -> List<&2, U32>:
  match b:
    case Box{}:
      Ma.Machine.words()

def Box.regs(b: Box) -> List<&2, Nt.Wd>:
  match b:
    case Box{}:
      Rp.Start.regs()

def Box.limit(b: Box) -> U32:
  match b:
    case Box{}:
      Code.limit()

def Program.code.in(b: Box, regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, most: U32, lim: U32) -> Maybe<&2, List<&2, U32>>:
  match b:
    case Box{}:
      Program.code.with(regs, bs, most, lim)

def Program.code.box(+b: Box, +bs: List<&2, Cd.Body>, most: U32) -> Maybe<&2, List<&2, U32>>:
  Program.code.in(b, Box.regs(b), bs, most, Box.limit(b))

def Program.code(+bs: List<&2, Cd.Body>, most: U32) -> Maybe<&2, List<&2, U32>>:
  Program.code.box(Box{}, bs, most)
