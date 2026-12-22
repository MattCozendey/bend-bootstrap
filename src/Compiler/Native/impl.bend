import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk

# Native
# ======
#
# The compiler's low language: functions on words, with a heap of cells and a
# few registers. Labels and functions have names here; the linker gives them
# numbers, and Wasm gets 64 bits for each word. A function's code has no loop:
# a loop is a function that ends with a call of itself. Each value that a code
# binds is a new local, the next one.

# Words
# -----

# a function: the code j of the def k, or a function of the runtime
type Fn is Data:
  Fn.def{k: List<&2, Word(8n)>, j: Nat}
  Fn.rt{j: Nat}

# a kind of cell
type Cell is Data:
  # the constructor k with its n fields
  Cell.ctor{k: List<&2, Word(8n)>, n: Nat}
  Cell.pair{q: Bk.Quan}
  # a list of values: head and tail
  Cell.con{}
  # a header, then the values that the code captured; d: of a dead argument
  Cell.fun{d: Bool}
  Cell.exp{}
  # a header, the frame below, then the values
  Cell.frame{}

type Wd is Data:
  # a pointer to a cell at the address a; d: the value is Data
  Wd.ptr{t: Cell, d: Bool, a: Nat}
  # the constructor k with no fields
  Wd.ctor{k: List<&2, Word(8n)>}
  Wd.lab{k: List<&2, Word(8n)>}
  Wd.rfl{}
  Wd.opq{}
  Wd.nil{}
  # a Nat, a Word of n <= 32 bits and a U32
  Wd.nat{n: Nat}
  Wd.word{n: Nat, w: Word(n)}
  Wd.u32{w: Word(32n)}
  # a function and a thunk that captured no value
  Wd.fun{d: Bool, f: Fn}
  Wd.exp{f: Fn}
  # no value: what a helper gives when a match fails
  Wd.none{}
  # the first word of a cell of n words, whose code is f
  Wd.hdr{n: Nat, f: Fn}
  # the mark of a cell that the collector moved to a
  Wd.fwd{a: Nat}
  # an address and a number
  Wd.adr{a: Nat}
  Wd.num{n: Nat}

def Wd.is_data(w: Wd) -> Bool:
  match w:
    case Wd.ptr{_, d, _}:
      d
    case Wd.ctor{_}:
      True{}
    case Wd.lab{_}:
      True{}
    case Wd.rfl{}:
      True{}
    case Wd.nat{_}:
      True{}
    case Wd.word{_, _}:
      True{}
    case Wd.u32{_}:
      True{}
    case _:
      False{}

def Wd.all_data(ws: List<&2, Wd>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, rest}:
      Wd.is_data(w) && Wd.all_data(rest)

# whether a cell of the words ws is Data
def Cell.is_data(t: Cell, ws: List<&2, Wd>) -> Bool:
  match t ws:
    case Cell.ctor{_, _} ws0:
      Wd.all_data(ws0)
    case Cell.pair{Bk.Quan.Q0{}} Con{_, rest}:
      Wd.all_data(rest)
    case Cell.pair{_} ws0:
      Wd.all_data(ws0)
    case _ _:
      False{}

# Code
# ----

# a test of the words x and y; most look only at x
type Test is Data:
  # of two addresses or of two numbers
  Test.eq{}
  Test.lt{}
  # x is a constructor; the constructor k; one of n fields
  Test.is_ctor{}
  Test.ctor{k: List<&2, Word(8n)>}
  Test.count{n: Nat}
  # x is a pair; one of the quantity q
  Test.is_pair{}
  Test.pair{q: Bk.Quan}
  # x is a function of a dead argument (d) or of a live one; a thunk
  Test.fun{d: Bool}
  Test.exp{}
  # x is a label; the label k
  Test.is_lab{}
  Test.lab{k: List<&2, Word(8n)>}
  Test.rfl{}
  Test.nil{}
  Test.none{}
  # x is a Nat; the Nat 0; the largest one
  Test.is_nat{}
  Test.zero{}
  Test.top{}
  # x is a Word; the Word of no bits; one of 32 bits
  Test.is_word{}
  Test.empty{}
  Test.full{}
  Test.is_u32{}
  Test.ptr{}
  Test.data{}
  Test.fwd{}
  Test.hdr{}

# an operation on the words x and y; most use only x
type Op is Data:
  # the pair x, of the quantity Q1
  Op.q1{}
  # the Nat before x, and after x when it is less than the largest one
  Op.pred{}
  Op.succ{}
  # the first bit of the word x, as a Bool; the others; the word of the bit x
  # and the others y
  Op.head{}
  Op.tail{}
  Op.cons{}
  # between a U32 and its word
  Op.to_word{}
  Op.to_u32{}
  # the pointer x with the address y; the address of a pointer or a mark
  Op.move{}
  Op.adr{}
  # the mark of the address x
  Op.fwd{}
  # the number of words of the cell of a pointer x whose first word is y
  Op.size{}
  # numbers: x + y, x - y, and for an address x too; y - x of two addresses
  Op.add{}
  Op.sub{}
  Op.span{}

# an expression: it changes nothing
type Exp is Data:
  Exp.loc{i: Nat}
  Exp.imm{w: Wd}
  # the register i
  Exp.reg{i: Nat}
  # the word i of the cell that e, a pointer or an address, points to
  Exp.load{e: Exp, i: Nat}
  Exp.op{o: Op, x: Exp, y: Exp}
  Exp.if{o: Test, x: Exp, y: Exp, a: Exp, b: Exp}
  # the byte x of the input
  Exp.in{x: Exp}

type Ins is Data:
  # bind the word of e
  Ins.let{e: Exp, c: Ins}
  Ins.if{o: Test, x: Exp, y: Exp, h: Ins, m: Ins}
  # bind a new cell of the words es
  Ins.cell{t: Cell, es: List<&2, Exp>, c: Ins}
  # bind the word that the function f of the runtime gives
  Ins.call{f: Nat, es: List<&2, Exp>, c: Ins}
  # bind the word of a when the test holds, else what f gives
  Ins.fix{o: Test, x: Exp, y: Exp, a: Exp, f: Nat, es: List<&2, Exp>, c: Ins}
  # put e in the word i of the cell at the address a; in the register i
  Ins.store{a: Exp, i: Nat, e: Exp, c: Ins}
  Ins.set{i: Nat, e: Exp, c: Ins}
  # put the byte e at the end of the output
  Ins.out{e: Exp, c: Ins}
  # add so many pages to the memory; bind the number of pages before, or none
  Ins.grow{e: Exp, c: Ins}
  # go on with the function f, or with the one that the word i names
  Ins.jump{f: Fn, es: List<&2, Exp>}
  Ins.goto{i: Exp, es: List<&2, Exp>}
  Ins.ret{e: Exp}
  Ins.trap{}

# a function of n words
type Fun is Data:
  Fun{f: Fn, n: Nat, c: Ins}

# Meaning of the tests and operations
# -----------------------------------
#
# None{}: no code of the compiler does this.

# w bits hold the number n
def Nat.fits(+w: Nat, +n: Nat) -> Bool:
  Nat.is_eq(Word.to_nat(w, Sd.Word.from_nat(w, n)), n)

def Cell.is_ctor(t: Cell) -> Bool:
  match t:
    case Cell.ctor{_, _}:
      True{}
    case _:
      False{}

def Cell.is_ctor_of(t: Cell, k: List<&2, Word(8n)>) -> Bool:
  match t:
    case Cell.ctor{j, _}:
      Sd.Name.is_eq(j, k)
    case _:
      False{}

def Cell.has_count(t: Cell, n: Nat) -> Bool:
  match t:
    case Cell.ctor{_, m}:
      Nat.is_eq(m, n)
    case _:
      False{}

def Cell.is_pair(t: Cell) -> Bool:
  match t:
    case Cell.pair{_}:
      True{}
    case _:
      False{}

def Quan.is_eq(p: Bk.Quan, q: Bk.Quan) -> Bool:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

def Cell.is_pair_of(t: Cell, q: Bk.Quan) -> Bool:
  match t:
    case Cell.pair{p}:
      Quan.is_eq(p, q)
    case _:
      False{}

def Bool.is_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Cell.is_fun_of(t: Cell, d: Bool) -> Bool:
  match t:
    case Cell.fun{b}:
      Bool.is_eq(b, d)
    case _:
      False{}

def Cell.is_exp(t: Cell) -> Bool:
  match t:
    case Cell.exp{}:
      True{}
    case _:
      False{}

def Test.run(o: Test, x: Wd, y: Wd) -> Maybe<&2, Bool>:
  match o x y:
    case Test.eq{} Wd.adr{a} Wd.adr{b}:
      Some{Nat.is_eq(a, b)}
    case Test.eq{} Wd.num{a} Wd.num{b}:
      Some{Nat.is_eq(a, b)}
    case Test.eq{} _ _:
      None{}
    case Test.lt{} Wd.adr{a} Wd.adr{b}:
      Some{Nat.is_lt(a, b)}
    case Test.lt{} Wd.num{a} Wd.num{b}:
      Some{Nat.is_lt(a, b)}
    case Test.lt{} _ _:
      None{}
    case Test.is_ctor{} Wd.ptr{t, _, _} _:
      Some{Cell.is_ctor(t)}
    case Test.is_ctor{} Wd.ctor{_} _:
      Some{True{}}
    case Test.ctor{k} Wd.ptr{t, _, _} _:
      Some{Cell.is_ctor_of(t, k)}
    case Test.ctor{k} Wd.ctor{j} _:
      Some{Sd.Name.is_eq(j, k)}
    case Test.count{n} Wd.ptr{t, _, _} _:
      Some{Cell.has_count(t, n)}
    case Test.count{n} Wd.ctor{_} _:
      Some{Nat.is_eq(n, 0n)}
    case Test.is_pair{} Wd.ptr{t, _, _} _:
      Some{Cell.is_pair(t)}
    case Test.pair{q} Wd.ptr{t, _, _} _:
      Some{Cell.is_pair_of(t, q)}
    case Test.fun{d} Wd.ptr{t, _, _} _:
      Some{Cell.is_fun_of(t, d)}
    case Test.fun{d} Wd.fun{b, _} _:
      Some{Bool.is_eq(b, d)}
    case Test.exp{} Wd.ptr{t, _, _} _:
      Some{Cell.is_exp(t)}
    case Test.exp{} Wd.exp{_} _:
      Some{True{}}
    case Test.is_lab{} Wd.lab{_} _:
      Some{True{}}
    case Test.lab{k} Wd.lab{j} _:
      Some{Sd.Name.is_eq(j, k)}
    case Test.rfl{} Wd.rfl{} _:
      Some{True{}}
    case Test.nil{} Wd.nil{} _:
      Some{True{}}
    case Test.none{} Wd.none{} _:
      Some{True{}}
    case Test.is_nat{} Wd.nat{_} _:
      Some{True{}}
    case Test.zero{} Wd.nat{n} _:
      Some{Nat.is_eq(n, 0n)}
    case Test.top{} Wd.nat{n} _:
      Some{Bool.not(Nat.fits(32n, 1n+n))}
    case Test.is_word{} Wd.word{_, _} _:
      Some{True{}}
    case Test.empty{} Wd.word{n, _} _:
      Some{Nat.is_eq(n, 0n)}
    case Test.full{} Wd.word{n, _} _:
      Some{Nat.is_eq(n, 32n)}
    case Test.is_u32{} Wd.u32{_} _:
      Some{True{}}
    case Test.ptr{} Wd.ptr{_, _, _} _:
      Some{True{}}
    case Test.data{} w _:
      Some{Wd.is_data(w)}
    case Test.fwd{} Wd.fwd{_} _:
      Some{True{}}
    case Test.hdr{} Wd.hdr{_, _} _:
      Some{True{}}
    case _ _ _:
      Some{False{}}

def Name.true() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(84), Sd.Byte.from_u32(114), Sd.Byte.from_u32(117), Sd.Byte.from_u32(101)]

def Name.false() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(70), Sd.Byte.from_u32(97), Sd.Byte.from_u32(108), Sd.Byte.from_u32(115), Sd.Byte.from_u32(101)]

def Wd.bool(b: Bool) -> Wd:
  match b:
    case True{}:
      Wd.ctor{Name.true()}
    case False{}:
      Wd.ctor{Name.false()}

def Op.cons.if(is_true: Bool, is_false: Bool, n: Nat, w: Word(n)) -> Maybe<&2, Wd>:
  match is_true is_false:
    case True{} _:
      Some{Wd.word{1n+n, WCon{True{}, w}}}
    case False{} True{}:
      Some{Wd.word{1n+n, WCon{False{}, w}}}
    case False{} False{}:
      None{}

# the number of words of the cell of the kind t whose first word is x
def Op.size.of(t: Cell, x: Wd) -> Maybe<&2, Wd>:
  match t x:
    case Cell.ctor{_, n} _:
      Some{Wd.num{n}}
    case Cell.pair{_} _:
      Some{Wd.num{2n}}
    case Cell.con{} _:
      Some{Wd.num{2n}}
    case _ Wd.hdr{n, _}:
      Some{Wd.num{n}}
    case _ _:
      None{}

def Op.to_u32.if(ok: Bool, w: Word(32n)) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{Wd.u32{w}}
    case False{}:
      None{}

def Op.fit(ok: Bool, w: Wd) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{w}
    case False{}:
      None{}

# w, when 64 bits can hold it: an address is of 8 bytes for each word
def Wd.fit(+w: Wd) -> Maybe<&2, Wd>:
  match w:
    case Wd.nat{+n}:
      Op.fit(Nat.fits(32n, n), Wd.nat{n})
    case Wd.num{+n}:
      Op.fit(Nat.fits(32n, n), Wd.num{n})
    case Wd.adr{+n}:
      Op.fit(Nat.fits(30n, n), Wd.adr{n})
    case w0:
      Some{w0}

def Op.calc(o: Op, x: Wd, y: Wd) -> Maybe<&2, Wd>:
  match o x y:
    case Op.q1{} Wd.ptr{Cell.pair{_}, d, a} _:
      Some{Wd.ptr{Cell.pair{Bk.Quan.Q1{}}, d, a}}
    case Op.pred{} Wd.nat{1n+n} _:
      Some{Wd.nat{n}}
    case Op.succ{} Wd.nat{n} _:
      Some{Wd.nat{1n+n}}
    case Op.head{} Wd.word{1n+_, WCon{b, _}} _:
      Some{Wd.bool(b)}
    case Op.tail{} Wd.word{1n+n, WCon{_, w}} _:
      Some{Wd.word{n, w}}
    case Op.cons{} Wd.ctor{+k} Wd.word{n, w}:
      Op.cons.if(Sd.Name.is_eq(k, Name.true()), Sd.Name.is_eq(k, Name.false()), n, w)
    case Op.to_word{} Wd.u32{w} _:
      Some{Wd.word{32n, w}}
    case Op.to_u32{} Wd.word{+n, w} _:
      Op.to_u32.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, w))
    case Op.move{} Wd.ptr{t, d, _} Wd.adr{a}:
      Some{Wd.ptr{t, d, a}}
    case Op.adr{} Wd.ptr{_, _, a} _:
      Some{Wd.adr{a}}
    case Op.adr{} Wd.fwd{a} _:
      Some{Wd.adr{a}}
    case Op.fwd{} Wd.adr{a} _:
      Some{Wd.fwd{a}}
    case Op.size{} Wd.ptr{t, _, _} w:
      Op.size.of(t, w)
    case Op.add{} Wd.adr{a} Wd.num{n}:
      Some{Wd.adr{Nat.add(n, a)}}
    case Op.add{} Wd.num{a} Wd.num{n}:
      Some{Wd.num{Nat.add(n, a)}}
    case Op.sub{} Wd.adr{a} Wd.num{n}:
      Some{Wd.adr{Nat.sub(a, n)}}
    case Op.sub{} Wd.num{a} Wd.num{n}:
      Some{Wd.num{Nat.sub(a, n)}}
    case Op.span{} Wd.adr{a} Wd.adr{b}:
      Some{Wd.num{Nat.sub(b, a)}}
    case _ _ _:
      None{}

def Op.run(o: Op, x: Wd, y: Wd) -> Maybe<&2, Wd>:
  Maybe.bind(&2, Wd, Wd, Op.calc(o, x, y), w => Wd.fit(w))

# Runs
# ----

# the state of a run: the words of the memory, the registers (the register 0
# is the address of the next cell), the memory's pages and the most that it may
# have, the engine's next answers to grows, the input, and the output so far
type State is Data:
  State{m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, ok: List<&2, Bool>, inp: List<&2, Word(8n)>, out: List<&2, Word(8n)>}

type Res is Data:
  # the function's word
  Res.ret{w: Wd, s: State}
  # the run ends with no result
  Res.trap{}
  # no code of the compiler does this
  Res.wrong{}
  # it takes more steps
  Res.more{}

def Wds.get(ws: List<&2, Wd>, i: Nat) -> Maybe<&2, Wd>:
  match ws i:
    case Nil{} _:
      None{}
    case Con{w, _} 0n:
      Some{w}
    case Con{_, rest} 1n+p:
      Wds.get(rest, p)

def Wds.snoc(ws: List<&2, Wd>, w: Wd) -> List<&2, Wd>:
  match ws:
    case Nil{}:
      [w]
    case Con{x, rest}:
      Con{x, Wds.snoc(rest, w)}

def Wds.set(ws: List<&2, Wd>, i: Nat, w: Wd) -> List<&2, Wd>:
  match ws i:
    case Nil{} 0n:
      [w]
    case Nil{} 1n+p:
      Con{Wd.num{0n}, Wds.set(Nil{}, p, w)}
    case Con{_, rest} 0n:
      Con{w, rest}
    case Con{x, rest} 1n+p:
      Con{x, Wds.set(rest, p, w)}

# the word at an address; 0 where nothing was written
def Mem.get(m: List<&2, Wd>, i: Nat) -> Wd:
  Maybe.default(&2, Wd, Wds.get(m, i), Wd.num{0n})

# m with the words ws from the address a on
def Mem.put(ws: List<&2, Wd>, m: List<&2, Wd>, +a: Nat) -> List<&2, Wd>:
  match ws:
    case Nil{}:
      m
    case Con{w, rest}:
      Mem.put(rest, Wds.set(m, a, w), 1n+a)

# the words of a page
def Page.words() -> Nat:
  U32.to_nat(8192)

# a is the address of a word of a memory of so many pages
def Mem.has(+a: Nat, pages: Nat) -> Bool:
  Nat.is_lt(a, Nat.mul(pages, Page.words()))

def Mem.load.if(ok: Bool, m: List<&2, Wd>, a: Nat) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{Mem.get(m, a)}
    case False{}:
      None{}

def Mem.load(m: List<&2, Wd>, pages: Nat, w: Wd, i: Nat) -> Maybe<&2, Wd>:
  match w:
    case Wd.ptr{_, _, a}:
      +b = Nat.add(i, a)
      Mem.load.if(Mem.has(b, pages), m, b)
    case Wd.adr{a}:
      +b = Nat.add(i, a)
      Mem.load.if(Mem.has(b, pages), m, b)
    case _:
      None{}

def Exp.op.run(o: Op, x: Maybe<&2, Wd>, y: Maybe<&2, Wd>) -> Maybe<&2, Wd>:
  match x y:
    case Some{a} Some{b}:
      Op.run(o, a, b)
    case _ _:
      None{}

def Exp.test.run(o: Test, x: Maybe<&2, Wd>, y: Maybe<&2, Wd>) -> Maybe<&2, Bool>:
  match x y:
    case Some{a} Some{b}:
      Test.run(o, a, b)
    case _ _:
      None{}

def Exp.if.run(t: Maybe<&2, Bool>, a: Maybe<&2, Wd>, b: Maybe<&2, Wd>) -> Maybe<&2, Wd>:
  match t:
    case Some{True{}}:
      a
    case Some{False{}}:
      b
    case None{}:
      None{}

def Exp.load.run(m: List<&2, Wd>, pages: Nat, w: Maybe<&2, Wd>, i: Nat) -> Maybe<&2, Wd>:
  match w:
    case Some{x}:
      Mem.load(m, pages, x, i)
    case None{}:
      None{}

def Exp.in.run(inp: List<&2, Word(8n)>, i: Maybe<&2, Wd>) -> Maybe<&2, Wd>:
  match i:
    case Some{Wd.num{n}}:
      Maybe.map(&2, Word(8n), Wd, b => Wd.word{8n, b}, List.get(&2, Word(8n), inp, n))
    case _:
      None{}

# the word of e, with the locals ls
def Exp.run(e: Exp, +ls: List<&2, Wd>, +m: List<&2, Wd>, +gs: List<&2, Wd>, +pages: Nat, +inp: List<&2, Word(8n)>) -> Maybe<&2, Wd>:
  match e:
    case Exp.loc{i}:
      Wds.get(ls, i)
    case Exp.imm{w}:
      Some{w}
    case Exp.reg{i}:
      Wds.get(gs, i)
    case Exp.load{x, i}:
      Exp.load.run(m, pages, Exp.run(x, ls, m, gs, pages, inp), i)
    case Exp.op{o, x, y}:
      Exp.op.run(o, Exp.run(x, ls, m, gs, pages, inp), Exp.run(y, ls, m, gs, pages, inp))
    case Exp.if{o, x, y, a, b}:
      Exp.if.run(Exp.test.run(o, Exp.run(x, ls, m, gs, pages, inp), Exp.run(y, ls, m, gs, pages, inp)),
        Exp.run(a, ls, m, gs, pages, inp), Exp.run(b, ls, m, gs, pages, inp))
    case Exp.in{x}:
      Exp.in.run(inp, Exp.run(x, ls, m, gs, pages, inp))

def Wds.cons(w: Maybe<&2, Wd>, ws: Maybe<&2, List<&2, Wd>>) -> Maybe<&2, List<&2, Wd>>:
  match w ws:
    case Some{x} Some{xs}:
      Some{Con{x, xs}}
    case _ _:
      None{}

# the words of the expressions es
def Exp.runs(es: List<&2, Exp>, +ls: List<&2, Wd>, +m: List<&2, Wd>, +gs: List<&2, Wd>, +pages: Nat, +inp: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Wd>>:
  match es:
    case Nil{}:
      Some{Nil{}}
    case Con{e, rest}:
      Wds.cons(Exp.run(e, ls, m, gs, pages, inp), Exp.runs(rest, ls, m, gs, pages, inp))

def State.exp(s: State, e: Exp, ls: List<&2, Wd>) -> Maybe<&2, Wd>:
  match s:
    case State{m, gs, pages, _, _, inp, _}:
      Exp.run(e, ls, m, gs, pages, inp)

def State.exps(s: State, es: List<&2, Exp>, ls: List<&2, Wd>) -> Maybe<&2, List<&2, Wd>>:
  match s:
    case State{m, gs, pages, _, _, inp, _}:
      Exp.runs(es, ls, m, gs, pages, inp)

def State.test(+s: State, o: Test, x: Exp, y: Exp, +ls: List<&2, Wd>) -> Maybe<&2, Bool>:
  Exp.test.run(o, State.exp(s, x, ls), State.exp(s, y, ls))

# a word and the state after it
type Made is Data:
  Made{w: Wd, s: State}
  Made.wrong{}

def State.cell.if(ok: Bool, +t: Cell, +ws: List<&2, Wd>, +h: Nat, m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>, inp: List<&2, Word(8n)>, out: List<&2, Word(8n)>) -> Made:
  match ok:
    case True{}:
      Made{Wd.ptr{t, Cell.is_data(t, ws), h},
        State{Mem.put(ws, m, h), Con{Wd.adr{Nat.add(List.length(&2, Wd, ws), h)}, gs}, pages, max, oks, inp, out}}
    case False{}:
      Made.wrong{}

# a new cell of the words ws
def State.cell(s: State, t: Cell, +ws: List<&2, Wd>) -> Made:
  match s:
    case State{m, Con{Wd.adr{+h}, gs}, +pages, max, oks, inp, out}:
      State.cell.if(Nat.is_le(Nat.add(List.length(&2, Wd, ws), h), Nat.mul(pages, Page.words())), t, ws, h, m, gs, pages, max, oks, inp, out)
    case _:
      Made.wrong{}

def State.store.if(ok: Bool, a: Nat, w: Wd, m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>, inp: List<&2, Word(8n)>, out: List<&2, Word(8n)>) -> Maybe<&2, State>:
  match ok:
    case True{}:
      Some{State{Wds.set(m, a, w), gs, pages, max, oks, inp, out}}
    case False{}:
      None{}

# s with the word w at the address a
def State.store(s: State, +a: Nat, w: Wd) -> Maybe<&2, State>:
  match s:
    case State{m, gs, +pages, max, oks, inp, out}:
      State.store.if(Mem.has(a, pages), a, w, m, gs, pages, max, oks, inp, out)

def State.set(s: State, i: Nat, w: Wd) -> State:
  match s:
    case State{m, gs, pages, max, oks, inp, out}:
      State{m, Wds.set(gs, i, w), pages, max, oks, inp, out}

def State.out(s: State, b: Word(8n)) -> State:
  match s:
    case State{m, gs, pages, max, oks, inp, out}:
      State{m, gs, pages, max, oks, inp, List.append(&2, Word(8n), out, [b])}

def State.grow.ok(ok: Bool, n: Nat, m: List<&2, Wd>, gs: List<&2, Wd>, +pages: Nat, max: Nat, oks: List<&2, Bool>, inp: List<&2, Word(8n)>, out: List<&2, Word(8n)>) -> Made:
  match ok:
    case True{}:
      Made{Wd.num{pages}, State{m, gs, Nat.add(n, pages), max, oks, inp, out}}
    case False{}:
      Made{Wd.none{}, State{m, gs, pages, max, oks, inp, out}}

def State.grow.if(in: Bool, n: Nat, m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>, inp: List<&2, Word(8n)>, out: List<&2, Word(8n)>) -> Made:
  match in oks:
    case True{} Con{ok, rest}:
      State.grow.ok(ok, n, m, gs, pages, max, rest, inp, out)
    case True{} Nil{}:
      State.grow.ok(True{}, n, m, gs, pages, max, Nil{}, inp, out)
    case False{} oks0:
      Made{Wd.none{}, State{m, gs, pages, max, oks0, inp, out}}

# the memory of n pages more: the engine grants it within the limit
def State.grow(s: State, +n: Nat) -> Made:
  match s:
    case State{m, gs, +pages, +max, oks, inp, out}:
      State.grow.if(Nat.is_le(Nat.add(n, pages), max), n, m, gs, pages, max, oks, inp, out)

def Res.word(w: Maybe<&2, Wd>, f: Wd -> Res) -> Res:
  match w:
    case Some{x}:
      f(x)
    case None{}:
      Res.wrong{}

def Res.words(ws: Maybe<&2, List<&2, Wd>>, f: List<&2, Wd> -> Res) -> Res:
  match ws:
    case Some{xs}:
      f(xs)
    case None{}:
      Res.wrong{}

def Res.if(b: Maybe<&2, Bool>, f: Unit -> Res, g: Unit -> Res) -> Res:
  match b:
    case Some{True{}}:
      f(Unit{})
    case Some{False{}}:
      g(Unit{})
    case None{}:
      Res.wrong{}

def Res.made(r: Made, f: Wd -> State -> Res) -> Res:
  match r:
    case Made{w, s}:
      f(w, s)
    case Made.wrong{}:
      Res.wrong{}

def Res.state(s: Maybe<&2, State>, f: State -> Res) -> Res:
  match s:
    case Some{t}:
      f(t)
    case None{}:
      Res.wrong{}

# go on with the word that a function gave
def Res.then(r: Res, f: Wd -> State -> Res) -> Res:
  match r:
    case Res.ret{w, s}:
      f(w, s)
    case r0:
      r0

# the functions of a program
def Fn.is_eq(f: Fn, g: Fn) -> Bool:
  match f g:
    case Fn.def{k, i} Fn.def{h, j}:
      Sd.Name.is_eq(k, h) && Nat.is_eq(i, j)
    case Fn.rt{i} Fn.rt{j}:
      Nat.is_eq(i, j)
    case _ _:
      False{}

def Fun.find.if(hit: Bool, d: Fun, rest: Unit -> Maybe<&2, Fun>) -> Maybe<&2, Fun>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      rest(Unit{})

def Fun.is_at(d: Fun, f: Fn) -> Bool:
  match d:
    case Fun{g, _, _}:
      Fn.is_eq(g, f)

def Fun.find(fs: List<&2, Fun>, +f: Fn) -> Maybe<&2, Fun>:
  match fs:
    case Nil{}:
      None{}
    case Con{+d, rest}:
      Fun.find.if(Fun.is_at(d, f), d, u => Fun.find(rest, f))

def Fun.code.if(ok: Bool, c: Ins) -> Maybe<&2, Ins>:
  match ok:
    case True{}:
      Some{c}
    case False{}:
      None{}

# the code of the function f, when it takes n words
def Fun.code(d: Maybe<&2, Fun>, n: Nat) -> Maybe<&2, Ins>:
  match d:
    case Some{Fun{_, m, c}}:
      Fun.code.if(Nat.is_eq(m, n), c)
    case None{}:
      None{}

def Res.code(c: Maybe<&2, Ins>, f: Ins -> Res) -> Res:
  match c:
    case Some{x}:
      f(x)
    case None{}:
      Res.wrong{}

# the function that a word names
def Wd.fn(w: Wd) -> Maybe<&2, Fn>:
  match w:
    case Wd.hdr{_, f}:
      Some{f}
    case Wd.fun{_, f}:
      Some{f}
    case Wd.exp{f}:
      Some{f}
    case _:
      None{}

def Fun.named(fs: List<&2, Fun>, f: Maybe<&2, Fn>, n: Nat) -> Maybe<&2, Ins>:
  match f:
    case Some{g}:
      Fun.code(Fun.find(fs, g), n)
    case None{}:
      None{}

def Res.byte(w: Maybe<&2, Wd>, f: Word(8n) -> Res) -> Res:
  match w:
    case Some{Wd.word{8n, b}}:
      f(b)
    case _:
      Res.wrong{}

def Res.num(w: Maybe<&2, Wd>, f: Nat -> Res) -> Res:
  match w:
    case Some{Wd.num{n}}:
      f(n)
    case _:
      Res.wrong{}

def Wd.plus(w: Maybe<&2, Wd>, i: Nat) -> Maybe<&2, Nat>:
  match w:
    case Some{Wd.adr{a}}:
      Some{Nat.add(i, a)}
    case Some{Wd.ptr{_, _, a}}:
      Some{Nat.add(i, a)}
    case _:
      None{}

def Res.adr(a: Maybe<&2, Nat>, f: Nat -> Res) -> Res:
  match a:
    case Some{x}:
      f(x)
    case None{}:
      Res.wrong{}

def Res.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Wd>, f: Wd -> Res, g: Unit -> Res) -> Res:
  match b:
    case Some{True{}}:
      Res.word(w, f)
    case Some{False{}}:
      g(Unit{})
    case None{}:
      Res.wrong{}

# what the code c gives, with the locals ls, in a program fs. n bounds how
# deep its calls go, where a function that goes on with another one is deeper
def Ins.run(n: Nat, c: Ins, +ls: List<&2, Wd>, +s: State, +fs: List<&2, Fun>) -> Res:
  match n c:
    case +n0 Ins.let{e, d}:
      Res.word(State.exp(s, e, ls), w => Ins.run(n0, d, Wds.snoc(ls, w), s, fs))
    case +n0 Ins.if{o, x, y, h, m}:
      Res.if(State.test(s, o, x, y, ls), u => Ins.run(n0, h, ls, s, fs), u => Ins.run(n0, m, ls, s, fs))
    case +n0 Ins.cell{t, es, d}:
      Res.words(State.exps(s, es, ls), ws => Res.made(State.cell(s, t, ws), w => s2 => Ins.run(n0, d, Wds.snoc(ls, w), s2, fs)))
    case +n0 Ins.store{a, i, e, d}:
      Res.adr(Wd.plus(State.exp(s, a, ls), i), b => Res.word(State.exp(s, e, ls), w =>
        Res.state(State.store(s, b, w), s2 => Ins.run(n0, d, ls, s2, fs))))
    case +n0 Ins.set{i, e, d}:
      Res.word(State.exp(s, e, ls), w => Ins.run(n0, d, ls, State.set(s, i, w), fs))
    case +n0 Ins.out{e, d}:
      Res.byte(State.exp(s, e, ls), b => Ins.run(n0, d, ls, State.out(s, b), fs))
    case +n0 Ins.grow{e, d}:
      Res.num(State.exp(s, e, ls), k => Res.made(State.grow(s, k), w => s2 => Ins.run(n0, d, Wds.snoc(ls, w), s2, fs)))
    case 0n Ins.call{_, _, _}:
      Res.more{}
    case 1n+(+p) Ins.call{f, es, +d}:
      Res.words(State.exps(s, es, ls), +ws => Res.code(Fun.code(Fun.find(fs, Fn.rt{f}), List.length(&2, Wd, ws)), b =>
        Res.then(Ins.run(p, b, ws, s, fs), w => s2 => Ins.run(1n+p, d, Wds.snoc(ls, w), s2, fs))))
    case 0n Ins.fix{o, x, y, a, _, _, d}:
      Res.fix(State.test(s, o, x, y, ls), State.exp(s, a, ls), w => Ins.run(0n, d, Wds.snoc(ls, w), s, fs), u => Res.more{})
    case 1n+(+p) Ins.fix{o, x, y, a, f, es, +d}:
      Res.fix(State.test(s, o, x, y, ls), State.exp(s, a, ls), w => Ins.run(1n+p, d, Wds.snoc(ls, w), s, fs), u =>
        Res.words(State.exps(s, es, ls), +ws => Res.code(Fun.code(Fun.find(fs, Fn.rt{f}), List.length(&2, Wd, ws)), b =>
          Res.then(Ins.run(p, b, ws, s, fs), w => s2 => Ins.run(1n+p, d, Wds.snoc(ls, w), s2, fs)))))
    case 0n Ins.jump{_, _}:
      Res.more{}
    case 1n+p Ins.jump{f, es}:
      Res.words(State.exps(s, es, ls), +ws => Res.code(Fun.code(Fun.find(fs, f), List.length(&2, Wd, ws)), b => Ins.run(p, b, ws, s, fs)))
    case 0n Ins.goto{_, _}:
      Res.more{}
    case 1n+p Ins.goto{i, es}:
      Res.words(State.exps(s, es, ls), +ws => Res.word(State.exp(s, i, ls), x =>
        Res.code(Fun.named(fs, Wd.fn(x), List.length(&2, Wd, ws)), b => Ins.run(p, b, ws, s, fs))))
    case _ Ins.ret{e}:
      Res.word(State.exp(s, e, ls), w => Res.ret{w, s})
    case _ Ins.trap{}:
      Res.trap{}
