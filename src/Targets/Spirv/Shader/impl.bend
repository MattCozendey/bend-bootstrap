import Base

# Shaders
# =======
#
# A small language on words of 32 bits, and the SPIR-V module of a shader in it (README 3.2). A
# shader has variables, which are 0 at first, the four buffers of the contract
# (Targets/Spirv/Model/impl.bend), and one loop.

# x / y, x % y and the shifts are for the y that SPIR-V defines them for; a comparison gives 1
# when it holds, else 0
type Bin is Data:
  Bin.add{}
  Bin.sub{}
  Bin.mul{}
  Bin.div{}
  Bin.mod{}
  Bin.and{}
  Bin.or{}
  Bin.xor{}
  Bin.shl{}
  Bin.shr{}
  Bin.eq{}
  Bin.ne{}
  Bin.lt{}
  Bin.ge{}

type Exp is Data:
  Exp.k{x: U32}
  Exp.var{i: U32}
  # the word i of the buffer b
  Exp.at{b: U32, i: Exp}
  Exp.op{o: Bin, x: Exp, y: Exp}
  # how many bits are 1
  Exp.ones{x: Exp}
  # x when c is not 0, else y. It computes both
  Exp.pick{c: Exp, x: Exp, y: Exp}
  # the number of the lane in its dispatch
  Exp.lane{}

type Code is Data:
  Code.end{}
  Code.set{i: U32, e: Exp, c: Code}
  # put e in the word i of the buffer b
  Code.put{b: U32, i: Exp, e: Exp, c: Code}
  # a when t is not 0, else b; then c
  Code.if{t: Exp, a: Code, b: Code, c: Code}
  # of the cases cs, a chain of Code.case, the one with the number e, or none; then c
  Code.switch{e: Exp, cs: Code, c: Code}
  Code.case{a: Code, cs: Code}

# vars: how many variables; first a; then b as long as t is not 0; then c
type Shader is Data:
  Shader{vars: U32, a: Code, t: Exp, b: Code, c: Code}

# Constants
# ---------

def Ks.with(ks: List<&2, U32>, +x: U32) -> List<&2, U32>:
  match ks:
    case Nil{}:
      [x]
    case Con{+k, +rest}:
      Bool.pick(Unit -> List<&2, U32>, U32.is_eq(k, x), u => Con{k, rest}, u => Con{k, Ks.with(rest, x)})(Unit{})

def Exp.ks(e: Exp, ks: List<&2, U32>) -> List<&2, U32>:
  match e:
    case Exp.k{x}:
      Ks.with(ks, x)
    case Exp.at{_, i}:
      Exp.ks(i, ks)
    case Exp.op{_, x, y}:
      Exp.ks(y, Exp.ks(x, ks))
    case Exp.ones{x}:
      Exp.ks(x, ks)
    case Exp.pick{c, x, y}:
      Exp.ks(y, Exp.ks(x, Exp.ks(c, ks)))
    case _:
      ks

def Code.ks(c: Code, ks: List<&2, U32>) -> List<&2, U32>:
  match c:
    case Code.end{}:
      ks
    case Code.set{_, e, d}:
      Code.ks(d, Exp.ks(e, ks))
    case Code.put{_, i, e, d}:
      Code.ks(d, Exp.ks(e, Exp.ks(i, ks)))
    case Code.if{t, a, b, d}:
      Code.ks(d, Code.ks(b, Code.ks(a, Exp.ks(t, ks))))
    case Code.switch{e, cs, d}:
      Code.ks(d, Code.ks(cs, Exp.ks(e, ks)))
    case Code.case{a, cs}:
      Code.ks(cs, Code.ks(a, ks))

# Ids
# ---
#
# 1 void, 2 bool, 3 u32, 4 a vector of 3, 5 an array of words, 6 a buffer, 7 to 10 the pointers to
# 4, to 6, to a word of a buffer and to a variable, 11 the type of main, 12 the lane's number, 13
# main, 14 to 17 the buffers; then the constants, the variables, and the others as they come.

def Id.consts() -> U32:
  18

# the constants, and the id of the first variable
type Ids is Data:
  Ids{ks: List<&2, U32>, vars: U32}

def Ks.id(ks: List<&2, U32>, x: U32, +n: U32) -> U32:
  match ks x:
    case Nil{} _:
      n
    case Con{k, +rest} +y:
      Bool.pick(Unit -> U32, U32.is_eq(k, y), u => n, u => Ks.id(rest, y, U32.inc(n)))(Unit{})

def Ids.const(ids: Ids, x: U32) -> U32:
  match ids:
    case Ids{ks, _}:
      Ks.id(ks, x, Id.consts())

def Ids.var(ids: Ids, i: U32) -> U32:
  match ids:
    case Ids{_, v}:
      U32.add(v, i)

# Words
# -----

# the next id, and the words so far, the last one first
type Out is Data:
  Out{n: U32, ws: List<&2, U32>}

type Val is Data:
  Val{id: U32, o: Out}

def Val.then(v: Val, f: U32 -> Out -> Val) -> Val:
  match v:
    case Val{id, o}:
      f(id)(o)

def Val.out(v: Val, f: U32 -> Out -> Out) -> Out:
  match v:
    case Val{id, o}:
      f(id)(o)

def Words.push(xs: List<&2, U32>, ws: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ws
    case Con{x, rest}:
      Words.push(rest, Con{x, ws})

# the instruction op with these words
def Out.ins(o: Out, op: U32, +xs: List<&2, U32>) -> Out:
  match o:
    case Out{n, ws}:
      Out{n, Words.push(xs, Con{U32.or(U32.shln(U32.inc(U32.from_nat(List.length(&2, U32, xs))), 16n), op), ws})}

def Out.new(o: Out) -> Val:
  match o:
    case Out{+n, ws}:
      Val{n, Out{U32.inc(n), ws}}

# an instruction that gives a value of the type t
def Out.val(o: Out, op: U32, t: U32, xs: List<&2, U32>) -> Val:
  Val.then(Out.new(o), +r => o2 => Val{r, Out.ins(o2, op, Con{t, Con{r, xs}})})

# Code
# ----

def Bin.op(b: Bin) -> U32:
  match b:
    case Bin.add{}:
      128
    case Bin.sub{}:
      130
    case Bin.mul{}:
      132
    case Bin.div{}:
      134
    case Bin.mod{}:
      137
    case Bin.and{}:
      199
    case Bin.or{}:
      197
    case Bin.xor{}:
      198
    case Bin.shl{}:
      196
    case Bin.shr{}:
      194
    case Bin.eq{}:
      170
    case Bin.ne{}:
      171
    case Bin.lt{}:
      176
    case Bin.ge{}:
      174

def Bin.is_test(b: Bin) -> Bool:
  match b:
    case Bin.eq{}:
      True{}
    case Bin.ne{}:
      True{}
    case Bin.lt{}:
      True{}
    case Bin.ge{}:
      True{}
    case _:
      False{}

def Bin.put(is_test: Bool, op: U32, x: U32, y: U32, +ids: Ids, o: Out) -> Val:
  match is_test:
    case True{}:
      Val.then(Out.val(o, op, 2, [x, y]), b => o2 => Out.val(o2, 169, 3, [b, Ids.const(ids, 1), Ids.const(ids, 0)]))
    case False{}:
      Out.val(o, op, 3, [x, y])

# the place of the word i of the buffer b
def Place.put(b: U32, i: U32, ids: Ids, o: Out) -> Val:
  Out.val(o, 65, 9, [U32.add(14, b), Ids.const(ids, 0), i])

# whether the word x is not 0, as a Bool
def Test.put(x: U32, ids: Ids, o: Out) -> Val:
  Out.val(o, 171, 2, [x, Ids.const(ids, 0)])

def Exp.put(e: Exp, +ids: Ids, o: Out) -> Val:
  match e:
    case Exp.k{x}:
      Val{Ids.const(ids, x), o}
    case Exp.var{i}:
      Out.val(o, 61, 3, [Ids.var(ids, i)])
    case Exp.at{+b, i}:
      Val.then(Exp.put(i, ids, o), x => o2 => Val.then(Place.put(b, x, ids, o2), p => o3 => Out.val(o3, 61, 3, [p, 32])))
    case Exp.op{+b, x, +y}:
      Val.then(Exp.put(x, ids, o), +i => o2 => Val.then(Exp.put(y, ids, o2), j => o3 => Bin.put(Bin.is_test(b), Bin.op(b), i, j, ids, o3)))
    case Exp.ones{x}:
      Val.then(Exp.put(x, ids, o), i => o2 => Out.val(o2, 205, 3, [i]))
    case Exp.pick{c, +x, +y}:
      Val.then(Exp.put(c, ids, o), i => o2 => Val.then(Test.put(i, ids, o2), +t => o3 => Val.then(Exp.put(x, ids, o3), +j => o4 =>
        Val.then(Exp.put(y, ids, o4), k => o5 => Out.val(o5, 169, 3, [t, j, k])))))
    case Exp.lane{}:
      Val.then(Out.val(o, 61, 4, [12]), v => o2 => Out.val(o2, 81, 3, [v, 0]))

def Label.put(o: Out, id: U32) -> Out:
  Out.ins(o, 248, [id])

def Goto.put(o: Out, id: U32) -> Out:
  Out.ins(o, 249, [id])

def Cases.count(cs: Code) -> U32:
  match cs:
    case Code.case{_, rest}:
      U32.inc(Cases.count(rest))
    case _:
      0

# the words of a switch for the cases, whose labels are m + 1 and so on
def Cases.words(cs: Code, +i: U32, +m: U32) -> List<&2, U32>:
  match cs:
    case Code.case{_, rest}:
      Con{i, Con{U32.add(m, U32.inc(i)), Cases.words(rest, U32.inc(i), m)}}
    case _:
      Nil{}

def Out.skip(o: Out, k: U32) -> Out:
  match o:
    case Out{n, ws}:
      Out{U32.add(n, k), ws}

# go on with the block a, or b, and then with c, by the word t; the labels are m, m + 1 and m + 2
def If.put(+m: U32, t: U32, ids: Ids, o: Out) -> Out:
  Val.out(Test.put(t, ids, Out.skip(o, 2)), b => o2 => Label.put(Out.ins(Out.ins(o2, 247, [m, 0]), 250, [b, U32.add(m, 1), U32.add(m, 2)]), U32.add(m, 1)))

# i: the label of the next case less 1, and m: where the cases end
def Code.out(c: Code, +ids: Ids, +m: U32, +i: U32, o: Out) -> Out:
  match c:
    case Code.end{}:
      o
    case Code.set{+v, e, +d}:
      Code.out(d, ids, m, i, Val.out(Exp.put(e, ids, o), x => o2 => Out.ins(o2, 62, [Ids.var(ids, v), x])))
    case Code.put{+b, at, +e, +d}:
      Code.out(d, ids, m, i, Val.out(Exp.put(at, ids, o), +x => o2 => Val.out(Exp.put(e, ids, o2), +y => o3 =>
        Val.out(Place.put(b, x, ids, o3), p => o4 => Out.ins(o4, 62, [p, y, 32])))))
    case Code.if{t, +a, +b, +d}:
      Val.out(Exp.put(t, ids, o), x => o2 => Val.out(Out.new(o2), +l => o3 =>
        Code.out(d, ids, m, i, Label.put(Goto.put(Code.out(b, ids, m, i, Label.put(Goto.put(Code.out(a, ids, m, i, If.put(l, x, ids, o3)), l), U32.add(l, 2))), l), l))))
    case Code.switch{e, +cs, +d}:
      Val.out(Exp.put(e, ids, o), +x => o2 => Val.out(Out.new(o2), +l => o3 =>
        Code.out(d, ids, m, i, Label.put(Code.out(cs, ids, l, l, Out.ins(Out.ins(Out.skip(o3, Cases.count(cs)), 247, [l, 0]), 251, Con{x, Con{l, Cases.words(cs, 0, l)}})), l))))
    case Code.case{a, cs}:
      Code.out(cs, ids, m, U32.inc(i), Goto.put(Code.out(a, ids, m, i, Label.put(o, U32.inc(i))), m))

# Modules
# -------

def Consts.put(ks: List<&2, U32>, +id: U32, o: Out) -> Out:
  match ks:
    case Nil{}:
      o
    case Con{k, rest}:
      Consts.put(rest, U32.inc(id), Out.ins(o, 43, [3, id, k]))

def Vars.put(n: Nat, +id: U32, o: Out) -> Out:
  match n:
    case 0n:
      o
    case 1n+p:
      Vars.put(p, U32.inc(id), Out.ins(o, 59, [10, id, 7]))

def Vars.clear(n: Nat, +id: U32, +zero: U32, o: Out) -> Out:
  match n:
    case 0n:
      o
    case 1n+p:
      Vars.clear(p, U32.inc(id), zero, Out.ins(o, 62, [id, zero]))

# the capabilities Shader and VulkanMemoryModel, main with wg lanes in a group, the places of the
# buffers, and the types
def Head.start(o: Out) -> Out:
  Out.ins(Out.ins(Out.ins(o, 17, [1]), 17, [5345]), 14, [0, 3])

def Head.types(o: Out) -> Out:
  +o3 = Out.ins(Out.ins(Out.ins(Out.ins(o, 71, [12, 11, 28]), 71, [5, 6, 4]), 71, [6, 2]), 72, [6, 0, 35, 0])
  +o4 = Out.ins(Out.ins(Out.ins(Out.ins(o3, 71, [14, 34, 0]), 71, [14, 33, 0]), 71, [15, 34, 0]), 71, [15, 33, 1])
  +o5 = Out.ins(Out.ins(Out.ins(Out.ins(o4, 71, [16, 34, 0]), 71, [16, 33, 2]), 71, [17, 34, 0]), 71, [17, 33, 3])
  +o6 = Out.ins(Out.ins(Out.ins(Out.ins(Out.ins(Out.ins(o5, 19, [1]), 20, [2]), 21, [3, 32, 0]), 23, [4, 3, 3]), 29, [5, 3]), 30, [6, 5])
  Out.ins(Out.ins(Out.ins(Out.ins(Out.ins(o6, 32, [7, 1, 4]), 32, [8, 12, 6]), 32, [9, 12, 3]), 32, [10, 7, 3]), 33, [11, 1])

def Head.put.group(wg: U32, o: Out) -> Out:
  Head.types(Out.ins(Out.ins(Head.start(o), 15, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17]), 16, [13, 17, wg, 1, 1]))

def Head.put(o: Out) -> Out:
  Head.put.group(1, o)

def Globals.put(o: Out) -> Out:
  Out.ins(Out.ins(Out.ins(Out.ins(Out.ins(o, 59, [7, 12, 1]), 59, [8, 14, 12]), 59, [8, 15, 12]), 59, [8, 16, 12]), 59, [8, 17, 12])

# the loop, whose labels are h: its start, h + 1: b, h + 2: where it goes on, h + 3: its end
def Loop.put(+h: U32, t: Exp, b: Code, c: Code, +ids: Ids, o: Out) -> Out:
  +o1 = Val.out(Exp.put(t, ids, Label.put(Goto.put(Out.skip(o, 3), h), h)), x => o2 => Val.out(Test.put(x, ids, o2), y => o3 =>
    Out.ins(Out.ins(o3, 246, [U32.add(h, 3), U32.add(h, 2), 0]), 250, [y, U32.add(h, 1), U32.add(h, 3)])))
  +o2 = Goto.put(Label.put(Goto.put(Code.out(b, ids, 0, 0, Label.put(o1, U32.add(h, 1))), U32.add(h, 2)), U32.add(h, 2)), h)
  Out.ins(Out.ins(Code.out(c, ids, 0, 0, Label.put(o2, U32.add(h, 3))), 253, Nil{}), 56, Nil{})

def Main.start(n: U32, +ids: Ids, o: Out) -> Out:
  Val.out(Out.new(Out.ins(o, 54, [1, 13, 0, 11])), l => o1 =>
    Vars.put(U32.to_nat(n), Ids.var(ids, 0), Label.put(o1, l)))

def Main.body(a: Code, t: Exp, b: Code, c: Code, +ids: Ids, o: Out) -> Out:
  Val.out(Out.new(Code.out(a, ids, 0, 0, o)), h => o2 => Loop.put(h, t, b, c, ids, o2))

def Main.put(+n: U32, a: Code, t: Exp, b: Code, c: Code, +ids: Ids, o: Out) -> Out:
  Val.out(Out.new(Out.ins(o, 54, [1, 13, 0, 11])), l => o1 => Val.out(Out.new(
    Code.out(a, ids, 0, 0, Vars.clear(U32.to_nat(n), Ids.var(ids, 0), Ids.const(ids, 0), Vars.put(U32.to_nat(n), Ids.var(ids, 0), Label.put(o1, l))))),
    h => o2 => Loop.put(h, t, b, c, ids, o2)))

def Out.words(o: Out) -> List<&2, U32>:
  match o:
    case Out{n, ws}:
      Con{119734787, Con{66816, Con{0, Con{n, Con{0, List.reverse(&2, U32, ws)}}}}}

def Shader.put.group(+wg: U32, +n: U32, a: Code, t: Exp, b: Code, c: Code, +ks: List<&2, U32>) -> List<&2, U32>:
  +vars = U32.add(Id.consts(), U32.from_nat(List.length(&2, U32, ks)))
  Out.words(Main.put(n, a, t, b, c, Ids{ks, vars}, Globals.put(Consts.put(ks, Id.consts(), Head.put.group(wg, Out{U32.add(vars, n), Nil{}})))))

def Shader.put(+n: U32, a: Code, t: Exp, b: Code, c: Code, +ks: List<&2, U32>) -> List<&2, U32>:
  Shader.put.group(1, n, a, t, b, c, ks)

# the module of a shader with wg lanes per workgroup
def Shader.words.group(wg: U32, s: Shader) -> List<&2, U32>:
  match s:
    case Shader{n, +a, +t, +b, +c}:
      Shader.put.group(wg, n, a, t, b, c, Code.ks(c, Code.ks(b, Exp.ks(t, Code.ks(a, [0, 1])))))

# the module of a shader
def Shader.words(s: Shader) -> List<&2, U32>:
  Shader.words.group(1, s)

# A dispatch with one lane per workgroup. Variables n and n+1 start
# with NumWorkgroups.x and the length in words of the control buffer.
# Both may change between dispatches.
def Dispatch.head(+id: U32, o: Out) -> Out:
  +e = Out.ins(Head.start(o), 15, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17, id])
  Head.types(Out.ins(Out.ins(e, 16, [13, 17, 1, 1, 1]), 71, [id, 11, 24]))

def Dispatch.start(+n: U32, +ids: Ids, id: U32, o: Out) -> Out:
  +first = Main.start(U32.add(n, 2), ids, o)
  +init = Vars.clear(U32.to_nat(n), Ids.var(ids, 0), Ids.const(ids, 0), first)
  +size = Val.out(Out.val(init, 68, 3, [14, 0]), x => p => Out.ins(p, 62, [Ids.var(ids, U32.inc(n)), x]))
  Val.out(Out.val(size, 61, 4, [id]), v => p =>
    Val.out(Out.val(p, 81, 3, [v, 0]), x => q => Out.ins(q, 62, [Ids.var(ids, n), x])))

def Dispatch.put(+n: U32, a: Code, t: Exp, b: Code, c: Code, +ks: List<&2, U32>) -> List<&2, U32>:
  +vars = U32.add(Id.consts(), U32.from_nat(List.length(&2, U32, ks)))
  +ids : Ids = Ids{ks, vars}
  +id = U32.add(U32.add(vars, n), 2)
  +head = Dispatch.head(id, Out{U32.inc(id), Nil{}})
  +globals = Out.ins(Globals.put(Consts.put(ks, Id.consts(), head)), 59, [7, id, 1])
  Out.words(Main.body(a, t, b, c, ids, Dispatch.start(n, ids, id, globals)))

def Dispatch.words(s: Shader) -> List<&2, U32>:
  match s:
    case Shader{n, +a, +t, +b, +c}:
      Dispatch.put(n, a, t, b, c, Code.ks(c, Code.ks(b, Exp.ks(t, Code.ks(a, [0, 1])))))
