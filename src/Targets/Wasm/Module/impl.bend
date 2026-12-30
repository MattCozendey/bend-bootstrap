import Base
import ../tuning.bend as Tune
import ../shared/bytes.bend as By
import ../../../Compiler/Native/impl.bend as Nt
import ../Emit/impl.bend as Em
import ../../../Compiler/Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob

# Module
# ======
#
# The layout of a module: the sections around the functions that the linker gives. A
# list of bytes grows at its front, so all is written from the last byte on.

# Exports
# -------

# what the host calls: they call the functions of the runtime with 64-bit words
def Export.alloc() -> Em.Body:
  Em.Body{0, None{}, Em.Put.get(0, Em.Put.extend(Con{Em.Instr.call{U32.from_nat(Rt.Rt.alloc())}, Em.Put.wrap(Nil{})}))}

def Export.run() -> Em.Body:
  Em.Body{1, None{}, Em.Put.get(0, Em.Put.extend(Em.Put.get(1, Em.Put.extend(Con{Em.Instr.call{U32.from_nat(Rt.Rt.run())}, Em.Put.wrap(Nil{})}))))}

# The registers are not in the memory, and a host cannot see them. So these two put the n
# registers from the register i on into the words from the address in the local 0 on, and
# take them back from there. A host that keeps the memory of an instance after a save can
# go on in a new instance of the same module: it gives it this memory and calls load
def Regs.save(n: Nat, +i: Nat, ps: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  match n:
    case 0n:
      ps
    case 1n+p:
      Em.Put.get(0, Con{Em.Instr.reg{U32.from_nat(i)}, Con{Em.Instr.store{Em.Eight(i)}, Regs.save(p, 1n+i, ps)}})

def Regs.load(n: Nat, +i: Nat, ps: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  match n:
    case 0n:
      ps
    case 1n+p:
      Em.Put.get(0, Con{Em.Instr.load{Em.Eight(i)}, Con{Em.Instr.reg_set{U32.from_nat(i)}, Regs.load(p, 1n+i, ps)}})

# both give the address
def Export.save() -> Em.Body:
  Em.Body{0, None{}, Regs.save(8n, 0n, Em.Put.get(0, Nil{}))}

def Export.load() -> Em.Body:
  Em.Body{0, None{}, Regs.load(8n, 0n, Em.Put.get(0, Nil{}))}

# Sections
# --------

def Bytes.size(c: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), c)

# the section of the number id with the content c, then r
def Section(id: U32, +c: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(id, By.Uleb.nat(Bytes.size(c), List.append(&2, Word(8n), c, r)))

# n times the byte b, then r
def Puts.times(n: Nat, +b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      By.Put(b, Puts.times(p, b, r))

# the types of the functions that take i words, and up to n - 1 more
def Types.words(n: Nat, +i: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      By.Put(96, By.Uleb.nat(i, Puts.times(i, 126, By.Puts([1, 126], Types.words(p, 1n+i, r)))))

# the types: those of alloc and run, then one for each number of words (Emit);
# top: the last one
def Types.content(+top: Nat) -> List<&2, Word(8n)>:
  By.Uleb.nat(1n+top, By.Puts([96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127], Types.words(Nat.sub(top, 1n), 0n, Nil{})))

# registers that start at the addresses as, then r
def Globals(as: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match as:
    case Nil{}:
      r
    case Con{a, rest}:
      By.Puts([126, 1, 66], By.Sleb(0, U32.shln(a, 3n), By.Put(11, Globals(rest, r))))

# where the registers (Native) start in the memory y, in the order of their numbers,
# but for the last one, next, which starts as the empty list
def Regs.start(y: Rt.Layout) -> List<&2, U32>:
  match y:
    case Rt.Layout{+start, nursery, spare, +slack, pages, _, _, _}:
      +old = U32.add(start, nursery)
      [start, U32.sub(old, spare), old, U32.add(slack, old), old, U32.add(slack, old), U32.mul(pages, U32.from_nat(Nt.Page.words()))]

def Globals.content(+as: List<&2, U32>) -> List<&2, Word(8n)>:
  By.Uleb.nat(1n+List.length(&2, U32, as), Globals(as, By.Puts([126, 1, 66], By.Sleb(Em.Hi(Em.Kind.nil(), 0), 0, By.Put(11, Nil{})))))

# the memory, and the functions alloc, run, save and load, the last two right after run;
# then the memory of arrays
def Exports.content(alloc: Nat, +run: Nat) -> List<&2, Word(8n)>:
  By.Puts([6, 6, 109, 101, 109, 111, 114, 121, 2, 0, 5, 97, 108, 108, 111, 99, 0], By.Uleb.nat(alloc,
    By.Puts([3, 114, 117, 110, 0], By.Uleb.nat(run,
      By.Puts([4, 115, 97, 118, 101, 0], By.Uleb.nat(1n+run,
        By.Puts([4, 108, 111, 97, 100, 0], By.Uleb.nat(2n+run, By.Puts([4, 102, 108, 97, 116, 2, 1], Nil{})))))))))

# the numbers below n, then r
def Counts(n: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+(+p):
      Counts(p, By.Uleb.nat(p, r))

# Pieces
# ------
#
# A module is these pieces, one after the other, with lists between them that only the
# linker knows. So a server can send only the pieces that an edit changes.

# all up to the types of the n functions, which take tz bytes. top: the largest type
def Module.start(top: Nat, +n: Nat, tz: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([0, 97, 115, 109, 1, 0, 0, 0],
    Section(1, Types.content(top),
    By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), tz), By.Uleb.nat(n, r)))))

# the table, the memory, the registers and the exports, then all that comes before the
# entries of the table, which take z bytes. alloc and run: the numbers of the exports
def Module.table(+n: Nat, alloc: Nat, run: Nat, z: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})),
    Section(5, By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))),
    Section(6, Globals.content(Regs.start(Tune.layout())),
    Section(7, Exports.content(alloc, run),
    By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), z)), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, r))))))))

# the same with the entries: the function i at the place i
def Module.tables(+n: Nat, alloc: Nat, run: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +es = Counts(n, Nil{})
  Module.table(n, alloc, run, Bytes.size(es), List.append(&2, Word(8n), es, r))

# what comes before the functions, which take size bytes, each one with its size
def Module.code(+n: Nat, size: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), size), By.Uleb.nat(n, r)))

# what comes before the names of the functions in the custom section "name", which
# engines and their tools read (WASM spec, appendix 7.4.1). The names are: how many
# functions have one, then for each of these its number and its name. They take z bytes
def Names.head(+z: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(0, By.Uleb.nat(Nat.add(6n, Nat.add(Ob.Uleb.size(z), z)), By.Puts([4, 110, 97, 109, 101, 1], By.Uleb.nat(z, r))))

# Modules
# -------

def Names.section(+ns: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Names.head(Bytes.size(ns), ns)

# the module of n functions. ts: the type of each one; code: the functions, then the
# sections after them
def Module.bytes(top: Nat, +n: Nat, +ts: List<&2, Word(8n)>, alloc: Nat, run: Nat, size: Nat, code: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Module.start(top, n, Bytes.size(ts), List.append(&2, Word(8n), ts, Module.tables(n, alloc, run, Module.code(n, size, code))))
