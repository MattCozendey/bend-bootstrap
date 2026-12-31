import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Code/impl.bend as Cd
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Flow/spec.bend as Fs
import ../label.bend as Lb

# Names
# =====
#
# Two targets that run one program give its labels and functions numbers of their own. What
# goes from one to the other has the numbers here, which come from the program alone.

def Name() -> Data:
  List<&2, Word(8n)>

def Keys() -> Data:
  Nm.Trie<Unit>

def Keys.add(+k: Name(), s: Keys()) -> Keys():
  Nm.Trie.set(Unit, k, Some{Unit{}}, s)

def Keys.all(ks: List<&2, Name()>, s: Keys()) -> Keys():
  match ks:
    case Nil{}:
      s
    case Con{k, rest}:
      Keys.all(rest, Keys.add(k, s))

# the names of s, before r
def Keys.names(s: Keys(), r: List<&2, Name()>) -> List<&2, Name()>:
  match s:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, Some{_}, lo, hi}:
      Con{k, Keys.names(lo, Keys.names(hi, r))}
    case Nm.Trie.node{_, _, None{}, lo, hi}:
      Keys.names(lo, Keys.names(hi, r))

# Labels
# ------

def Val.labels(v: Fl.Val, s: Keys()) -> Keys():
  match v:
    case Fl.Val.lab{k}:
      Keys.add(k, s)
    case Fl.Val.odd{k}:
      Keys.add(k, s)
    case Fl.Val.ctor{k, vs}:
      Val.labels(vs, Keys.add(k, s))
    case Fl.Val.tup{_, a, b}:
      Val.labels(b, Val.labels(a, s))
    case Fl.Val.con{a, b}:
      Val.labels(b, Val.labels(a, s))
    case Fl.Val.fun{_, vs}:
      Val.labels(vs, s)
    case Fl.Val.exp{_, vs}:
      Val.labels(vs, s)
    case _:
      s

def Atom.labels(a: Fl.Atom, s: Keys()) -> Keys():
  match a:
    case Fl.Atom.imm{v}:
      Val.labels(v, s)
    case Fl.Atom.loc{_}:
      s

def Atoms.labels(as: List<&2, Fl.Atom>, s: Keys()) -> Keys():
  match as:
    case Nil{}:
      s
    case Con{a, rest}:
      Atoms.labels(rest, Atom.labels(a, s))

def Op.labels(o: Fl.Op, s: Keys()) -> Keys():
  match o:
    case Fl.Op.tup{_, a, b}:
      Atoms.labels([a, b], s)
    case Fl.Op.con{a, b}:
      Atoms.labels([a, b], s)
    case Fl.Op.ctor{k, as}:
      Atoms.labels(as, Keys.add(k, s))
    case Fl.Op.fun{_, as}:
      Atoms.labels(as, s)
    case Fl.Op.exp{_, as}:
      Atoms.labels(as, s)
    case Fl.Op.prim{_, a, b}:
      Atoms.labels([a, b], s)
    case Fl.Op.pick{_, a, b, x, y}:
      Atoms.labels([a, b, x, y], s)
    case Fl.Op.whole{x}:
      Atom.labels(x, s)

def Code.labels(c: Fl.Code, s: Keys()) -> Keys():
  match c:
    case Fl.Code.op{o, d}:
      Code.labels(d, Op.labels(o, s))
    case Fl.Code.push{_, as, d}:
      Code.labels(d, Atoms.labels(as, s))
    case Fl.Code.open{a, d}:
      Code.labels(d, Atom.labels(a, s))
    case Fl.Code.split{_, a, d}:
      Code.labels(d, Atom.labels(a, s))
    case Fl.Code.unpair{a, d}:
      Code.labels(d, Atom.labels(a, s))
    case Fl.Code.pair{_, a, d}:
      Code.labels(d, Atom.labels(a, s))
    case Fl.Code.data{a, d}:
      Code.labels(d, Atom.labels(a, s))
    case Fl.Code.rfl{a, d}:
      Code.labels(d, Atom.labels(a, s))
    case Fl.Code.norm{a, d}:
      Code.labels(d, Atom.labels(a, s))
    case Fl.Code.mat{a, k, h, m}:
      Code.labels(m, Code.labels(h, Atom.labels(a, Keys.add(k, s))))
    case Fl.Code.arm{a, k, _, h, o, m}:
      Code.labels(m, Code.labels(o, Code.labels(h, Atom.labels(a, Keys.add(k, s)))))
    case Fl.Code.more{a, h, m}:
      Code.labels(m, Code.labels(h, Atom.labels(a, s)))
    case Fl.Code.num{_, a, h, m}:
      Code.labels(m, Code.labels(h, Atom.labels(a, s)))
    case Fl.Code.test{_, a, b, h, m}:
      Code.labels(m, Code.labels(h, Atoms.labels([a, b], s)))
    case Fl.Code.len{a, h, m}:
      Code.labels(m, Code.labels(h, Atom.labels(a, s)))
    case Fl.Code.at{a, n, i, h, m}:
      Code.labels(m, Code.labels(h, Atoms.labels([a, n, i], s)))
    case Fl.Code.put{a, n, i, x, h, m}:
      Code.labels(m, Code.labels(h, Atoms.labels([a, n, i, x], s)))
    case Fl.Code.ret{a}:
      Atom.labels(a, s)
    case Fl.Code.eval{a}:
      Atom.labels(a, s)
    case Fl.Code.app{_, f, x}:
      Atoms.labels([f, x], s)
    case Fl.Code.apply{_, f, p}:
      Atoms.labels([f, p], s)
    case Fl.Code.jump{_, as}:
      Atoms.labels(as, s)
    case Fl.Code.min{a, b}:
      Atoms.labels([a, b], s)
    case Fl.Code.stuck{}:
      s

# those that a program can have besides the ones of its blocks: from an input, from numbers,
# from arrays and from pairs. The last two are the quantities that Code.unpair binds
def Labels.known() -> List<&2, Name()>:
  [Nt.Name.bool(False{}), Nt.Name.bool(True{}), Pg.Program.name.nil(), Pg.Program.name.con(), Pg.Program.name.unit(),
    Nt.Name.zero(), Nt.Name.succ(), Nt.Name.u32(), Pg.Program.name.wnil(), Pg.Program.name.wcon(),
    Fl.Name.leaf(), Fl.Name.node(), Nt.Name.tuple(), Nt.Name.lt(), Nt.Name.eq(), Nt.Name.gt(),
    Cd.Name.quan(False{}), Cd.Name.quan(True{})]

# Frames
# ------
#
# Only a frame is ever named by its function: a call goes over as the frame that waits for it.

def Side.byte(s: Nt.Side) -> U32:
  match s:
    case Nt.Side.call{}:
      1
    case Nt.Side.value{}:
      2
    case Nt.Side.tree{}:
      3

# the four bytes of x, before k
def Number.name(+x: U32, k: Name()) -> Name():
  Con{Sd.Byte.from_u32(x), Con{Sd.Byte.from_u32(U32.shrn(x, 8n)), Con{Sd.Byte.from_u32(U32.shrn(x, 16n)), Con{Sd.Byte.from_u32(U32.shrn(x, 24n)), k}}}}

# the name of the function f: its side, its number and its def
def Fn.name(f: Nt.Fn) -> Name():
  match f:
    case Nt.Fn.rt{u}:
      Con{Sd.Byte.from_u32(0), Number.name(U32.from_nat(u), Nil{})}
    case Nt.Fn.def{s, k, u}:
      Con{Sd.Byte.from_u32(Side.byte(s)), Number.name(U32.from_nat(u), k)}

# The numbers
# -----------

type Names is Data:
  Names{labels: Lb.Labels, frames: Lb.Labels, ks: List<&2, Name()>, fs: List<&2, Nt.Fn>}

type Seen is Data:
  Seen{labels: Keys(), frames: Keys(), fs: List<&2, Nt.Fn>}

def Seen.block(b: Fl.Block, n: Seen) -> Seen:
  match b n:
    case Fl.Block{+f, Fl.Way.frame{}, _, c} Seen{ls, gs, fs}:
      Seen{Code.labels(c, ls), Keys.add(Fn.name(f), gs), Con{f, fs}}
    case Fl.Block{_, _, _, c} Seen{ls, gs, fs}:
      Seen{Code.labels(c, ls), gs, fs}

def Seen.blocks(bs: List<&2, Fl.Block>, n: Seen) -> Seen:
  match bs:
    case Nil{}:
      n
    case Con{b, rest}:
      Seen.blocks(rest, Seen.block(b, n))

def Names.of(n: Seen) -> Names:
  match n:
    case Seen{+ls, gs, fs}:
      Names{Lb.Labels.more(Unit, ls, Lb.Labels.none()), Lb.Labels.more(Unit, gs, Lb.Labels.none()), Keys.names(ls, Nil{}), fs}

def Prog.names(p: Fs.Prog) -> Names:
  Names.of(Seen.blocks(Fs.Prog.blocks(p), Seen{Keys.all(Labels.known(), Nm.Trie.empty{}), Nm.Trie.empty{}, Nil{}}))

# whether all numbers differ: from 2^23 labels on whose hash another one has, two get one number
def Labels.are_few(ls: Lb.Labels) -> Bool:
  Nat.is_lt(List.length(&2, Name(), Lb.Labels.others(ls)), U32.to_nat(8388608))

# whether a name can say the number of f: it has 32 bits there (Number.name)
def Fn.is_small(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.rt{u}:
      Nat.is_le(u, U32.to_nat(4294967295))
    case Nt.Fn.def{_, _, u}:
      Nat.is_le(u, U32.to_nat(4294967295))

def Fns.are_small(fs: List<&2, Nt.Fn>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Fn.is_small(f) && Fns.are_small(rest)

# whether no two labels, and no two frames, have one number
def Names.are_few(ns: Names) -> Bool:
  match ns:
    case Names{ls, gs, _, fs}:
      Labels.are_few(ls) && (Labels.are_few(gs) && Fns.are_small(fs))

def Number.of(+k: Name(), ls: Lb.Labels) -> U32:
  Lb.Label.number(Nm.Name.hash(k), k, ls)

# from 2^22 on, and below 2^24
def Names.label(ns: Names, k: Name()) -> U32:
  match ns:
    case Names{ls, _, _, _}:
      Number.of(k, ls)

def Names.frame(ns: Names, f: Nt.Fn) -> U32:
  match ns:
    case Names{_, gs, _, _}:
      Number.of(Fn.name(f), gs)
