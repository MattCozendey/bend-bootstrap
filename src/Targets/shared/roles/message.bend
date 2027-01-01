import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ./codec.bend as Cd

# Messages
# ========
#
# What a role says at the end of a step (Pair/role.bend), as fields: its last word, its notes, and
# after them the entries.

def Fields() -> Data:
  List<&2, Nt.Exp>

# The last word
# -------------

def Last.go() -> Fields():
  [Cd.Exp.u32(7)]

# the request is the first entry
def Last.ask() -> Fields():
  [Cd.Exp.u32(0)]

# until one of the tickets ts has an answer; with none, until any open one has
def Last.wait(+ts: Fields()) -> Fields():
  Con{Cd.Exp.u32(3), Con{Cd.Exp.u32(U32.from_nat(List.length(&2, Nt.Exp, ts))), ts}}

# Notes
# -----

def Note.fork(t: Nt.Exp, at: Nt.Exp) -> Fields():
  [Cd.Exp.u32(2), t, at]

# an offer that is a part of the call parent, in a helper
def Note.part(parent: Nt.Exp, t: Nt.Exp, at: Nt.Exp) -> Fields():
  [Cd.Exp.u32(9), t, at, parent]

def Note.ready(t: Nt.Exp, at: Nt.Exp) -> Fields():
  [Cd.Exp.u32(4), t, at]

def Note.none(t: Nt.Exp) -> Fields():
  [Cd.Exp.u32(5), t]

def Note.drop(t: Nt.Exp) -> Fields():
  [Cd.Exp.u32(6), t]

# Entries
# -------
#
# a: the address of the bytes, and n: how many

# the block with the key k and the children ks
def Entry.block(a: Nt.Exp, n: Nt.Exp, +k: Nt.Exp, +ks: Fields()) -> Fields():
  +m = Cd.Exp.u32(U32.from_nat(List.length(&2, Nt.Exp, ks)))
  Con{a, Con{n, Con{Cd.Fields.size(Con{k, Con{m, ks}}), Con{k, Con{m, ks}}}}}

def Entry.retire(k: Nt.Exp) -> Fields():
  Entry.block(Cd.Exp.u32(0), Cd.Exp.u32(0), k, Nil{})

def Entry.request(a: Nt.Exp, n: Nt.Exp) -> Fields():
  [a, n, Cd.Exp.u32(0)]

# Bytes
# -----

# put the message with the head and the entries from the place x of p on, where n locals are
# bound; c: the code after it, for the place after it and the number of locals
def Tell.put(+head: Fields(), entries: Fields(), b: Nat, p: Nt.Exp, x: Nt.Exp, n: Nat, c: Nt.Exp -> Nat -> Nt.Ins) -> Nt.Ins:
  Cd.Fields.put(Con{Cd.Fields.size(head), List.append(&2, Nt.Exp, head, entries)}, b, p, x, n, c)

def Code.tell(b: Nat) -> Nat:
  b

def Code.size(b: Nat) -> Nat:
  Nat.add(1n, b)

def Code.fields(b: Nat) -> Nat:
  Nat.add(2n, b)

# how many functions there are
def Code.count() -> Nat:
  3n

# a, n, s: s and how many bytes the n fields at a have
def Fun.size(+b: Nat) -> Nt.Fun:
  Rt.Def(Code.size(b), 3n, Rt.Eq(Rt.L(1n), Rt.N(0n), Nt.Ins.ret{Rt.L(2n)},
    Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Code.size(b), [Rt.Plus(Rt.L(0n), Rt.N(1n)), Rt.Sub(Rt.L(1n), Rt.N(1n)), Cd.Exp.add(Rt.L(2n), Cd.Field.size(Rt.L(3n)))])}))

# p, x, a, n: put the n fields at a from the place x on, and give the place after them. c: the
# number of the codec
def Fun.fields(+b: Nat, +c: Nat) -> Nt.Fun:
  Rt.Def(Code.fields(b), 4n, Rt.Eq(Rt.L(3n), Rt.N(0n), Nt.Ins.ret{Rt.L(1n)},
    Cd.Field.put(c, Rt.L(0n), Rt.L(1n), Nt.Exp.load{Rt.L(2n), 0n}, Rt.Go(Code.fields(b), [Rt.L(0n), Rt.L(4n), Rt.Plus(Rt.L(2n), Rt.N(1n)), Rt.Sub(Rt.L(3n), Rt.N(1n))]))))

# p, a, n, m: the same as Tell.put, for any number of notes: the n fields of the head are at a and
# the m fields of the entries after them, each one a U32 in a word
def Fun.tell(+b: Nat, c: Nat) -> Nt.Fun:
  Rt.Def(Code.tell(b), 4n, Nt.Ins.call{Code.size(b), [Rt.L(1n), Rt.L(2n), Cd.Exp.u32(0)], Cd.Field.put(c, Rt.L(0n), Rt.N(0n), Rt.L(4n),
    Rt.Go(Code.fields(b), [Rt.L(0n), Rt.L(5n), Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.L(3n)}]))})

def Message.funs(+b: Nat, +c: Nat) -> List<&2, Nt.Fun>:
  [Fun.tell(b, c), Fun.size(b), Fun.fields(b, c)]
