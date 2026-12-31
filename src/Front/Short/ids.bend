import Base
import ../../Shared/shared.bend as Sd
import ../Text/impl.bend as X
import ../Emit/pack.bend as Pk
import ./impl.bend as Sh
import ../../Shared/tree.bend as Tr

# Short, from the numbers of names
# ================================
#
# The bytes that Short.book (./impl.bend) gives for packed kernel defs, written from those defs at once: a name
# goes by its number among the names of the front end, so no text is made or hashed but the one of each name in the table.
#
# They have four kinds more. A byte from 128 on is a variable of a number below 128. 21 and a number n stand for n times the
# constructor Succ around the term that follows, 22 and a name for the constructor of this name with no fields, and 23 for the
# label (). In the kernel a constructor is pairs of the quantity Q1: its label, its fields, and the label ().
# Output bytes accumulate in Pk.Buf chunks (2.15 bytes for each) and unpack to List<&2, Word(8n)> once all other structures are dead.

# ids: the place of each name in the table, by its number among the names; n: how many names there are; ks: their numbers, the
# last one first. out: the packed bytes after them
type St is Data:
  St{ids: Tr.Tree<Maybe<&2, U32>>, n: U32, ks: List<&2, U32>, out: Pk.Buf}

def St.kind(b: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Pk.Buf.push(b, out)}

def St.num(i: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Pk.Buf.num(i, out)}

def St.name.if(old: Maybe<&2, U32>, +k: U32, s: St) -> St:
  match old s:
    case Some{i} s:
      St.num(i, s)
    case None{} St{ids, +n, ks, out}:
      St{Tr.Tree.add(~U32, ids, k, n), U32.add(n, 1), Con{k, ks}, Pk.Buf.num(n, out)}

def St.name(+k: U32, +s: St) -> St:
  match s:
    case St{ids, _, _, _}:
      St.name.if(Tr.Tree.get(~U32, ids, k), k, s)

# Streaming scan of packed kernel terms (Pk.Ker) directly into Short bytes
# ------------------------------------------------------------------------

type Step is Data:
  Step{pop: Pk.Pop, s: St}

def Step.num.of(rn: Pk.RdNum, f: U32 -> Pk.Rd -> Step) -> Step:
  match rn:
    case Pk.RdNum{v, r2}:
      f(v)(r2)

def Step.num(r: Pk.Rd, f: U32 -> Pk.Rd -> Step) -> Step:
  Step.num.of(Pk.Rd.num(r), f)

def Step.op.at(k: Nat, +b: U32, r: Pk.Rd, s: St) -> Step:
  match k:
    case 0n: Step.num(r, idx => r2 => Step{Pk.Rd.pop(r2), St.kind(0, St.num(idx, s))})
    case 1n: Step.num(r, k => r2 => Step{Pk.Rd.pop(r2), St.kind(1, St.name(k, s))})
    case 12n: Step.num(r, len => r2 => Step{Pk.Rd.pop(r2), St.kind(12, St.num(len, s))})
    case 13n: Step.num(r, k => r2 => Step{Pk.Rd.pop(r2), St.kind(13, St.name(k, s))})
    case 14n: Step.num(r, k => r2 => Step{Pk.Rd.pop(r2), St.kind(14, St.name(k, s))})
    case 19n: Step.num(r, k => r2 => Step{Pk.Rd.pop(r2), St.name(k, s)})
    case 20n: Step.num(r, _ => r2 => Step{Pk.Rd.pop(r2), St.kind(128, s)})
    case 21n: Step.num(r, n => r2 => Step{Pk.Rd.pop(r2), St.kind(21, St.num(n, s))})
    case 22n: Step.num(r, k => r2 => Step{Pk.Rd.pop(r2), St.kind(22, St.name(k, s))})
    case _: Step{Pk.Rd.pop(r), St.kind(b, s)}

def Step.op(+b: U32, r: Pk.Rd, s: St) -> Step:
  Step.op.at(U32.to_nat(U32.and(b, 31)), b, r, s)

def Step.byte.if(fast: Bool, +b: U32, r: Pk.Rd, s: St) -> Step:
  match fast:
    case True{}:
      Step{Pk.Rd.pop(r), St.kind(b, s)}
    case False{}:
      Step.op(b, r, s)

def Step.byte(+b: U32, r: Pk.Rd, s: St) -> Step:
  Step.byte.if(U32.is_ge(b, 128), b, r, s)

def Ids.scan(n: Nat, st: Step) -> St:
  match n st:
    case 1n+p Step{Pk.Pop.byte{b, r}, s}:
      Ids.scan(p, Step.byte(b, r, s))
    case _ Step{_, s}:
      s

def Ids.ker_packed(p: Pk.Ker(), s: St) -> St:
  Ids.scan(1000000000n, Step{Pk.Rd.pop(Pk.Rd.of(p)), s})

def Ids.defs_packed(ds: List<&2, Pk.Def>, s: St) -> St:
  match ds:
    case Nil{}:
      s
    case Con{Pk.Def{k, A, v, o}, more}:
      Ids.defs_packed(more, St.kind(Sh.Def.kind(o), St.name(k, Ids.ker_packed(A, Ids.ker_packed(v, s)))))

def Names.pack(ks: List<&2, U32>, +ns: X.Names, out: Pk.Buf) -> Pk.Buf:
  match ks:
    case Nil{}:
      out
    case Con{k, more}:
      +t = X.Names.text(ns, k)
      Names.pack(more, ns, Pk.Buf.num(U32.from_nat(List.length(&2, Word(8n), t)), Pk.Buf.bytes(t, out)))

def St.packed(s: St, +ns: X.Names) -> Pk.Buf:
  match s:
    case St{_, n, ks, out}:
      Pk.Buf.num(n, Names.pack(ks, ns, out))

def St.bytes(s: St, +ns: X.Names) -> Sh.Bytes():
  Pk.Buf.to_bytes(St.packed(s, ns))

# short bytes directly from packed defs (Pk.Def), avoiding Kr.Def materialization
def Ids.book_packed(ds: List<&2, Pk.Def>, +ns: X.Names) -> Sh.Bytes():
  St.bytes(Ids.defs_packed(List.reverse(&2, Pk.Def, ds), St{Tr.Tree.none{}, 0, Nil{}, Pk.Buf.empty}), ns)
