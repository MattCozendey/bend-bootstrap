import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Emit/kernel.bend as Kr
import ../Emit/pack.bend as Pk
import ./impl.bend as Sh
import ../../Shared/tree.bend as Tr

# Short, from the numbers of names
# ================================
#
# The bytes that Short.book (./impl.bend) gives for Kr.Defs.book of the kernel's defs, written from those defs at once: a name
# goes by its number among the names of the front end, so no text is made or hashed but the one of each name in the table.
# Output bytes accumulate in Pk.Buf chunks (~2.29 bytes/byte) and unpack to List<&2, Word(8n)> once all other structures are dead.

# ids: the place of each name in the table, by its number among the names; n: how many names there are; ks: their numbers, the
# last one first. out: the packed bytes after them
type St is Data:
  St{ids: Tr.Tree<Maybe<&2, U32>>, n: U32, ks: List<&2, U32>, out: Pk.Buf}

def St.kind(b: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Pk.Buf.push(b, out)}

def St.quan(b: U32, q: T.Quan, s: St) -> St:
  St.kind(U32.or(b, Sh.Quan.bits(Kr.Quan.book(q))), s)

def St.num(i: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Pk.Buf.num(i, out)}

def St.var_small(idx: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Pk.Buf.push(0, Pk.Buf.push(idx, out))}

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

def St.names(ks: List<&2, U32>, s: St) -> St:
  match ks:
    case Nil{}:
      s
    case Con{k, more}:
      St.name(k, St.names(more, s))

# the place of the variable that has at binders around it, where d are around its use (Kr.Index.book)
def Index.of(at: Maybe<&2, U32>, d: U32) -> U32:
  match at:
    case Some{at}:
      U32.sub(U32.sub(d, 1), at)
    case None{}:
      0

# Short.term of Kr.Ker.book(t, ns, e, d)
def Ids.term(t: Kr.Ker, +e: Tr.Tree<Maybe<&2, U32>>, +d: U32, s: St) -> St:
  match t:
    case Kr.Ker.use{_, x}:
      Ids.term(x, e, d, s)
    case Kr.Ker.var{l}:
      St.kind(0, St.num(Index.of(Tr.Tree.get(~U32, e, l), d), s))
    case Kr.Ker.ref{k}:
      St.kind(1, St.name(k, s))
    case Kr.Ker.ann{x, X}:
      St.kind(2, Ids.term(x, e, d, Ids.term(X, e, d, s)))
    case Kr.Ker.let{q, l, v, f}:
      St.quan(3, q, Ids.term(v, e, d, Ids.term(f, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), s)))
    case Kr.Ker.typ{q}:
      St.kind(4, Ids.term(q, e, d, s))
    case Kr.Ker.min{a, b}:
      St.kind(5, Ids.term(a, e, d, Ids.term(b, e, d, s)))
    case Kr.Ker.all{q, l, A, B}:
      St.quan(6, q, Ids.term(A, e, d, Ids.term(B, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), s)))
    case Kr.Ker.lam{q, l, f}:
      St.quan(7, q, Ids.term(f, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), s))
    case Kr.Ker.app{q, f, x}:
      St.quan(8, q, Ids.term(f, e, d, Ids.term(x, e, d, s)))
    case Kr.Ker.sig{q, l, A, B}:
      St.quan(9, q, Ids.term(A, e, d, Ids.term(B, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), s)))
    case Kr.Ker.tup{q, a, b}:
      St.quan(10, q, Ids.term(a, e, d, Ids.term(b, e, d, s)))
    case Kr.Ker.prj{h}:
      St.kind(11, Ids.term(h, e, d, s))
    case Kr.Ker.enu{+ks}:
      St.kind(12, St.num(U32.from_nat(List.length(&2, U32, ks)), St.names(ks, s)))
    case Kr.Ker.lab{k}:
      St.kind(13, St.name(k, s))
    case Kr.Ker.mat{k, h, m}:
      St.kind(14, St.name(k, Ids.term(h, e, d, Ids.term(m, e, d, s))))
    case Kr.Ker.efq{}:
      St.kind(15, s)
    case Kr.Ker.eql{a, b, X}:
      St.kind(16, Ids.term(a, e, d, Ids.term(b, e, d, Ids.term(X, e, d, s))))
    case Kr.Ker.rfl{}:
      St.kind(17, s)
    case Kr.Ker.rwt{a, +l, P, f}:
      St.kind(18, Ids.term(a, e, d, Ids.term(P, Tr.Tree.add(~U32, Tr.Tree.add(~U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2),
        Ids.term(f, e, d, s))))

# Short.defs of the defs ds, the first one first, as Kr.Defs.book gives them
def Ids.defs(ds: List<&2, Kr.Def>, s: St) -> St:
  match ds:
    case Nil{}:
      s
    case Con{Kr.Def{k, A, v, o}, more}:
      Ids.defs(more, St.kind(Sh.Def.kind(o), St.name(k, Ids.term(A, Tr.Tree.none{}, 0, Ids.term(v, Tr.Tree.none{}, 0, s)))))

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
    case 20n: Step.num(r, _ => r2 => Step{Pk.Rd.pop(r2), St.var_small(0, s)})
    case _: Step{Pk.Rd.pop(r), St.kind(b, s)}

def Step.op(+b: U32, r: Pk.Rd, s: St) -> Step:
  Step.op.at(U32.to_nat(U32.and(b, 31)), b, r, s)

def Step.byte.if(fast: Bool, +b: U32, r: Pk.Rd, s: St) -> Step:
  match fast:
    case True{}:
      Step{Pk.Rd.pop(r), St.var_small(U32.sub(b, 128), s)}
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

# Short.book(Kr.Defs.book(ds, ns, Nil{})), where ds has its last def first
def Ids.book(ds: List<&2, Kr.Def>, +ns: X.Names) -> Sh.Bytes():
  St.bytes(Ids.defs(List.reverse(&2, Kr.Def, ds), St{Tr.Tree.none{}, 0, Nil{}, Pk.Buf.empty}), ns)

# the same directly from packed defs (Pk.Def), avoiding Kr.Def materialization
def Ids.book_packed(ds: List<&2, Pk.Def>, +ns: X.Names) -> Sh.Bytes():
  St.bytes(Ids.defs_packed(List.reverse(&2, Pk.Def, ds), St{Tr.Tree.none{}, 0, Nil{}, Pk.Buf.empty}), ns)
