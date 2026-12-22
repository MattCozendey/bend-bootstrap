# compiler: a program has enough memory
# =====================================
#
# With the memory of README 3.1 (Session.need), the program of a book says what Eval says.
# The run in the low language holds a few words for each node of Eval's largest term
# (Naive: session.memory; Build: prog.words), and a block asks for a few for each node of
# the book (Build: prog.room), or for room for an input (answers.bend). arith.bend adds
# this up, and big.bend compares the constants.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Naive/turns.bend as Nu
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../Naive/proofs/peak.bend as Pk
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ../Build/program.bend as Pr
import ./answers.bend as An
import ./arith.bend as Ar
import ./big.bend as Bg
import ./core.bend as Co

# Numbers
# -------

def mul.comm(a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, Li.mul.zero(b))
    case 1n++p:
      Equal.trans(Nat, Nat.add(b, Nat.mul(p, b)), Nat.add(Nat.mul(b, 1n), Nat.mul(b, p)), Nat.mul(b, 1n+p),
        (%Equal.sym(Nat, Nat.mul(b, 1n), b, Li.mul.one(b)) : {Nat.add(b, Nat.mul(p, b)) == Nat.add(_, Nat.mul(b, p)) : Nat}; Equal.cong(Nat, Nat, n => Nat.add(b, n), Nat.mul(p, b), Nat.mul(b, p), mul.comm(p, b))
          : {Nat.add(b, Nat.mul(p, b)) == Nat.add(Nat.mul(b, 1n), Nat.mul(b, p)) : Nat}),
        Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(Nat.mul(b, 1n), Nat.mul(b, p)), Li.mul.add.r(b, 1n, p)))

# the bytes and the words of so many pages
def pages.words(+max: Nat, +a: Nat, +w: Nat, e: {Nat.mul(8n, w) == a : Nat}) -> Li.Le(Nat.mul(a, max), Nat.mul(8n, Nat.mul(max, w))):
  %e : Li.Le(Nat.mul(_, max), Nat.mul(8n, Nat.mul(max, w)))
  %Equal.sym(Nat, Nat.mul(max, w), Nat.mul(w, max), mul.comm(max, w)) : Li.Le(Nat.mul(Nat.mul(8n, w), max), Nat.mul(8n, _))
  %Li.mul.mul(8n, w, max) : Li.Le(_, Nat.mul(8n, Nat.mul(w, max)))
  Si.le.refl(Nat.mul(8n, Nat.mul(w, max)))

def page() -> {Nat.mul(8n, Nt.Page.words()) == 65536n : Nat}:
  {==}

def max.mx(-a: Nat, -b: Nat, -c: Nat, m: Pk.Mx<a, b>, ha: Li.Le(a, c), hb: Li.Le(b, c)) -> Li.Le(Nat.max(a, b), c):
  match m:
    case Pk.Mx.l{e}:
      %e : Li.Le(_, c)
      ha
    case Pk.Mx.r{e}:
      %e : Li.Le(_, c)
      hb

# the larger one of two is at most their sum
def max.sum(+a: Nat, +b: Nat, +c: Nat, ha: Li.Le(a, c)) -> Li.Le(Nat.max(a, b), Nat.add(c, b)):
  max.mx(a, b, Nat.add(c, b), Pk.mx(a, b), Si.le.trans(a, c, Nat.add(c, b), ha, Li.le.add(c, b)), Li.lin([b, c], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, {==}, {==}))

# W: the words of a run in Flow; B: those of a run of the plain code
def words.few(+W: Nat, +B: Nat, +L: Nat, hw: Li.Le(W, 8n+B), hb: Li.Le(Nat.mul(2n, B), Nat.mul(5n, L))) -> Li.Le(Nat.mul(2n, W), Nat.add(16n, Nat.mul(5n, L))):
  Li.lin([W, B, L], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}],
    Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, {==}, (hw, (hb, {==})))

# The memory of a run
# -------------------

def need.is(+w: Nat, +m: Nat, +k: Nat) -> {Nat.add(Nat.mul(3n, w), Nat.add(Nat.mul(2n, m), k)) == Ss.Need.words(w, m, k) : Nat}:
  {==}

# W, R: as in Need.words. S: the size of the book; L: that of the largest term; I: the room for an input
def need.le(+W: Nat, +R: Nat, +S: Nat, +L: Nat, +I: Nat, +max: Nat, hW: Li.Le(Nat.mul(2n, W), Nat.add(16n, Nat.mul(5n, L))), hR: Li.Le(R, Nat.add(Nat.add(U32.to_nat(262144), Nat.mul(4n, S)), I)), hI: Li.Le(Nat.mul(8n, I), L),
  hY: Li.Le(Nat.add(Nat.mul(64n, Nat.add(S, L)), 16777216n), Nat.mul(65536n, max))) -> Li.Le(Nat.add(Nat.mul(3n, W), Nat.add(Nat.mul(2n, R), U32.to_nat(1051000))), Nat.mul(max, Nt.Page.words())):
  Ar.enough(W, R, S, L, I, 16777216n, U32.to_nat(262144), U32.to_nat(1051000), Nat.mul(65536n, max), Nat.mul(max, Nt.Page.words()), hW, hR, hI, Bg.enough(), hY, pages.words(max, 65536n, Nt.Page.words(), page()))

def room.is(+p: Fs.Prog, +i: An.Bytes(), +us: List<&2, An.Bytes()>) -> {Nat.max(Fs.Blocks.room(Fs.Prog.blocks(p)), Fs.Inputs.room(Con{i, us})) == Fs.Prog.room(p, i, us) : Nat}:
  {==}

# c: the most room of a block
def room.le(+p: Fs.Prog, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +c: Nat, hr: Li.Le(Fs.Blocks.room(Fs.Prog.blocks(p)), c)) -> Li.Le(Fs.Prog.room(p, i, us), Nat.add(c, Fs.Inputs.room(Con{i, us}))):
  %room.is(p, i, us) : Li.Le(_, Nat.add(c, Fs.Inputs.room(Con{i, us})))
  max.sum(Fs.Blocks.room(Fs.Prog.blocks(p)), Fs.Inputs.room(Con{i, us}), c, hr)

# B: the words of the plain code
def need(+p: Fs.Prog, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +k: Nat, +B: Nat, +S: Nat, +L: Nat, +max: Nat, hw: Li.Le(Fs.Flow.words(k, p, i, us), 8n+B), hb: Li.Le(Nat.mul(2n, B), Nat.mul(5n, L)),
  hr: Li.Le(Fs.Blocks.room(Fs.Prog.blocks(p)), Nat.add(U32.to_nat(262144), Nat.mul(4n, S))), hi: An.Few(Con{i, us}, L), big: Li.Le(Nat.add(Nat.mul(64n, Nat.add(S, L)), 16777216n), Nat.mul(65536n, max))) ->
  Li.Le(Ss.Need.words(Fs.Flow.words(k, p, i, us), Fs.Prog.room(p, i, us), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())):
  +W = Fs.Flow.words(k, p, i, us)
  +I = Fs.Inputs.room(Con{i, us})
  %need.is(W, Fs.Prog.room(p, i, us), U32.to_nat(1051000)) : Li.Le(_, Nat.mul(max, Nt.Page.words()))
  need.le(W, Fs.Prog.room(p, i, us), S, L, I, max, words.few(W, B, L, hw, hb), room.le(p, i, us, Nat.add(U32.to_nat(262144), Nat.mul(4n, S)), hr), hi, big)

# The run says the trace
# ----------------------

# e: how the run ends with the answers that it uses
def decide(-e: Nt.End, +tr: Sn.Session.Trace, s: Co.Says(e, tr), no: {e != Nt.End.memory{} : Nt.End}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match s:
    case Inl{a}:
      a
    case Inr{b}:
      Empty.absurd({e == Nu.Trace.end(tr) : Nt.End}, no(b))

def Enough(+p: Fs.Prog, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace) -> Type:
  &f: Nat -> {Co.Low(f, p, i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}

# us: the answers that the run uses
def low.all(+p: Fs.Prog, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace, no: @+f: Nat -> {Co.Low(f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}) != Nt.End.memory{} : Nt.End},
  h: Co.Lows(p, i, An.used(rs, An.reqs(tr)), tr)) -> Enough(p, i, rs, m, tr):
  (+f, k) = h
  (f, An.same.run(f, Ls.Source.program(Ss.Prog.source(p)), i, rs, Nat.min(Word.to_nat(64n, m), 65536n), Nil{}, tr, decide(Co.Low(f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}), tr, k(m, Nil{}), no(f))))
