# Facts about Wasm: steps on the memory
# =====================================
#
# St is the store of a module of ours: the memories m, where the first has p pages,
# the globals gs, the engine's next answers gr to grows, and what never
# changes (Out). The steps of loads, stores and memory.grow, with the indices
# of words as in access.bend.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./access.bend as A
import ./code.bend as C
import ./run.bend as R
import ./blind.bend as Bl
import ./step.bend as S
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/double.bend as Dou
import ./mem.bend as Mem2
import ./memw.bend as Mem3

# The store
# ---------

# the two memories of our module: the bytes b of the first, and q pages of the bytes f, which
# are those of the arrays
type Two is Data:
  Two{b: Mm.Wasm.Bytes, q: Nat, f: Mm.Wasm.Bytes}

def Two.b(m: Two) -> Mm.Wasm.Bytes:
  match m:
    case Two{b, _, _}:
      b

def Two.q(m: Two) -> Nat:
  match m:
    case Two{_, q, _}:
      q

def Two.f(m: Two) -> Mm.Wasm.Bytes:
  match m:
    case Two{_, _, f}:
      f

def Two.b2(+m: Two, n: Nat) -> Two:
  Two{Two.b(m), Nat.add(n, Two.q(m)), Two.f(m)}


# m with the first memory b
def Two.with(+m: Two, b: Mm.Wasm.Bytes) -> Two:
  Two{b, Two.q(m), Two.f(m)}

def Mem.word(j: Nat, m: Two) -> Word(64n):
  A.Mem.word(j, Two.b(m))

def Mem.set(j: Nat, +m: Two, v: Word(64n)) -> Two:
  Two.with(m, A.Mem.set(j, Two.b(m), v))

def Mem.byte(b0: Bool, b1: Bool, b2: Bool, j: Nat, m: Two) -> Word(8n):
  A.Mem.byte(b0, b1, b2, j, Two.b(m))

def Mem.byte.set(b0: Bool, b1: Bool, b2: Bool, j: Nat, +m: Two, b: Word(8n)) -> Two:
  Two.with(m, A.Mem.byte.set(b0, b1, b2, j, Two.b(m), b))

type Out is Data:
  Out{ts: List<&2, Ex.Wasm.Tab>, es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>, xs: List<&2, Ex.Wasm.Exn>, bits: List<&2, Bool>}

def St(o: Out, gs: List<&2, Sx.Wasm.Value>, p: Nat, +m: Two, gr: List<&2, Bool>) -> Ex.Wasm.Store:
  match o:
    case Out{ts, es, ds, xs, bits}:
      Ex.Wasm.Store{ts, [A.Pages(p, Two.b(m)), A.Pages(Two.q(m), Two.f(m))], gs, es, ds, xs, gr, bits}

def st.globals(o: Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, -m: Two, -gr: List<&2, Bool>) -> {Ex.Wasm.Store.globals(St(o, gs, p, m, gr)) == gs : List<&2, Sx.Wasm.Value>}:
  match o:
    case Out{_, _, _, _, _}:
      {==}

def st.with_globals(o: Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, -m: Two, -gr: List<&2, Bool>, -hs: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.with_globals(St(o, gs, p, m, gr), hs) == St(o, hs, p, m, gr) : Ex.Wasm.Store}:
  match o:
    case Out{_, _, _, _, _}:
      {==}

# the tables do not change
# for other bits of the engine
def Out.with(o: Out, b: List<&2, Bool>) -> Out:
  match o:
    case Out{ts, es, ds, xs, _}:
      Out{ts, es, ds, xs, b}

def st.with_bits(o: Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, -m: Two, -gr: List<&2, Bool>, -b: List<&2, Bool>) -> {Ex.Wasm.Store.with_bits(St(o, gs, p, m, gr), b) == St(Out.with(o, b), gs, p, m, gr) : Ex.Wasm.Store}:
  match o:
    case Out{_, _, _, _, _}:
      {==}

def Out.tables(o: Out) -> List<&2, Ex.Wasm.Tab>:
  match o:
    case Out{ts, _, _, _, _}:
      ts

def tables.with(o: Out, -b: List<&2, Bool>) -> {Out.tables(Out.with(o, b)) == Out.tables(o) : List<&2, Ex.Wasm.Tab>}:
  match o:
    case Out{_, _, _, _, _}:
      {==}

def st.tables(o: Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, -m: Two, -gr: List<&2, Bool>) -> {Ex.Wasm.Store.tables(St(o, gs, p, m, gr)) == Out.tables(o) : List<&2, Ex.Wasm.Tab>}:
  match o:
    case Out{_, _, _, _, _}:
      {==}

# Addresses
# ---------

# the number n of 32 bits on the stack
def Num(n: Nat) -> Sx.Wasm.Value:
  S.I(U32.from_nat(n))

def addr(+n: Nat, +h: K.Yes(N.fits(32n, n))) -> {Ex.Wasm.addr(Num(n)) == N.from(64n, n) : Word(64n)}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Ex.Wasm.addr(S.I(_)) == N.from(64n, n) : Word(64n)}
  N.pad(n, 32n, 32n, h)

# an instruction of the stack and the store alone
def plain(-fx: Ex.Wasm.Fixed, e: S.Env, -i: Sx.Wasm.Instr, -p: Ex.Wasm.Plain, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -su: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -t: Ex.Wasm.Store,
  hk: {Bl.How.of(i, st) == Bl.How.plain{} : Bl.How}, hi: @-labels: List<&2, Ex.Wasm.Label> -> @-results: Nat -> {Ex.Wasm.step.instr(fx, i, k, labels, results, st, ls, s) == Ex.Wasm.step.plain(p, k, labels, results, ls) : Ex.Wasm.Step},
  h: {p == Ex.Wasm.Plain.ok{su, t} : Ex.Wasm.Plain}) ->
  {R.Cfg.step(fx, S.At(e, Con{i, k}, st, ls, s)) == S.At(e, k, su, ls, t) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      -t1: R.Cfg = R.Cfg.on{Con{Ex.Wasm.Frame{k, labels, results, su, ls}, callers}, t, cs}
      %Equal.sym(Bl.How, Bl.How.of(i, st), Bl.How.plain{}, hk) :
        {R.Cfg.blind(Bl.Blind.instr(_, fx, i, k, labels, results, st, ls, s), s, callers, cs) == t1 : R.Cfg}
      %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.instr(fx, i, k, labels, results, st, ls, s), Ex.Wasm.step.plain(p, k, labels, results, ls), hi(labels, results)) :
        {R.Cfg.stepped(_, callers, cs) == t1 : R.Cfg}
      %Equal.sym(Ex.Wasm.Plain, p, Ex.Wasm.Plain.ok{su, t}, h) :
        {R.Cfg.stepped(Ex.Wasm.step.plain(_, k, labels, results, ls), callers, cs) == t1 : R.Cfg}
      {==}

# What fits
# ---------

def few.fits(+p: Nat, +hp: A.Few(p)) -> K.Yes(N.fits(64n, p)):
  N.fits.more(32n, 32n, p, A.pages.fit(p, hp))

def has.fits(+p: Nat, +j: Nat, +hp: A.Few(p), +h: A.Has(p, j)) -> Q.Yes.fits(j):
  Dou.fits.times2(3n, 29n, j, A.index.fits(j, p, h, hp))

def has.fits.sum(+p: Nat, +x: Nat, +i: Nat, +hp: A.Few(p), +h: A.Has(p, Nat.add(x, i))) -> K.Yes(N.fits(32n, Nat.add(Q.times2(3n, x), Q.times2(3n, i)))):
  %Dou.times2.sum(3n, x, i) : K.Yes(N.fits(32n, _))
  has.fits(p, Nat.add(x, i), hp, h)

def has.byte(+b0: Bool, +b1: Bool, +b2: Bool, +p: Nat, +j: Nat, +hp: A.Few(p), +h: A.Has(p, j)) -> K.Yes(N.fits(32n, A.Addr(b0, b1, b2, j))):
  Q.fits.bit(b0, Q.bit(b1, Q.bit(b2, j)), 31n, Q.fits.bit(b1, Q.bit(b2, j), 30n, Q.fits.bit(b2, j, 29n, A.index.fits(j, p, h, hp))))
# Steps on words
# --------------


# Bytes
# -----

# a byte, as a number of 32 bits
def Byte(b: Word(8n)) -> U32:
  U32{Sd.Word.resize(8n, 32n, b)}

def byte.wide(b: Word(8n)) -> {Sd.Word.extend(8n, 56n, False{}, b) == H.W64(0, Byte(b)) : Word(64n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# the low byte of a word whose low half is the byte b
def byte.low(h: U32, b: Word(8n)) -> {Sd.Word.low(8n, 56n, H.W64(h, Byte(b))) == b : Word(8n)}:
  match h b:
    case U32{_} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# Reads after writes in the first memory
# --------------------------------------

# The second memory
# -----------------

def Two.far(+m: Two, f: Mm.Wasm.Bytes) -> Two:
  Two{Two.b(m), Two.q(m), f}
