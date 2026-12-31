# Facts about Wasm: steps on the memory
# =====================================
#
# St is the store of a module of ours: the memories m, where the first has p pages,
# the globals gs, the engine's next answers gr to grows, and what never
# changes (Out). The steps of loads, stores and memory.grow, with the indices
# of words as in access.bend.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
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
import ../../../../Shared/proofs/nums.bend as Nu

# The store
# ---------

# the two memories of our module: the bytes b of the first, and q pages of the bytes f, which
# are those of the arrays
type Two is Data:
  Two{b: Mm.Wasm.Bytes(), q: Nat, f: Mm.Wasm.Bytes()}

def Two.b(m: Two) -> Mm.Wasm.Bytes():
  match m:
    case Two{b, _, _}:
      b

def Two.q(m: Two) -> Nat:
  match m:
    case Two{_, q, _}:
      q

def Two.f(m: Two) -> Mm.Wasm.Bytes():
  match m:
    case Two{_, _, f}:
      f

# m with the first memory b
def Two.with(+m: Two, b: Mm.Wasm.Bytes()) -> Two:
  Two{b, Two.q(m), Two.f(m)}

def Mem.word(j: Nat, m: Two) -> Word(Nu.n64()):
  A.Mem.word(j, Two.b(m))

def Mem.set(j: Nat, +m: Two, v: Word(Nu.n64())) -> Two:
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

def addr(+n: Nat, +h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {Ex.Wasm.addr(Num(n)) == N.from(Nu.n64(), n) : Word(Nu.n64())}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {Ex.Wasm.addr(S.I(_)) == N.from(Nu.n64(), n) : Word(Nu.n64())}
  N.pad(n, Nu.n32(), Nu.n32(), h)

# an instruction of the stack and the store alone
def plain(-fx: Ex.Wasm.Fixed, e: S.Env, -i: Sx.Wasm.Instr, -p: Ex.Wasm.Plain, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -su: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -t: Ex.Wasm.Store,
  hk: {Bl.How.of(i, st) == Bl.How.plain{} : Bl.How}, hi: @-labels: List<&2, Ex.Wasm.Label> -> @-results: Nat -> {Ex.Wasm.step.instr(fx, i, k, labels, results, st, ls, s) == Ex.Wasm.step.plain(p, k, labels, results, ls) : Ex.Wasm.Step},
  h: {p == Ex.Wasm.Plain.ok{su, t} : Ex.Wasm.Plain}) ->
  {R.Cfg.step(fx, S.At(e, Con{i, k}, st, ls, s)) == S.At(e, k, su, ls, t) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      %Equal.sym(Bl.How, Bl.How.of(i, st), Bl.How.plain{}, hk) :
        {R.Cfg.blind(Bl.Blind.instr(_, fx, i, k, labels, results, st, ls, s), s, callers, cs) == R.Cfg.on{Con{Ex.Wasm.Frame{k, labels, results, su, ls}, callers}, t, cs} : R.Cfg}
      %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.instr(fx, i, k, labels, results, st, ls, s), Ex.Wasm.step.plain(p, k, labels, results, ls), hi(labels, results)) :
        {R.Cfg.stepped(_, callers, cs) == R.Cfg.on{Con{Ex.Wasm.Frame{k, labels, results, su, ls}, callers}, t, cs} : R.Cfg}
      %Equal.sym(Ex.Wasm.Plain, p, Ex.Wasm.Plain.ok{su, t}, h) :
        {R.Cfg.stepped(Ex.Wasm.step.plain(_, k, labels, results, ls), callers, cs) == R.Cfg.on{Con{Ex.Wasm.Frame{k, labels, results, su, ls}, callers}, t, cs} : R.Cfg}
      {==}

# Words
# -----

def exec.load(o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +x: Nat, +i: Nat, -st: List<&2, Sx.Wasm.Value>,
  +hp: {N.fits(Nu.n64(), p) == True{} : Bool}, +hx: {N.fits(Nu.n32(), Q.times2(3n, x)) == True{} : Bool}, +hi: {N.fits(Nu.n32(), Q.times2(3n, i)) == True{} : Bool}, +h: A.Has(p, Nat.add(x, i))) ->
  {Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i))), Con{Num(Q.times2(3n, x)), st}, St(o, gs, p, m, gr)) ==
    Ex.Wasm.Plain.ok{Con{S.V(Mem.word(Nat.add(x, i), m)), st}, St(o, gs, p, m, gr)} : Ex.Wasm.Plain}:
  match o:
    case Out{+ts, +es, +ds, +xs, +bits}:
      %Equal.sym(Word(Nu.n64()), Ex.Wasm.addr(Num(Q.times2(3n, x))), N.from(Nu.n64(), Q.times2(3n, x)), addr(Q.times2(3n, x), hx)) :
        {Ex.Wasm.loaded(Nu.n64(), Mm.Wasm.Mem.load(8n, A.Pages(p, Two.b(m)), _, H.W64(0, U32.from_nat(Q.times2(3n, i)))), w => Sx.Wasm.Value.i64{w}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{Con{S.V(Mem.word(Nat.add(x, i), m)), st}, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)} : Ex.Wasm.Plain}
      %Equal.sym(Word(Nu.n64()), H.W64(0, U32.from_nat(Q.times2(3n, i))), N.from(Nu.n64(), Q.times2(3n, i)), Q.wide(Q.times2(3n, i), hi)) :
        {Ex.Wasm.loaded(Nu.n64(), Mm.Wasm.Mem.load(8n, A.Pages(p, Two.b(m)), N.from(Nu.n64(), Q.times2(3n, x)), _), w => Sx.Wasm.Value.i64{w}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{Con{S.V(Mem.word(Nat.add(x, i), m)), st}, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)} : Ex.Wasm.Plain}
      Equal.cong(Maybe<&2, Word(Nu.n64())>, Ex.Wasm.Plain, r => Ex.Wasm.loaded(Nu.n64(), r, w => Sx.Wasm.Value.i64{w}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)),
        Mm.Wasm.Mem.load(8n, A.Pages(p, Two.b(m)), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i))), Some{A.Mem.word(Nat.add(x, i), Two.b(m))},
        A.load.word(x, i, p, Two.b(m), hp, N.fits.more(Nu.n32(), Nu.n32(), Q.times2(3n, x), hx), N.fits.more(Nu.n32(), Nu.n32(), Q.times2(3n, i), hi), h))

def exec.store(o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +x: Nat, +i: Nat, +v: Word(Nu.n64()), -st: List<&2, Sx.Wasm.Value>,
  +hp: {N.fits(Nu.n64(), p) == True{} : Bool}, +hx: {N.fits(Nu.n32(), Q.times2(3n, x)) == True{} : Bool}, +hi: {N.fits(Nu.n32(), Q.times2(3n, i)) == True{} : Bool}, +h: A.Has(p, Nat.add(x, i))) ->
  {Ex.Wasm.exec.store(None{}, C.arg8(U32.from_nat(Q.times2(3n, i))), Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, St(o, gs, p, m, gr)) ==
    Ex.Wasm.Plain.ok{st, St(o, gs, p, Mem.set(Nat.add(x, i), m, v), gr)} : Ex.Wasm.Plain}:
  match o:
    case Out{+ts, +es, +ds, +xs, +bits}:
      %Equal.sym(Word(Nu.n64()), Ex.Wasm.addr(Num(Q.times2(3n, x))), N.from(Nu.n64(), Q.times2(3n, x)), addr(Q.times2(3n, x), hx)) :
        {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, A.Pages(p, Two.b(m)), _, H.W64(0, U32.from_nat(Q.times2(3n, i))), v), 0, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{st, St(Out{ts, es, ds, xs, bits}, gs, p, Mem.set(Nat.add(x, i), m, v), gr)} : Ex.Wasm.Plain}
      %Equal.sym(Word(Nu.n64()), H.W64(0, U32.from_nat(Q.times2(3n, i))), N.from(Nu.n64(), Q.times2(3n, i)), Q.wide(Q.times2(3n, i), hi)) :
        {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, A.Pages(p, Two.b(m)), N.from(Nu.n64(), Q.times2(3n, x)), _, v), 0, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{st, St(Out{ts, es, ds, xs, bits}, gs, p, Mem.set(Nat.add(x, i), m, v), gr)} : Ex.Wasm.Plain}
      Equal.cong(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Plain, r => Ex.Wasm.stored(r, 0, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)),
        Mm.Wasm.Mem.store(8n, A.Pages(p, Two.b(m)), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i)), v), Some{A.Pages(p, A.Mem.set(Nat.add(x, i), Two.b(m), v))},
        A.store.word(x, i, p, Two.b(m), v, hp, N.fits.more(Nu.n32(), Nu.n32(), Q.times2(3n, x), hx), N.fits.more(Nu.n32(), Nu.n32(), Q.times2(3n, i), hi), h))

# What fits
# ---------

def few.fits(+p: Nat, +hp: A.Few(p)) -> {N.fits(Nu.n64(), p) == True{} : Bool}:
  N.fits.more(Nu.n32(), Nu.n32(), p, A.pages.fit(p, hp))

def has.fits(+p: Nat, +j: Nat, +hp: A.Few(p), +h: A.Has(p, j)) -> {N.fits(Nu.n32(), Q.times2(3n, j)) == True{} : Bool}:
  Dou.fits.times2(3n, Nu.n29(), j, A.index.fits(j, p, h, hp))

def has.fits.sum(+p: Nat, +x: Nat, +i: Nat, +hp: A.Few(p), +h: A.Has(p, Nat.add(x, i))) -> {N.fits(Nu.n32(), Nat.add(Q.times2(3n, x), Q.times2(3n, i))) == True{} : Bool}:
  %A.times2.add(3n, x, i) : {N.fits(Nu.n32(), _) == True{} : Bool}
  has.fits(p, Nat.add(x, i), hp, h)

def has.byte(+b0: Bool, +b1: Bool, +b2: Bool, +p: Nat, +j: Nat, +hp: A.Few(p), +h: A.Has(p, j)) -> {N.fits(Nu.n32(), A.Addr(b0, b1, b2, j)) == True{} : Bool}:
  Q.fits.bit(b0, Q.bit(b1, Q.bit(b2, j)), Nu.n31(), Q.fits.bit(b1, Q.bit(b2, j), Nu.n30(), Q.fits.bit(b2, j, Nu.n29(), A.index.fits(j, p, h, hp))))

# Steps on words
# --------------

# i64.load at the address 8x, with the offset 8i
def load(-fx: Ex.Wasm.Fixed, e: S.Env, +o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +x: Nat, +i: Nat,
  -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +h: A.Has(p, Nat.add(x, i))) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i)))}, k}, Con{Num(Q.times2(3n, x)), st}, ls, St(o, gs, p, m, gr))) ==
    S.At(e, k, Con{S.V(Mem.word(Nat.add(x, i), m)), st}, ls, St(o, gs, p, m, gr)) : R.Cfg}:
  plain(fx, e, Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i)))},
    Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i))), Con{Num(Q.times2(3n, x)), st}, St(o, gs, p, m, gr)),
    k, Con{Num(Q.times2(3n, x)), st}, Con{S.V(Mem.word(Nat.add(x, i), m)), st}, ls, St(o, gs, p, m, gr), St(o, gs, p, m, gr),
    {==}, labels => results => {==},
    exec.load(o, gs, p, m, gr, x, i, st, few.fits(p, hp), N.fits.add(Nu.n32(), Q.times2(3n, x), Q.times2(3n, i), has.fits.sum(p, x, i, hp, h)),
      N.fits.part(Q.times2(3n, x), Nu.n32(), Q.times2(3n, i), has.fits.sum(p, x, i, hp, h)), h))

# i64.store at the address 8x, with the offset 8i
def store(-fx: Ex.Wasm.Fixed, e: S.Env, +o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +x: Nat, +i: Nat, +v: Word(Nu.n64()),
  -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +h: A.Has(p, Nat.add(x, i))) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i)))}, k}, Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, ls, St(o, gs, p, m, gr))) ==
    S.At(e, k, st, ls, St(o, gs, p, Mem.set(Nat.add(x, i), m, v), gr)) : R.Cfg}:
  plain(fx, e, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i)))},
    Ex.Wasm.exec.store(None{}, C.arg8(U32.from_nat(Q.times2(3n, i))), Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, St(o, gs, p, m, gr)),
    k, Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, st, ls, St(o, gs, p, m, gr), St(o, gs, p, Mem.set(Nat.add(x, i), m, v), gr),
    {==}, labels => results => {==},
    exec.store(o, gs, p, m, gr, x, i, v, st, few.fits(p, hp), N.fits.add(Nu.n32(), Q.times2(3n, x), Q.times2(3n, i), has.fits.sum(p, x, i, hp, h)),
      N.fits.part(Q.times2(3n, x), Nu.n32(), Q.times2(3n, i), has.fits.sum(p, x, i, hp, h)), h))

# Bytes
# -----

# a byte, as a number of 32 bits
def Byte(b: Word(8n)) -> U32:
  U32{Sd.Word.resize(8n, Nu.n32(), b)}

def byte.wide(b: Word(8n)) -> {Sd.Word.extend(8n, Nu.n56(), False{}, b) == H.W64(0, Byte(b)) : Word(Nu.n64())}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# the low byte of a word whose low half is the byte b
def byte.low(h: U32, b: Word(8n)) -> {Sd.Word.low(8n, Nu.n56(), H.W64(h, Byte(b))) == b : Word(8n)}:
  match h b:
    case U32{_} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def exec.load8(o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, -st: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +h: A.Has(p, j)) ->
  {Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1(), Con{Num(A.Addr(b0, b1, b2, j)), st}, St(o, gs, p, m, gr)) ==
    Ex.Wasm.Plain.ok{Con{S.V(H.W64(0, Byte(Mem.byte(b0, b1, b2, j, m)))), st}, St(o, gs, p, m, gr)} : Ex.Wasm.Plain}:
  match o:
    case Out{+ts, +es, +ds, +xs, +bits}:
      %byte.wide(Mem.byte(b0, b1, b2, j, m)) :
        {Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1(), Con{Num(A.Addr(b0, b1, b2, j)), st}, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{Con{S.V(_), st}, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)} : Ex.Wasm.Plain}
      %Equal.sym(Word(Nu.n64()), Ex.Wasm.addr(Num(A.Addr(b0, b1, b2, j))), N.from(Nu.n64(), A.Addr(b0, b1, b2, j)), addr(A.Addr(b0, b1, b2, j), has.byte(b0, b1, b2, p, j, hp, h))) :
        {Ex.Wasm.loaded(8n, Mm.Wasm.Mem.load(1n, A.Pages(p, Two.b(m)), _, H.W64(0, 0)), w => Sx.Wasm.Value.i64{Sd.Word.extend(8n, Nu.n56(), False{}, w)}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{Con{S.V(Sd.Word.extend(8n, Nu.n56(), False{}, Mem.byte(b0, b1, b2, j, m))), st}, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)} : Ex.Wasm.Plain}
      Equal.cong(Maybe<&2, Word(8n)>, Ex.Wasm.Plain, r => Ex.Wasm.loaded(8n, r, w => Sx.Wasm.Value.i64{Sd.Word.extend(8n, Nu.n56(), False{}, w)}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)),
        Mm.Wasm.Mem.load(1n, A.Pages(p, Two.b(m)), N.from(Nu.n64(), A.Addr(b0, b1, b2, j)), N.from(Nu.n64(), 0n)), Some{A.Mem.byte(b0, b1, b2, j, Two.b(m))},
        A.load.byte(b0, b1, b2, j, p, Two.b(m), few.fits(p, hp), N.fits.more(Nu.n32(), Nu.n32(), A.Addr(b0, b1, b2, j), has.byte(b0, b1, b2, p, j, hp, h)), h))

def exec.store8(o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +v: Word(Nu.n64()), -st: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +h: A.Has(p, j)) ->
  {Ex.Wasm.exec.store(Some{8n}, C.arg1(), Con{S.V(v), Con{Num(A.Addr(b0, b1, b2, j)), st}}, St(o, gs, p, m, gr)) ==
    Ex.Wasm.Plain.ok{st, St(o, gs, p, Mem.byte.set(b0, b1, b2, j, m, Sd.Word.low(8n, Nu.n56(), v)), gr)} : Ex.Wasm.Plain}:
  match o:
    case Out{+ts, +es, +ds, +xs, +bits}:
      %Equal.sym(Word(Nu.n64()), Ex.Wasm.addr(Num(A.Addr(b0, b1, b2, j))), N.from(Nu.n64(), A.Addr(b0, b1, b2, j)), addr(A.Addr(b0, b1, b2, j), has.byte(b0, b1, b2, p, j, hp, h))) :
        {Ex.Wasm.stored(Mm.Wasm.Mem.store(1n, A.Pages(p, Two.b(m)), _, H.W64(0, 0), Sd.Word.low(8n, Nu.n56(), v)), 0, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{st, St(Out{ts, es, ds, xs, bits}, gs, p, Mem.byte.set(b0, b1, b2, j, m, Sd.Word.low(8n, Nu.n56(), v)), gr)} : Ex.Wasm.Plain}
      Equal.cong(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Plain, r => Ex.Wasm.stored(r, 0, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)),
        Mm.Wasm.Mem.store(1n, A.Pages(p, Two.b(m)), N.from(Nu.n64(), A.Addr(b0, b1, b2, j)), N.from(Nu.n64(), 0n), Sd.Word.low(8n, Nu.n56(), v)), Some{A.Pages(p, A.Mem.byte.set(b0, b1, b2, j, Two.b(m), Sd.Word.low(8n, Nu.n56(), v)))},
        A.store.byte(b0, b1, b2, j, p, Two.b(m), Sd.Word.low(8n, Nu.n56(), v), few.fits(p, hp), N.fits.more(Nu.n32(), Nu.n32(), A.Addr(b0, b1, b2, j), has.byte(b0, b1, b2, p, j, hp, h)), h))

# i64.load8_u of the byte b0 + 2 b1 + 4 b2 of the word j
def load8(-fx: Ex.Wasm.Fixed, e: S.Env, +o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +b0: Bool, +b1: Bool, +b2: Bool, +j: Nat,
  -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +h: A.Has(p, j)) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, k}, Con{Num(A.Addr(b0, b1, b2, j)), st}, ls, St(o, gs, p, m, gr))) ==
    S.At(e, k, Con{S.V(H.W64(0, Byte(Mem.byte(b0, b1, b2, j, m)))), st}, ls, St(o, gs, p, m, gr)) : R.Cfg}:
  plain(fx, e, Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()},
    Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1(), Con{Num(A.Addr(b0, b1, b2, j)), st}, St(o, gs, p, m, gr)),
    k, Con{Num(A.Addr(b0, b1, b2, j)), st}, Con{S.V(H.W64(0, Byte(Mem.byte(b0, b1, b2, j, m)))), st}, ls, St(o, gs, p, m, gr), St(o, gs, p, m, gr),
    {==}, labels => results => {==}, exec.load8(o, gs, p, m, gr, b0, b1, b2, j, st, hp, h))

# i64.store8 of the low byte of v
def store8(-fx: Ex.Wasm.Fixed, e: S.Env, +o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +v: Word(Nu.n64()),
  -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(p), +h: A.Has(p, j)) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, k}, Con{S.V(v), Con{Num(A.Addr(b0, b1, b2, j)), st}}, ls, St(o, gs, p, m, gr))) ==
    S.At(e, k, st, ls, St(o, gs, p, Mem.byte.set(b0, b1, b2, j, m, Sd.Word.low(8n, Nu.n56(), v)), gr)) : R.Cfg}:
  plain(fx, e, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()},
    Ex.Wasm.exec.store(Some{8n}, C.arg1(), Con{S.V(v), Con{Num(A.Addr(b0, b1, b2, j)), st}}, St(o, gs, p, m, gr)),
    k, Con{S.V(v), Con{Num(A.Addr(b0, b1, b2, j)), st}}, st, ls, St(o, gs, p, m, gr), St(o, gs, p, Mem.byte.set(b0, b1, b2, j, m, Sd.Word.low(8n, Nu.n56(), v)), gr),
    {==}, labels => results => {==}, exec.store8(o, gs, p, m, gr, b0, b1, b2, j, v, st, hp, h))

# Reads after writes in the first memory
# --------------------------------------

# The second memory
# -----------------

def Two.far(+m: Two, f: Mm.Wasm.Bytes()) -> Two:
  Two{Two.b(m), Two.q(m), f}

def exec.far.load(o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +x: Nat, -st: List<&2, Sx.Wasm.Value>,
  +hp: {N.fits(Nu.n64(), Two.q(m)) == True{} : Bool}, +hx: {N.fits(Nu.n32(), Q.times2(3n, x)) == True{} : Bool}, +h: A.Has(Two.q(m), Nat.add(x, 0n))) ->
  {Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg.far(), Con{Num(Q.times2(3n, x)), st}, St(o, gs, p, m, gr)) ==
    Ex.Wasm.Plain.ok{Con{S.V(A.Mem.word(Nat.add(x, 0n), Two.f(m))), st}, St(o, gs, p, m, gr)} : Ex.Wasm.Plain}:
  match o:
    case Out{+ts, +es, +ds, +xs, +bits}:
      %Equal.sym(Word(Nu.n64()), Ex.Wasm.addr(Num(Q.times2(3n, x))), N.from(Nu.n64(), Q.times2(3n, x)), addr(Q.times2(3n, x), hx)) :
        {Ex.Wasm.loaded(Nu.n64(), Mm.Wasm.Mem.load(8n, A.Pages(Two.q(m), Two.f(m)), _, H.W64(0, 0)), w => Sx.Wasm.Value.i64{w}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{Con{S.V(A.Mem.word(Nat.add(x, 0n), Two.f(m))), st}, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)} : Ex.Wasm.Plain}
      Equal.cong(Maybe<&2, Word(Nu.n64())>, Ex.Wasm.Plain, r => Ex.Wasm.loaded(Nu.n64(), r, w => Sx.Wasm.Value.i64{w}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)),
        Mm.Wasm.Mem.load(8n, A.Pages(Two.q(m), Two.f(m)), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), 0n)), Some{A.Mem.word(Nat.add(x, 0n), Two.f(m))},
        A.load.word(x, 0n, Two.q(m), Two.f(m), hp, N.fits.more(Nu.n32(), Nu.n32(), Q.times2(3n, x), hx), {==}, h))

def exec.far.store(o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +x: Nat, +v: Word(Nu.n64()), -st: List<&2, Sx.Wasm.Value>,
  +hp: {N.fits(Nu.n64(), Two.q(m)) == True{} : Bool}, +hx: {N.fits(Nu.n32(), Q.times2(3n, x)) == True{} : Bool}, +h: A.Has(Two.q(m), Nat.add(x, 0n))) ->
  {Ex.Wasm.exec.store(None{}, C.arg.far(), Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, St(o, gs, p, m, gr)) ==
    Ex.Wasm.Plain.ok{st, St(o, gs, p, Two.far(m, A.Mem.set(Nat.add(x, 0n), Two.f(m), v)), gr)} : Ex.Wasm.Plain}:
  match o:
    case Out{+ts, +es, +ds, +xs, +bits}:
      %Equal.sym(Word(Nu.n64()), Ex.Wasm.addr(Num(Q.times2(3n, x))), N.from(Nu.n64(), Q.times2(3n, x)), addr(Q.times2(3n, x), hx)) :
        {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, A.Pages(Two.q(m), Two.f(m)), _, H.W64(0, 0), v), 1, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{st, St(Out{ts, es, ds, xs, bits}, gs, p, Two.far(m, A.Mem.set(Nat.add(x, 0n), Two.f(m), v)), gr)} : Ex.Wasm.Plain}
      Equal.cong(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Plain, r => Ex.Wasm.stored(r, 1, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)),
        Mm.Wasm.Mem.store(8n, A.Pages(Two.q(m), Two.f(m)), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), 0n), v), Some{A.Pages(Two.q(m), A.Mem.set(Nat.add(x, 0n), Two.f(m), v))},
        A.store.word(x, 0n, Two.q(m), Two.f(m), v, hp, N.fits.more(Nu.n32(), Nu.n32(), Q.times2(3n, x), hx), {==}, h))

def far.load(-fx: Ex.Wasm.Fixed, e: S.Env, +o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +x: Nat, 
  -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(Two.q(m)), +h: A.Has(Two.q(m), x)) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, k}, Con{Num(Q.times2(3n, x)), st}, ls, St(o, gs, p, m, gr))) ==
    S.At(e, k, Con{S.V(A.Mem.word(x, Two.f(m))), st}, ls, St(o, gs, p, m, gr)) : R.Cfg}:
  plain(fx, e, Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()},
    Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg.far(), Con{Num(Q.times2(3n, x)), st}, St(o, gs, p, m, gr)),
    k, Con{Num(Q.times2(3n, x)), st}, Con{S.V(A.Mem.word(x, Two.f(m))), st}, ls, St(o, gs, p, m, gr), St(o, gs, p, m, gr),
    {==}, labels => results => {==},
    (%K.add.zero(x) : {Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg.far(), Con{Num(Q.times2(3n, x)), st}, St(o, gs, p, m, gr)) == Ex.Wasm.Plain.ok{Con{S.V(A.Mem.word(_, Two.f(m))), st}, St(o, gs, p, m, gr)} : Ex.Wasm.Plain};
     exec.far.load(o, gs, p, m, gr, x, st, few.fits(Two.q(m), hp), has.fits(Two.q(m), x, hp, h), (%Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : A.Has(Two.q(m), _); h : A.Has(Two.q(m), Nat.add(x, 0n))))
     : {Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg.far(), Con{Num(Q.times2(3n, x)), st}, St(o, gs, p, m, gr)) == Ex.Wasm.Plain.ok{Con{S.V(A.Mem.word(x, Two.f(m))), st}, St(o, gs, p, m, gr)} : Ex.Wasm.Plain}))

def far.store(-fx: Ex.Wasm.Fixed, e: S.Env, +o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Two, -gr: List<&2, Bool>, +x: Nat, +v: Word(Nu.n64()),
  -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +hp: A.Few(Two.q(m)), +h: A.Has(Two.q(m), x)) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, k}, Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, ls, St(o, gs, p, m, gr))) ==
    S.At(e, k, st, ls, St(o, gs, p, Two.far(m, A.Mem.set(x, Two.f(m), v)), gr)) : R.Cfg}:
  plain(fx, e, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()},
    Ex.Wasm.exec.store(None{}, C.arg.far(), Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, St(o, gs, p, m, gr)),
    k, Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, st, ls, St(o, gs, p, m, gr), St(o, gs, p, Two.far(m, A.Mem.set(x, Two.f(m), v)), gr),
    {==}, labels => results => {==},
    (%K.add.zero(x) : {Ex.Wasm.exec.store(None{}, C.arg.far(), Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, St(o, gs, p, m, gr)) == Ex.Wasm.Plain.ok{st, St(o, gs, p, Two.far(m, A.Mem.set(_, Two.f(m), v)), gr)} : Ex.Wasm.Plain};
     exec.far.store(o, gs, p, m, gr, x, v, st, few.fits(Two.q(m), hp), has.fits(Two.q(m), x, hp, h), (%Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : A.Has(Two.q(m), _); h : A.Has(Two.q(m), Nat.add(x, 0n))))
     : {Ex.Wasm.exec.store(None{}, C.arg.far(), Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, St(o, gs, p, m, gr)) == Ex.Wasm.Plain.ok{st, St(o, gs, p, Two.far(m, A.Mem.set(x, Two.f(m), v)), gr)} : Ex.Wasm.Plain}))
