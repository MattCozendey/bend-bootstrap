# Facts about Wasm: steps on the memory
# =====================================
#
# St is the store of a module of ours: one memory of p pages with the bytes m,
# the globals gs, the engine's next answers gr to grows, and what never
# changes (Out). The steps of loads, stores and memory.grow, with the indices
# of words as in access.bend.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./num.bend as N
import ./numop.bend as Q
import ./access.bend as A
import ./code.bend as C
import ./run.bend as R
import ./step.bend as S

# The store
# ---------

type Out is Data:
  Out{ts: List<&2, Ex.Wasm.Tab>, es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>, xs: List<&2, Ex.Wasm.Exn>, bits: List<&2, Bool>}

def St(o: Out, gs: List<&2, Sx.Wasm.Value>, p: Nat, m: Mm.Wasm.Bytes, gr: List<&2, Bool>) -> Ex.Wasm.Store:
  match o:
    case Out{ts, es, ds, xs, bits}:
      Ex.Wasm.Store{ts, [A.Pages(p, m)], gs, es, ds, xs, gr, bits}

def st.globals(o: Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, -m: Mm.Wasm.Bytes, -gr: List<&2, Bool>) -> {Ex.Wasm.Store.globals(St(o, gs, p, m, gr)) == gs : List<&2, Sx.Wasm.Value>}:
  match o:
    case Out{_, _, _, _, _}:
      {==}

def st.with_globals(o: Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, -m: Mm.Wasm.Bytes, -gr: List<&2, Bool>, -hs: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.with_globals(St(o, gs, p, m, gr), hs) == St(o, hs, p, m, gr) : Ex.Wasm.Store}:
  match o:
    case Out{_, _, _, _, _}:
      {==}

# the tables do not change
def Out.tables(o: Out) -> List<&2, Ex.Wasm.Tab>:
  match o:
    case Out{ts, _, _, _, _}:
      ts

def st.tables(o: Out, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, -m: Mm.Wasm.Bytes, -gr: List<&2, Bool>) -> {Ex.Wasm.Store.tables(St(o, gs, p, m, gr)) == Out.tables(o) : List<&2, Ex.Wasm.Tab>}:
  match o:
    case Out{_, _, _, _, _}:
      {==}

# Addresses
# ---------

# the number n of 32 bits on the stack
def Num(n: Nat) -> Sx.Wasm.Value:
  S.I(U32.from_nat(n))

def addr(+n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {Ex.Wasm.addr(Num(n)) == N.from(64n, n) : Word(64n)}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Ex.Wasm.addr(S.I(_)) == N.from(64n, n) : Word(64n)}
  N.pad(n, 32n, 32n, h)

# an instruction of the stack and the store alone
def plain(-fx: Ex.Wasm.Fixed, e: S.Env, -i: Sx.Wasm.Instr, -p: Ex.Wasm.Plain, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -su: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -t: Ex.Wasm.Store,
  hi: @-labels: List<&2, Ex.Wasm.Label> -> @-results: Nat -> {Ex.Wasm.step.instr(fx, i, k, labels, results, st, ls, s) == Ex.Wasm.step.plain(p, k, labels, results, ls) : Ex.Wasm.Step},
  h: {p == Ex.Wasm.Plain.ok{su, t} : Ex.Wasm.Plain}) ->
  {R.Cfg.step(fx, S.At(e, Con{i, k}, st, ls, s)) == S.At(e, k, su, ls, t) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.instr(fx, i, k, labels, results, st, ls, s), Ex.Wasm.step.plain(p, k, labels, results, ls), hi(labels, results)) :
        {R.Cfg.stepped(_, callers, cs) == R.Cfg.on{Con{Ex.Wasm.Frame{k, labels, results, su, ls}, callers}, t, cs} : R.Cfg}
      %Equal.sym(Ex.Wasm.Plain, p, Ex.Wasm.Plain.ok{su, t}, h) :
        {R.Cfg.stepped(Ex.Wasm.step.plain(_, k, labels, results, ls), callers, cs) == R.Cfg.on{Con{Ex.Wasm.Frame{k, labels, results, su, ls}, callers}, t, cs} : R.Cfg}
      {==}

# Words
# -----

def exec.load(o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Mm.Wasm.Bytes, -gr: List<&2, Bool>, +x: Nat, +i: Nat, -st: List<&2, Sx.Wasm.Value>,
  +hp: {N.fits(64n, p) == True{} : Bool}, +hx: {N.fits(32n, Q.times2(3n, x)) == True{} : Bool}, +hi: {N.fits(32n, Q.times2(3n, i)) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(x, i), A.Pages.words(p)) == True{} : Bool}) ->
  {Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i))), Con{Num(Q.times2(3n, x)), st}, St(o, gs, p, m, gr)) ==
    Ex.Wasm.Plain.ok{Con{S.V(A.Mem.word(Nat.add(x, i), m)), st}, St(o, gs, p, m, gr)} : Ex.Wasm.Plain}:
  match o:
    case Out{+ts, +es, +ds, +xs, +bits}:
      %Equal.sym(Word(64n), Ex.Wasm.addr(Num(Q.times2(3n, x))), N.from(64n, Q.times2(3n, x)), addr(Q.times2(3n, x), hx)) :
        {Ex.Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, A.Pages(p, m), _, H.W64(0, U32.from_nat(Q.times2(3n, i)))), w => Sx.Wasm.Value.i64{w}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{Con{S.V(A.Mem.word(Nat.add(x, i), m)), st}, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)} : Ex.Wasm.Plain}
      %Equal.sym(Word(64n), H.W64(0, U32.from_nat(Q.times2(3n, i))), N.from(64n, Q.times2(3n, i)), Q.wide(Q.times2(3n, i), hi)) :
        {Ex.Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, A.Pages(p, m), N.from(64n, Q.times2(3n, x)), _), w => Sx.Wasm.Value.i64{w}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{Con{S.V(A.Mem.word(Nat.add(x, i), m)), st}, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)} : Ex.Wasm.Plain}
      Equal.cong(Maybe<&2, Word(64n)>, Ex.Wasm.Plain, r => Ex.Wasm.loaded(64n, r, w => Sx.Wasm.Value.i64{w}, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)),
        Mm.Wasm.Mem.load(8n, A.Pages(p, m), N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i))), Some{A.Mem.word(Nat.add(x, i), m)},
        A.load.word(x, i, p, m, hp, N.fits.more(32n, 32n, Q.times2(3n, x), hx), N.fits.more(32n, 32n, Q.times2(3n, i), hi), h))

def exec.store(o: Out, -gs: List<&2, Sx.Wasm.Value>, +p: Nat, +m: Mm.Wasm.Bytes, -gr: List<&2, Bool>, +x: Nat, +i: Nat, +v: Word(64n), -st: List<&2, Sx.Wasm.Value>,
  +hp: {N.fits(64n, p) == True{} : Bool}, +hx: {N.fits(32n, Q.times2(3n, x)) == True{} : Bool}, +hi: {N.fits(32n, Q.times2(3n, i)) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(x, i), A.Pages.words(p)) == True{} : Bool}) ->
  {Ex.Wasm.exec.store(None{}, C.arg8(U32.from_nat(Q.times2(3n, i))), Con{S.V(v), Con{Num(Q.times2(3n, x)), st}}, St(o, gs, p, m, gr)) ==
    Ex.Wasm.Plain.ok{st, St(o, gs, p, A.Mem.set(Nat.add(x, i), m, v), gr)} : Ex.Wasm.Plain}:
  match o:
    case Out{+ts, +es, +ds, +xs, +bits}:
      %Equal.sym(Word(64n), Ex.Wasm.addr(Num(Q.times2(3n, x))), N.from(64n, Q.times2(3n, x)), addr(Q.times2(3n, x), hx)) :
        {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, A.Pages(p, m), _, H.W64(0, U32.from_nat(Q.times2(3n, i))), v), 0, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{st, St(Out{ts, es, ds, xs, bits}, gs, p, A.Mem.set(Nat.add(x, i), m, v), gr)} : Ex.Wasm.Plain}
      %Equal.sym(Word(64n), H.W64(0, U32.from_nat(Q.times2(3n, i))), N.from(64n, Q.times2(3n, i)), Q.wide(Q.times2(3n, i), hi)) :
        {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, A.Pages(p, m), N.from(64n, Q.times2(3n, x)), _, v), 0, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)) ==
          Ex.Wasm.Plain.ok{st, St(Out{ts, es, ds, xs, bits}, gs, p, A.Mem.set(Nat.add(x, i), m, v), gr)} : Ex.Wasm.Plain}
      Equal.cong(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Plain, r => Ex.Wasm.stored(r, 0, st, St(Out{ts, es, ds, xs, bits}, gs, p, m, gr)),
        Mm.Wasm.Mem.store(8n, A.Pages(p, m), N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i)), v), Some{A.Pages(p, A.Mem.set(Nat.add(x, i), m, v))},
        A.store.word(x, i, p, m, v, hp, N.fits.more(32n, 32n, Q.times2(3n, x), hx), N.fits.more(32n, 32n, Q.times2(3n, i), hi), h))
