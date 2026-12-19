import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Book
import ../../../Wasm/impl.bend as W
import ../../../Eval/impl.bend as Eval
import ../../Machine/routines/prims.bend as Pr
import ../../Cir/module_valid.bend as V
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../need_big.bend as N
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Retrieval/spec.bend as R
import ../Build/columns.bend as C
import ../Build/direct.bend as D
import ../Build/spec.bend as T
import ../Build/result.bend as B
import ../Build/physical.bend as P
import ../Lookup/raw.bend as U
import ../Lookup/proof.bend as H
import ./source.bend as O
import ./epoch.bend as E
import ./bounds.bend as Q
import ./raw.bend as J

import ../Build/source.bend as Sites
import ../Build/sample.bend as Sample
import ../Writer/proof.bend as Writer
import ../Writer/geometry.bend as Geometry
import ../Packed/impl.bend as Packed
import ../Native/impl.bend as Native
import ../../Cir/simulation_memory_bytes.bend as Y

import ./metadata.bend as M
import ./word.bend as X
import ./forest.bend as F

import ./resident.bend as I

import ./certified.bend as Proof
import ../Lookup/compare.bend as Bytes
import ../../Cir/simulation_start_memory.bend as Init
import ../../Cir/simulation_relation.bend as Relation
import ../../Cir/simulation_write_frame.bend as Frame

import ./staging.bend as Stage

import ./parallel.bend as Twin
import ./general.bend as G
import ../Hash/sample.bend as Short
import ../Hash/state.bend as State
import ../Lookup/ready.bend as Ready
import ../Lookup/mismatch.bend as Diff

# Arithmetic only. Each pair of sample addresses must denote a shared
# displacement inside its span. The two memories are unrelated elsewhere.
def offsets(p: D.HashPath, +a: U32, +b: U32, +n: U32) -> Data:
  match p:
    case D.wide{}: S.P2(Twin.offset(U32.to_nat(n), 4n, a, b, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0), U32.add(U32.sub(U32.sub(U32.add(b, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), S.P2(Twin.offset(U32.to_nat(n), 4n, a, b, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 3n)), 0), U32.add(U32.sub(U32.sub(U32.add(b, n), 4), U32.shrn(U32.sub(n, 4), 3n)), 0)), Twin.offset(U32.to_nat(n), 4n, a, b, U32.add(U32.sub(U32.add(a, n), 4), 0), U32.add(U32.sub(U32.add(b, n), 4), 0))))
    case D.pair{}: S.P2(Twin.offset(U32.to_nat(n), 4n, a, b, U32.add(a, 0), U32.add(b, 0)), Twin.offset(U32.to_nat(n), 4n, a, b, U32.add(U32.sub(U32.add(a, n), 4), 0), U32.add(U32.sub(U32.add(b, n), 4), 0)))
    case D.triple{}: S.P2(Twin.offset(U32.to_nat(n), 1n, a, b, U32.add(a, 0), U32.add(b, 0)), S.P2(Twin.offset(U32.to_nat(n), 1n, a, b, U32.add(U32.sub(U32.add(a, n), 1), 0), U32.add(U32.sub(U32.add(b, n), 1), 0)), Twin.offset(U32.to_nat(n), 1n, a, b, U32.add(a, 1), U32.add(b, 1))))
    case D.short{}: S.P2(Twin.offset(U32.to_nat(n), 1n, a, b, U32.add(a, 0), U32.add(b, 0)), Twin.offset(U32.to_nat(n), 1n, a, b, U32.add(U32.sub(U32.add(a, n), 1), 0), U32.add(U32.sub(U32.add(b, n), 1), 0)))
    case D.zero{}: Unit

def congruent(p: D.HashPath, +d: U32, +pg: U32, +q: U32, +m: W.Wasm.Bytes, +v: W.Wasm.Bytes, +a: U32, +b: U32, +n: U32,
  +same: {Relation.RB(U32.to_nat(n), m, a) == Relation.RB(U32.to_nat(n), v, b) : List<&2, Word(8n)>},
  h: offsets(p, a, b, n)) -> {Short.hash(d, pg, m, a, n, p) == Short.hash(d, q, v, b, n, p) : U32}:
  match p:
    case D.wide{}:
      (h0, (h1, h2)) = h
      +e0 = Twin.word(U32.to_nat(n), m, v, a, b, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0), U32.add(U32.sub(U32.sub(U32.add(b, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0), same, h0)
      +e1 = Twin.word(U32.to_nat(n), m, v, a, b, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 3n)), 0), U32.add(U32.sub(U32.sub(U32.add(b, n), 4), U32.shrn(U32.sub(n, 4), 3n)), 0), same, h1)
      +e2 = Twin.word(U32.to_nat(n), m, v, a, b, U32.add(U32.sub(U32.add(a, n), 4), 0), U32.add(U32.sub(U32.add(b, n), 4), 0), same, h2)
      %e0 : {Short.hash(d, pg, m, a, n, D.wide{}) == U32.add(U32.add(U32.add(U32.add(_, U32.shln(_, 8n)), Packed.load(v, U32.add(U32.sub(U32.sub(U32.add(b, n), 4), U32.shrn(U32.sub(n, 4), 3n)), 0))), U32.shln(U32.add(U32.add(_, U32.shln(_, 8n)), Packed.load(v, U32.add(U32.sub(U32.sub(U32.add(b, n), 4), U32.shrn(U32.sub(n, 4), 3n)), 0))), 4n)), Packed.load(v, U32.add(U32.sub(U32.add(b, n), 4), 0))) : U32}
      %e1 : {Short.hash(d, pg, m, a, n, D.wide{}) == U32.add(U32.add(U32.add(U32.add(Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), U32.shln(Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), 8n)), _), U32.shln(U32.add(U32.add(Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), U32.shln(Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), 8n)), _), 4n)), Packed.load(v, U32.add(U32.sub(U32.add(b, n), 4), 0))) : U32}
      %e2 : {Short.hash(d, pg, m, a, n, D.wide{}) == U32.add(U32.add(U32.add(U32.add(Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), U32.shln(Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), 8n)), Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 3n)), 0))), U32.shln(U32.add(U32.add(Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), U32.shln(Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n)), 0)), 8n)), Packed.load(m, U32.add(U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 3n)), 0))), 4n)), _) : U32}
      {==}
    case D.pair{}:
      (h0, h1) = h
      +e0 = Twin.word(U32.to_nat(n), m, v, a, b, U32.add(a, 0), U32.add(b, 0), same, h0)
      +e1 = Twin.word(U32.to_nat(n), m, v, a, b, U32.add(U32.sub(U32.add(a, n), 4), 0), U32.add(U32.sub(U32.add(b, n), 4), 0), same, h1)
      %e0 : {Short.hash(d, pg, m, a, n, D.pair{}) == U32.add(U32.add(_, U32.shln(_, 5n)), Packed.load(v, U32.add(U32.sub(U32.add(b, n), 4), 0))) : U32}
      %e1 : {Short.hash(d, pg, m, a, n, D.pair{}) == U32.add(U32.add(Packed.load(m, U32.add(a, 0)), U32.shln(Packed.load(m, U32.add(a, 0)), 5n)), _) : U32}
      {==}
    case D.triple{}:
      (h0, (h1, h2)) = h
      +e0 = Twin.octet(U32.to_nat(n), m, v, a, b, U32.add(a, 0), U32.add(b, 0), same, h0)
      +e1 = Twin.octet(U32.to_nat(n), m, v, a, b, U32.add(U32.sub(U32.add(a, n), 1), 0), U32.add(U32.sub(U32.add(b, n), 1), 0), same, h1)
      +e2 = Twin.octet(U32.to_nat(n), m, v, a, b, U32.add(a, 1), U32.add(b, 1), same, h2)
      %e0 : {Short.hash(d, pg, m, a, n, D.triple{}) == U32.add(U32.add(U32.shln(Sd.Byte.to_u32(_), 8n), Sd.Byte.to_u32(Y.R8(v, U32.add(U32.sub(U32.add(b, n), 1), 0)))), U32.shln(Sd.Byte.to_u32(Y.R8(v, U32.add(b, 1))), 16n)) : U32}
      %e1 : {Short.hash(d, pg, m, a, n, D.triple{}) == U32.add(U32.add(U32.shln(Sd.Byte.to_u32(Y.R8(m, U32.add(a, 0))), 8n), Sd.Byte.to_u32(_)), U32.shln(Sd.Byte.to_u32(Y.R8(v, U32.add(b, 1))), 16n)) : U32}
      %e2 : {Short.hash(d, pg, m, a, n, D.triple{}) == U32.add(U32.add(U32.shln(Sd.Byte.to_u32(Y.R8(m, U32.add(a, 0))), 8n), Sd.Byte.to_u32(Y.R8(m, U32.add(U32.sub(U32.add(a, n), 1), 0)))), U32.shln(Sd.Byte.to_u32(_), 16n)) : U32}
      {==}
    case D.short{}:
      (h0, h1) = h
      +e0 = Twin.octet(U32.to_nat(n), m, v, a, b, U32.add(a, 0), U32.add(b, 0), same, h0)
      +e1 = Twin.octet(U32.to_nat(n), m, v, a, b, U32.add(U32.sub(U32.add(a, n), 1), 0), U32.add(U32.sub(U32.add(b, n), 1), 0), same, h1)
      %e0 : {Short.hash(d, pg, m, a, n, D.short{}) == U32.add(U32.add(U32.shln(Sd.Byte.to_u32(_), 8n), Sd.Byte.to_u32(Y.R8(v, U32.add(U32.sub(U32.add(b, n), 1), 0)))), 0) : U32}
      %e1 : {Short.hash(d, pg, m, a, n, D.short{}) == U32.add(U32.add(U32.shln(Sd.Byte.to_u32(Y.R8(m, U32.add(a, 0))), 8n), Sd.Byte.to_u32(_)), 0) : U32}
      {==}
    case D.zero{}: {==}

def built(p: D.HashPath, +d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) ->
  {Short.bucket(d, pg, m, T.start(d, at, m), Sample.size(d, at, m), p) == D.bucket(d, pg, at, prev, m, p) : U32}:
  match p:
    case D.wide{}: {==}
    case D.pair{}: {==}
    case D.triple{}: {==}
    case D.short{}: {==}
    case D.zero{}: {==}

def home(+p: D.HashPath, +im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +m: W.Wasm.Bytes, +a: U32, +n: U32, +pg: U32, h: G.test(p, im, k, w), os: offsets(p, H.scratch(im), a, n),
  +span: {Relation.RB(U32.to_nat(n), m, a) == k : List<&2, Word(8n)>}) ->
  {G.address(p, im, k) == Short.bucket(R.stride(im), pg, m, a, n, p) : U32}:
  ((_, (fit, _)), _) = h
  +s = H.scratch(im)
  +v = H.temp(im, k)
  +d = R.stride(im)
  +q = Ready.pages(im)
  +l = List.length(&2, Word(8n), k)
  +len : {l == U32.to_nat(n) : Nat} = (%span : {List.length(&2, Word(8n), _) == U32.to_nat(n) : Nat}
    Diff.size(U32.to_nat(n), m, a))
  +eq = Equal.trans(U32, U32.from_nat(l), U32.from_nat(U32.to_nat(n)), n,
    Equal.cong(Nat, U32, z => U32.from_nat(z), l, U32.to_nat(n), len), Z.from.to(n))
  +same : {Relation.RB(U32.to_nat(n), v, s) == Relation.RB(U32.to_nat(n), m, a) : List<&2, Word(8n)>} =
    (%Equal.sym(List<&2, Word(8n)>, Relation.RB(U32.to_nat(n), m, a), k, span) :
      {Relation.RB(U32.to_nat(n), v, s) == _ : List<&2, Word(8n)>}
     %len : {Relation.RB(_, v, s) == k : List<&2, Word(8n)>}
     Init.rb.wb(k, s, R.bytes(im), U32.to_nat(s), {==}, w, hw, fit))
  %Equal.sym(U32, U32.from_nat(l), n, eq) : {Short.bucket(d, q, v, s, _, p) == Short.bucket(d, pg, m, a, n, p) : U32}
  Equal.cong(U32, U32, z => State.mix(d, z, n), Short.hash(d, q, v, s, n, p), Short.hash(d, pg, m, a, n, p),
    congruent(p, d, q, pg, v, m, s, a, n, same, os))

# Every byte can be read in the low lane of a word clear of the mutable columns.
def safe(n: Nat, +w: Nat, +d: U32, +a: U32) -> Data:
  S.P2(N.Le(Geometry.base(d, 10n), U32.to_nat(a)), N.Le(3n+Nat.add(n, U32.to_nat(a)), w))

def step(+t: Nat, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +a: U32, h: safe(1n+t, w, d, a)) ->
  S.P2(Stage.safe(w, d, a), safe(t, w, d, U32.inc(a))):
  (+lo, hi) = h
  +x = U32.to_nat(a)
  +end = Nat.add(t, x)
  +top : N.Le(4n+end, w) = hi
  +fits = N.le_trans(4n+x, 4n+end, w, N.le_add_l(t, x), top)
  +small = N.le_trans(2n+x, 4n+x, w, N.le_succ(x, 1n+x, N.le_succ(x, x, N.le_refl(x))), fits)
  +inc = Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+x, Init.inc.eq(a, x, {==}, w, hw, small))
  ((lo, fits), (%inc : S.P2(N.Le(Geometry.base(d, 10n), _), N.Le(3n+Nat.add(t, _), w))
    (N.le_succ(Geometry.base(d, 10n), x, lo), (%Equal.sym(Nat, Nat.add(t, 1n+x), 1n+end, N.add_succ_r(t, x)) :
      N.Le(3n+_, w)
      top))))

def low(+m: W.Wasm.Bytes, +v: W.Wasm.Bytes, +a: U32, eq: {Packed.load(m, a) == Packed.load(v, a) : U32}) ->
  {Y.R8(m, a) == Y.R8(v, a) : Word(8n)}:
  %Bytes.load(m, a) : {U.leading(_) == Y.R8(v, a) : Word(8n)}
  %Bytes.load(v, a) : {U.leading(Bytes.octets(Packed.load(m, a))) == U.leading(_) : Word(8n)}
  Equal.cong(U32, Word(8n), z => U.leading(Bytes.octets(z)), Packed.load(m, a), Packed.load(v, a), eq)

def stable(n: Nat, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +paths: List<&2, D.HashPath>, +d: U32, +pg: U32,
  +end: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +shape: C.shape(d),
  +off: Sites.offsets(paths, d, pg, end, prev, m), h: safe(n, w, d, a)) ->
  {Relation.RB(n, P.finish(paths, d, pg, end, prev, m), a) == Relation.RB(n, m, a) : List<&2, Word(8n)>}:
  match n:
    case 0n: {==}
    case 1n++t:
      +both = step(t, w, hw, d, a, h)
      +head = U.fst(Stage.safe(w, d, a), safe(t, w, d, U32.inc(a)), both)
      +tail = U.snd(Stage.safe(w, d, a), safe(t, w, d, U32.inc(a)), both)
      +out = P.finish(paths, d, pg, end, prev, m)
      Init.cons.cong(Word(8n), Y.R8(out, a), Y.R8(m, a), Relation.RB(t, out, U32.inc(a)), Relation.RB(t, m, U32.inc(a)),
        low(out, m, a, Stage.stable(w, hw, paths, d, pg, end, prev, m, a, shape, off, head)),
        stable(t, w, hw, paths, d, pg, end, prev, m, U32.inc(a), shape, off, tail))

def input(+im: R.Epoch, paths: List<&2, D.HashPath>, es: List<&2, R.Change<im>>, +w: Nat,
  +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match paths es:
    case Nil{} Nil{}: Unit
    case Con{+p, rest} Con{R.Change.insert{+e}, more}:
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      +k = R.name(R.body(im, e))
      +a = T.start(d, at, m)
      +n = Sample.size(d, at, m)
      S.P2({T.row(at) == L.index(im, e) : U32}, S.P2(G.test(p, im, k, w),
        S.P2(offsets(p, H.scratch(im), a, n), S.P2(safe(U32.to_nat(n), w, d, a),
          S.P2({Relation.RB(U32.to_nat(n), m, a) == k : List<&2, Word(8n)>},
            input(im, rest, more, w, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, p)))))))
    case _ _: Empty

def prove(+im: R.Epoch, +paths: List<&2, D.HashPath>, +es: List<&2, R.Change<im>>, +w: Nat,
  +hw: {w == Z.H.W(32n) : Nat}, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes, +shape: C.shape(R.stride(im)),
  +eq: {R.bytes(im) == P.finish(paths, R.stride(im), pg, end, prev, m) : W.Wasm.Bytes},
  +off: Sites.offsets(paths, R.stride(im), pg, end, prev, m),
  h: input(im, paths, es, w, pg, end, prev, m)) -> G.input(im, paths, es, w, pg, end, prev, m):
  match paths es:
    case Nil{} Nil{}: Unit{}
    case Con{+p, +rest} Con{R.Change.insert{+e}, +more}:
      (_, (_, (_, tail))) = off
      (row, (+read, (os, (bounds, (+span, entries))))) = h
      +d = R.stride(im)
      +at = U32.sub(end, 4)
      +a = T.start(d, at, m)
      +n = Sample.size(d, at, m)
      +k = R.name(R.body(im, e))
      +out = P.finish(p <> rest, d, pg, end, prev, m)
      (row, (read,
        (Equal.trans(U32, G.address(p, im, k), Short.bucket(d, pg, m, a, n, p), D.bucket(d, pg, at, prev, m, p),
          home(p, im, k, w, hw, m, a, n, pg, read, os, span), built(p, d, pg, at, prev, m)),
          ((%Equal.sym(W.Wasm.Bytes, R.bytes(im), out, eq) :
             {W.Wasm.read.bytes(U32.to_nat(n), _, a) == k : List<&2, Word(8n)>}
            %Equal.sym(List<&2, Word(8n)>, W.Wasm.read.bytes(U32.to_nat(n), out, a), Relation.RB(U32.to_nat(n), out, a),
              Frame.rb.read(U32.to_nat(n), out, a)) : {_ == k : List<&2, Word(8n)>}
            Equal.trans(List<&2, Word(8n)>, Relation.RB(U32.to_nat(n), out, a), Relation.RB(U32.to_nat(n), m, a), k,
              stable(U32.to_nat(n), w, hw, p <> rest, d, pg, end, prev, m, a, shape, off, bounds), span)),
            prove(im, rest, more, w, hw, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, p), shape, eq, tail, entries)))))
    case Nil{} Con{_, _}: h
    case Con{_, _} Nil{}: h
    case Con{_, _} Con{R.Change.delete{_}, _}: h
    case Con{_, _} Con{R.Change.replace{_}, _}: h

def lookup(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +d: U32, +pg: U32, +scratch: U32, +budget: Nat,
  +ds: List<&2, Book.Def>, +end: U32, +ws: List<&2, L.Store>, +paths: List<&2, D.HashPath>,
  +xs: List<&2, R.Entry<P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths)>>,
  +key: List<&2, Word(8n)>, +fuel: Nat, +shape: C.shape(d), +staged: E.staged(width, hw, d, ws),
  +limit: Q.inclusive(d, end), +guards: D.direct(paths, d, pg, end, 0, J.start(ws)),
  enough: N.Le(T.cost(D.rounds(paths, d, pg, end, 0, J.start(ws))), fuel),
  +path: D.HashPath, query: G.test(path, P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), key, width),
  entries: input(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), paths,
    L.seed(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs, []), width, pg, end, 0, J.start(ws))) ->
  B.result(B.execute(d, False{}, pg, end, J.start(ws), fuel), d, False{}, scratch, budget, ds, key,
    Eval.Book.get(R.book(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs), key)):
  +m = J.start(ws)
  +im = P.image(d, pg, scratch, budget, ds, end, m, paths)
  +off = O.offsets(width, hw, paths, d, pg, end, ws, shape, staged, limit, guards)
  G.lookup(width, hw, d, pg, scratch, budget, ds, end, ws, paths, xs, key, fuel, shape, staged, limit, guards,
    enough, path, query, prove(im, paths, L.seed(im, xs, []), width, hw, pg, end, 0, m, shape, {==}, off, entries))
