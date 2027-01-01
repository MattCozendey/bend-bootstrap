import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as L
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/awake.bend as Aw
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ./step.bend as Sp
import ./refs.bend as Rf

# Inv preservation across memory, array, register, local, alt, and call-stack writes
# ==================================================================================

# Helper: writing to buffer b0 != 0 preserves Aw.Calm, Counts, Calls
# ------------------------------------------------------------------

def calm.put.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +two: U32,
  +p: W.Put(m, b0, j0, l0, h0, m2), +hb0: {U32.is_eq(0, b0) == False{} : Bool}, +hb3: {U32.is_eq(3, b0) == False{} : Bool},
  h: Aw.Calm(m, two)) -> Aw.Calm(m2, two):
  (bg, h1) = h
  (r0, h2) = h1
  (r1, r4) = h2
  (Lo.big.move(m, m2, bg, W.puts.size(m, b0, j0, l0, h0, m2, 0, p)),
   (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 0), Me.Read(m, 0, 0), Some{0},
     W.puts.other(m, b0, j0, l0, h0, m2, 0, 0, p, St.apart.buf(b0, j0, 0, 0, hb0), St.apart.buf(b0, U32.add(j0, 1), 0, 0, hb0)), r0),
    (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 1), Me.Read(m, 0, 1), Some{0},
     W.puts.other(m, b0, j0, l0, h0, m2, 0, 1, p, St.apart.buf(b0, j0, 0, 1, hb0), St.apart.buf(b0, U32.add(j0, 1), 0, 1, hb0)), r1),
     Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{two},
      W.puts.other(m, b0, j0, l0, h0, m2, 3, 4, p, St.apart.buf(b0, j0, 3, 4, hb3), St.apart.buf(b0, U32.add(j0, 1), 3, 4, hb3)), r4))))

def counts.put.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +b: U32, +i: Nat, +pg: Nat,
  +p: W.Put(m, b0, j0, l0, h0, m2), +hb0: {U32.is_eq(0, b0) == False{} : Bool}, h: St.Counts(m, b, i, pg)) ->
  St.Counts(m2, b, i, pg):
  (+q, h1) = h
  (le, h2) = h1
  (lt, h3) = h2
  (sz, h4) = h3
  (hp, hq) = h4
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, b0, j0, l0, h0, m2, b, p), sz),
    (St.holds.put.other(m, b0, j0, l0, h0, m2, 0, St.At(i), U32.from_nat(pg), 0, p,
      St.apart.buf(b0, j0, 0, St.At(i), hb0), St.apart.buf(b0, U32.add(j0, 1), 0, St.At(i), hb0),
      St.apart.buf(b0, j0, 0, U32.add(St.At(i), 1), hb0), St.apart.buf(b0, U32.add(j0, 1), 0, U32.add(St.At(i), 1), hb0), hp),
     St.holds.put.other(m, b0, j0, l0, h0, m2, 0, St.At(1n+i), U32.from_nat(q), 0, p,
      St.apart.buf(b0, j0, 0, St.At(1n+i), hb0), St.apart.buf(b0, U32.add(j0, 1), 0, St.At(1n+i), hb0),
      St.apart.buf(b0, j0, 0, U32.add(St.At(1n+i), 1), hb0), St.apart.buf(b0, U32.add(j0, 1), 0, U32.add(St.At(1n+i), 1), hb0), hq))))))

def calls.put.buf(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +b0: U32, +j0: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, b0, j0, l0, h0, m2), +hb0: {U32.is_eq(0, b0) == False{} : Bool}, h: Fr.Calls(cs, n, top, m)) ->
  Fr.Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Fr.Saved, rest)
      ((hwle,
        (St.holds.put.other(m, b0, j0, l0, h0, m2, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fr.Fp(d, top, bank)), p,
          St.apart.buf(b0, j0, 0, St.At(Nat.add(32n, d)), hb0), St.apart.buf(b0, U32.add(j0, 1), 0, St.At(Nat.add(32n, d)), hb0),
          St.apart.buf(b0, j0, 0, U32.add(St.At(Nat.add(32n, d)), 1), hb0), St.apart.buf(b0, U32.add(j0, 1), 0, U32.add(St.At(Nat.add(32n, d)), 1), hb0), hh),
         St.words.put.buf(ws, m, b0, j0, l0, h0, m2, n, 0, Fr.Fp(d, top, bank), p, hb0, hw))),
       calls.put.buf(rest, n, top, m, b0, j0, l0, h0, m2, p, hb0, more))

# Mem.get(Wds.set(ws, 2+a, w), 1n) == Mem.get(ws, 1n)
def mem.get.set.gt1(ws: List<&2, Nt.Wd>, a: Nat, +w: Nt.Wd) ->
  {Nt.Mem.get(Nt.Wds.set(ws, 2n+a, w), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      {==}

# Fits of q from Counts's `Nat.is_lt(q, 65536n)`
def le.half(x: Nat, y: Nat, h: L.Le(1n+Nat.double(x), Nat.double(y))) -> L.Le(1n+x, y):
  match x y h:
    case 0n 0n h0:
      h0
    case 0n 1n+q _:
      L.le([q], [], L.C{1n}, L.P{L.C{1n}, L.V{0n}}, {==})
    case 1n+_ 0n h0:
      h0
    case 1n+p 1n+q h0:
      le.half(p, q, h0)

def half.split.succ(b: Bool, +h: Nat) -> {2n+Q.bit(b, h) == Q.bit(b, 1n+h) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def half.split.go(+p: Nat, h: Sigma<&2, &2, Bool, b => {p == Q.bit(b, Q.half(p)) : Nat}>) ->
  Sigma<&2, &2, Bool, b => {2n+p == Q.bit(b, 1n+Q.half(p)) : Nat}>:
  (+b, e) = h
  (b, Equal.trans(Nat, 2n+p, 2n+Q.bit(b, Q.half(p)), Q.bit(b, 1n+Q.half(p)),
    Equal.cong(Nat, Nat, x => 2n+x, p, Q.bit(b, Q.half(p)), e), half.split.succ(b, Q.half(p))))

def half.split(n: Nat) -> Sigma<&2, &2, Bool, b => {n == Q.bit(b, Q.half(n)) : Nat}>:
  match n:
    case 0n:
      (False{}, {==})
    case 1n+0n:
      (True{}, {==})
    case 1n+(1n++p):
      half.split.go(p, half.split(p))

def lt.fits.zero(n: Nat, h: L.Le(1n+n, 1n)) -> {N.fits(0n, n) == True{} : Bool}:
  match n h:
    case 0n _:
      {==}
    case 1n+p h0:
      K.ff({N.fits(0n, 1n+p) == True{} : Bool}, h0)

def lt.fits.step(b: Bool, +p: Nat, +n: Nat, h1: L.Le(1n+n, Nat.double(Q.times2(p, 1n))),
  +eh: {n == Q.bit(b, Q.half(n)) : Nat},
  rec: @+k: Nat -> L.Le(1n+k, Q.times2(p, 1n)) -> {N.fits(p, k) == True{} : Bool}) ->
  {N.fits(1n+p, n) == True{} : Bool}:
  match b eh:
    case False{} +eh0:
      +le : L.Le(1n+Q.half(n), Q.times2(p, 1n)) =
        le.half(Q.half(n), Q.times2(p, 1n), (%eh0 : L.Le(1n+_, Nat.double(Q.times2(p, 1n))); h1))
      %Equal.sym(Nat, n, Nat.double(Q.half(n)), eh0) : {N.fits(1n+p, _) == True{} : Bool}
      Q.fits.double(Q.half(n), p, rec(Q.half(n))(le))
    case True{} +eh0:
      +h2 : L.Le(1n+Nat.double(Q.half(n)), Nat.double(Q.times2(p, 1n))) =
        L.le([Nat.double(Q.half(n)), Nat.double(Q.times2(p, 1n))], [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, ((%eh0 : L.Le(1n+_, Nat.double(Q.times2(p, 1n))); h1), {==}))
      +le = le.half(Q.half(n), Q.times2(p, 1n), h2)
      %Equal.sym(Nat, n, 1n+Nat.double(Q.half(n)), eh0) : {N.fits(1n+p, _) == True{} : Bool}
      Q.fits.bit(True{}, Q.half(n), p, rec(Q.half(n))(le))

def lt.fits.step.of(+p: Nat, +n: Nat, h1: L.Le(1n+n, Nat.double(Q.times2(p, 1n))),
  sp: Sigma<&2, &2, Bool, b => {n == Q.bit(b, Q.half(n)) : Nat}>,
  rec: @+k: Nat -> L.Le(1n+k, Q.times2(p, 1n)) -> {N.fits(p, k) == True{} : Bool}) ->
  {N.fits(1n+p, n) == True{} : Bool}:
  (+b, eh) = sp
  lt.fits.step(b, p, n, h1, eh, rec)

def lt.fits.of(w: Nat, +n: Nat, h: L.Le(1n+n, Q.times2(w, 1n))) -> {N.fits(w, n) == True{} : Bool}:
  match w h:
    case 0n h0:
      lt.fits.zero(n, h0)
    case 1n++p h0:
      +e = Q.times2.out(p, 1n)
      +h1 : L.Le(1n+n, Nat.double(Q.times2(p, 1n))) = (%Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Q.times2(1n+p, 1n), e) : L.Le(1n+n, _); h0)
      lt.fits.step.of(p, n, h1, half.split(n), +k => hk => lt.fits.of(p, k, hk))

# Writing to buffer 1 (cells) at slot 2+a updates Nt.State's ws
# -------------------------------------------------------------

def inv.put.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +p: W.Put(m, 1, St.At(2n+a), lo, hi, m2),
  +ha: L.Le(1n+(2n+a), Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, 2n+a, w), gs, pg, cap, ok}, vs, cs, bank, m2):
  (hcalm, (hroom, ((hgs, (hmem, ((+q, (+hle_pq, (+hlt_q, (+hsz, (hcp, hcq))))), harr))), (hvs, hcalls)))) = hinv
  +fq : {N.fits(16n, q) == True{} : Bool} =
    lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : L.Le(1n+(2n+a), Q.times2(13n, q)) =
    K.le.trans(1n+(2n+a), Q.times2(13n, pg), Q.times2(13n, q), ha,
      (%Fr.mul.times2(13n, pg) : L.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : L.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hsz2 : {W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 1, St.At(2n+a), lo, hi, m2, 1, p), hsz)
  +p0 : W.Put(m, 1, St.At(Nat.add(2n+a, 0n)), lo, hi, m2) = (%Equal.sym(Nat, Nat.add(2n+a, 0n), 2n+a, K.add.zero(2n+a)) : W.Put(m, 1, St.At(_), lo, hi, m2); p)
  +hle_q0 : L.Le(1n+Nat.add(2n+a, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(2n+a, 0n), 2n+a, K.add.zero(2n+a)) : L.Le(1n+_, Q.times2(13n, q)); hle_q)
  +hws0 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), 0n)) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, ws), 0n), List.length(&2, Nt.Wd, ws), K.add.zero(List.length(&2, Nt.Wd, ws))) : {N.fits(31n, _) == True{} : Bool}; hws)
  +harr2 : St.Arrays(Nt.Mem.get(Nt.Wds.set(ws, 2n+a, w), Nt.Flat.at()), n, m2) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, 2n+a, w), Nt.Flat.at()), Nt.Mem.get(ws, Nt.Flat.at()), mem.get.set.gt1(ws, a, w)) : St.Arrays(_, n, m2);
     St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
       +fws => fa => St.words.put.buf(fws, m, 1, St.At(2n+a), lo, hi, m2, n, 2, 0n, p, {==}, fa),
       +fpg => fc => counts.put.buf(m, 1, St.At(2n+a), lo, hi, m2, 2, 18n, fpg, p, {==}, fc)))
  (calm.put.buf(m, 1, St.At(2n+a), lo, hi, m2, two, p, {==}, {==}, hcalm),
   (Fr.room.put(m, 1, St.At(2n+a), lo, hi, m2, top, p, hroom),
    ((St.words.put.buf(gs, m, 1, St.At(2n+a), lo, hi, m2, n, 0, 8n, p, {==}, hgs),
      (Rf.words.put.set(ws, 2n+a, m, 1, q, lo, hi, m2, n, w, 0n, p0, hsz2, fq, hle_q0, hws0, hr, hmem),
       (counts.put.buf(m, 1, St.At(2n+a), lo, hi, m2, 1, 16n, pg, p, {==}, (q, (hle_pq, (hlt_q, (hsz, (hcp, hcq)))))),
        harr2))),
     (St.words.put.buf(vs, m, 1, St.At(2n+a), lo, hi, m2, n, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), p, {==}, hvs),
      calls.put.buf(cs, n, top, m, 1, St.At(2n+a), lo, hi, m2, p, {==}, hcalls)))))

# Writing to buffer 0 at alt-bank slot Alt(sp, top, bank) + i preserves Inv
# -------------------------------------------------------------------------

def words.disjoint.alt(+vs: List<&2, Nt.Wd>, +sp: Nat, +top: Nat, bank: Bool, +i: Nat,
  +m: Mm.Buffers, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums,
  +p: W.Put(m, 0, St.At(Nat.add(Fr.Alt(sp, top, bank), i)), l0, h0, m2),
  +hk: {N.fits(31n, Nat.add(Fr.Alt(sp, top, bank), i)) == True{} : Bool},
  +hfp_fit: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(sp, top, bank))) == True{} : Bool},
  +hvs: L.Le(List.length(&2, Nt.Wd, vs), top),
  +hi: L.Le(1n+i, top),
  h: St.Words(vs, n, m, 0, Fr.Fp(sp, top, bank))) -> St.Words(vs, n, m2, 0, Fr.Fp(sp, top, bank)):
  match bank:
    case False{}:
      # Fp = Base, Alt = Base + top; k = Base + top + i >= len(vs) + Base
      +hle = L.le([List.length(&2, Nt.Wd, vs), top, Fr.Base(sp, top), i], [L.F{L.V{0n}, L.V{1n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}, (hvs, {==}))
      St.words.put.above(vs, m, 0, Nat.add(Nat.add(Fr.Base(sp, top), top), i), l0, h0, m2, n, Fr.Base(sp, top), p, hk, hle, h)
    case True{}:
      # Fp = Base + top, Alt = Base; 1 + Base + i <= Base + top
      +hlt = L.le([Fr.Base(sp, top), i, top], [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{0n}, L.V{2n}}, (hi, {==}))
      Rf.words.put.below(vs, m, 0, Nat.add(Fr.Base(sp, top), i), l0, h0, m2, n, Nat.add(Fr.Base(sp, top), top), p, hk, hfp_fit, hlt, h)

def alt.ge.base(+sp: Nat, +top: Nat, bank: Bool) -> L.Le(Fr.Base(sp, top), Fr.Alt(sp, top, bank)):
  match bank:
    case False{}:
      L.le([Fr.Base(sp, top), top], [], L.V{0n}, L.P{L.V{0n}, L.V{1n}}, {==})
    case True{}:
      K.le.refl(Fr.Base(sp, top))

def alt.lt.end(+sp: Nat, +top: Nat, bank: Bool, +i: Nat, hsp: L.Le(1n+sp, 16n), hi: L.Le(1n+i, top)) ->
  L.Le(1n+Nat.add(Fr.Alt(sp, top, bank), i), Fr.Frame.end(top)):
  match bank:
    case False{}:
      Fr.local.lt.end(sp, top, True{}, i, hsp, hi)
    case True{}:
      Fr.local.lt.end(sp, top, False{}, i, hsp, hi)

# LAW: writing to buffer 0 at Alt(sp, top, bank) + i preserves the entire Inv
def inv.put.alt(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +l0: U32, +h0: U32,
  +p: W.Put(m, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), i)), l0, h0, m2),
  +hsp: L.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hgs: L.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: L.Le(List.length(&2, Nt.Wd, vs), top),
  +hi: L.Le(1n+i, top),
  hinv: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Sp.Inv(n, top, two, s, vs, cs, bank, m2):
  (hcalm, (+hroom, (his, (hwords, hcalls)))) = hinv
  +sp = List.length(&2, Fr.Saved, cs)
  +k = Nat.add(Fr.Alt(sp, top, bank), i)
  +hk = Fr.room.fits(m, top, k, hroom, alt.lt.end(sp, top, bank, i, hsp, hi))
  +hbase = alt.ge.base(sp, top, bank)
  +h64 = L.le([Fr.Base(sp, top), Fr.Alt(sp, top, bank), Nat.mul(sp, Nat.double(top))], [L.F{L.P{L.C{64n}, L.V{2n}}, L.V{1n}}], L.C{64n}, L.V{1n}, (hbase, {==}))
  +hge6 = L.le([Fr.Alt(sp, top, bank), i], [L.F{L.C{64n}, L.V{0n}}], L.C{6n}, L.P{L.V{0n}, L.V{1n}}, (h64, {==}))
  +hge20 = L.le([Fr.Alt(sp, top, bank), i], [L.F{L.C{64n}, L.V{0n}}], L.C{20n}, L.P{L.V{0n}, L.V{1n}}, (h64, {==}))
  +hregs = L.le([List.length(&2, Nt.Wd, St.State.regs(s)), Fr.Alt(sp, top, bank), i], [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{64n}, L.V{1n}}], L.P{L.V{0n}, L.C{8n}}, L.P{L.V{1n}, L.V{2n}}, (hgs, (h64, {==})))
  +hsp16 = L.le([sp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.V{0n}, L.C{16n}, (hsp, {==}))
  +hbk = L.le([Fr.Base(sp, top), Fr.Alt(sp, top, bank), i], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.V{1n}, L.V{2n}}, (hbase, {==}))
  +hend = L.le([List.length(&2, Nt.Wd, vs), top, Fr.Fp(sp, top, bank), Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.P{L.C{64n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{64n}, L.V{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), {==}))))
  +hfp_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(sp, top, bank)), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  (St.calm.put.ctl(m, k, l0, h0, m2, two, p, hk, hge6, hcalm),
   (Fr.room.put(m, 0, St.At(k), l0, h0, m2, top, p, hroom),
    (St.is.put.ctl(m, k, l0, h0, m2, n, s, p, hk, hge20, hregs, his),
     (words.disjoint.alt(vs, sp, top, bank, i, m, l0, h0, m2, n, p, hk, hfp_fit, hvs, hi, hwords),
      Fr.calls.put.above(cs, n, top, m, k, l0, h0, m2, p, hk, hsp16, hbk, hcalls)))))

# Return alt-bank algebra: 2*Base(d, top) + top - Fp(d, top, bank) == Alt(d, top, bank)
# -------------------------------------------------------------------------------------

def u32.mul.nat(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}) ->
  {U32.mul(U32.from_nat(a), U32.from_nat(b)) == Gr.U(Nat.mul(a, b)) : U32}:
  %Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {U32.mul(_, U32.from_nat(b)) == Gr.U(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(b), Gr.U(b), N.u32.from(b)) : {U32.mul(Gr.U(a), _) == Gr.U(Nat.mul(a, b)) : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, N.from(32n, a), N.from(32n, b)), N.from(32n, Nat.mul(a, b)),
    Su.mul(32n, a, b, ha))

def return.alt.bank(bank: Bool, +d: Nat, +top: Nat) ->
  {U32.sub(U32.add(U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))), Gr.U(top)), U32.from_nat(Fr.Fp(d, top, bank))) ==
    U32.from_nat(Fr.Alt(d, top, bank)) : U32}:
  match bank:
    case False{}:
      %Equal.sym(U32, U32.from_nat(Fr.Base(d, top)), Gr.U(Fr.Base(d, top)), N.u32.from(Fr.Base(d, top))) :
        {U32.sub(U32.add(U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))), Gr.U(top)), _) == U32.from_nat(Nat.add(Fr.Base(d, top), top)) : U32}
      %Equal.sym(U32, U32.from_nat(Nat.add(Fr.Base(d, top), top)), Gr.U(Nat.add(Fr.Base(d, top), top)), N.u32.from(Nat.add(Fr.Base(d, top), top))) :
        {U32.sub(U32.add(U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))), Gr.U(top)), Gr.U(Fr.Base(d, top))) == _ : U32}
      Gr.eq([Fr.Base(d, top), top], [], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{0n}}}, Gr.G.n{L.V{1n}}}, Gr.G.n{L.V{0n}}}, Gr.G.n{L.P{L.V{0n}, L.V{1n}}}, {==})
    case True{}:
      %Equal.sym(U32, U32.from_nat(Nat.add(Fr.Base(d, top), top)), Gr.U(Nat.add(Fr.Base(d, top), top)), N.u32.from(Nat.add(Fr.Base(d, top), top))) :
        {U32.sub(U32.add(U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))), Gr.U(top)), _) == U32.from_nat(Fr.Base(d, top)) : U32}
      %Equal.sym(U32, U32.from_nat(Fr.Base(d, top)), Gr.U(Fr.Base(d, top)), N.u32.from(Fr.Base(d, top))) :
        {U32.sub(U32.add(U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))), Gr.U(top)), Gr.U(Nat.add(Fr.Base(d, top), top))) == _ : U32}
      Gr.eq([Fr.Base(d, top), top], [], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{0n}}}, Gr.G.n{L.V{1n}}}, Gr.G.n{L.P{L.V{0n}, L.V{1n}}}}, Gr.G.n{L.V{0n}}, {==})

# Writing to buffer 2 (flat arrays) updates the flat word in ws[1]
# ----------------------------------------------------------------

def mem.get.set.at1(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nt.Mem.get(Nt.Wds.set(ws, Nt.Flat.at(), w), Nt.Flat.at()) == w : Nt.Wd}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      {==}

# Writing to buffer 0 at a register slot 8 + i (i < 8) updates gs
# ---------------------------------------------------------------

def counts.put.below(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +b: U32, +j: Nat, +pg: Nat,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hj: {N.fits(31n, 1n+j) == True{} : Bool},
  +hlt: L.Le(1n+k, j), h: St.Counts(m, b, j, pg)) -> St.Counts(m2, b, j, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  +hj0 = N.fits.le(31n, j, 1n+j, L.le([j], [], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, {==}), hj)
  +ne0 = Equal.trans(Bool, Nat.is_eq(j, k), Nat.is_eq(k, j), False{}, Q.neq.sym(j, k), K.lt.ne(k, j, K.le.lt(k, j, hlt)))
  +ne1 = Equal.trans(Bool, Nat.is_eq(1n+j, k), Nat.is_eq(k, 1n+j), False{}, Q.neq.sym(1n+j, k),
    K.lt.ne(k, 1n+j, K.le.lt(k, 1n+j, L.le([k, j], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}, (hlt, {==})))))
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(k), l0, h0, m2, b, p), sz),
    (St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(j), U32.from_nat(pg), 0, p,
      St.apart.at.ll(0, k, j, hk, hj0, ne0), St.apart.at.hl(0, k, j, hk, hj0), St.apart.at.lh(0, k, j, hk, hj0), St.apart.at.hh(0, k, j, hk, hj0, ne0), hp),
     St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(1n+j), U32.from_nat(q), 0, p,
      St.apart.at.ll(0, k, 1n+j, hk, hj, ne1), St.apart.at.hl(0, k, 1n+j, hk, hj), St.apart.at.lh(0, k, 1n+j, hk, hj), St.apart.at.hh(0, k, 1n+j, hk, hj, ne1), hq))))))

def calls.put.below(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hr: Fr.Room(m, top),
  +hsp: L.Le(List.length(&2, Fr.Saved, cs), 16n), +hlt: L.Le(1n+k, 32n), h: Fr.Calls(cs, n, top, m)) ->
  Fr.Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Fr.Saved, rest)
      +h32lt = L.le([k, d], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{32n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{32n}, L.V{1n}}, (hlt, {==}))
      +hd32 = L.le([d, Nat.mul(16n, Nat.double(top))], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.P{L.C{1n}, L.P{L.C{32n}, L.V{0n}}}, L.P{L.C{64n}, L.V{1n}}, (hsp, {==}))
      +hd = Fr.room.fits(m, top, Nat.add(32n, d), hr, hd32)
      +hne = Equal.trans(Bool, Nat.is_eq(Nat.add(32n, d), k), Nat.is_eq(k, Nat.add(32n, d)), False{}, Q.neq.sym(Nat.add(32n, d), k), K.lt.ne(k, Nat.add(32n, d), K.le.lt(k, Nat.add(32n, d), h32lt)))
      +hfp_lt = L.le([k, Fr.Fp(d, top, bank)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{32n}}, L.F{L.C{64n}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (hlt, (Fr.fp.ge64(d, top, bank), {==})))
      +hend = L.le([List.length(&2, Nt.Wd, ws), top, Fr.Fp(d, top, bank), Nat.mul(1n+d, Nat.double(top)), Nat.mul(16n, Nat.double(top))], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.P{L.C{64n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{64n}, L.V{4n}}, (hwle, (Fr.fp.end(d, top, bank), (Fr.mul.le.l(1n+d, 16n, Nat.double(top), hsp), {==}))))
      +hff = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, ws), Fr.Fp(d, top, bank)), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))
      ((hwle,
        (St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fr.Fp(d, top, bank)), p,
          St.apart.at.ll(0, k, Nat.add(32n, d), hk, hd, hne), St.apart.at.hl(0, k, Nat.add(32n, d), hk, hd),
          St.apart.at.lh(0, k, Nat.add(32n, d), hk, hd), St.apart.at.hh(0, k, Nat.add(32n, d), hk, hd, hne), hh),
         Rf.words.put.below(ws, m, 0, k, l0, h0, m2, n, Fr.Fp(d, top, bank), p, hk, hff, hfp_lt, hw))),
       calls.put.below(rest, n, top, m, k, l0, h0, m2, p, hk, hr,
         L.le([d], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.V{0n}, L.C{16n}, (hsp, {==})), hlt, more))

def room.mk(+m: Mm.Buffers, +top: Nat, +q: Nat,
  sz: {W.Size(m, 0) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  fq: {N.fits(16n, q) == True{} : Bool}, le: L.Le(Fr.Frame.end(top), Q.times2(13n, q))) -> Fr.Room(m, top):
  (q, (sz, (fq, le)))

def inv.put.reg.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +q: Nat, +hsz: {W.Size(m, 0) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool}, +hle_end: L.Le(Fr.Frame.end(top), Q.times2(13n, q)),
  +p: W.Put(m, 0, St.At(Nat.add(8n, i)), lo, hi, m2),
  +hi8: L.Le(1n+i, 8n),
  +hgs: L.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs: L.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: L.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hr: Re.Is(n, w, lo, hi),
  hcalm: Aw.Calm(m, two), hgs_w: St.Words(gs, n, m, 0, 8n), hmem: St.Words(ws, n, m, 1, 0n),
  hcnt: St.Counts(m, 1, 16n, pg), harr: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m),
  hvs_w: St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), hcalls: Fr.Calls(cs, n, top, m)) ->
  Sp.Inv(n, top, two, Nt.State{ws, Nt.Wds.set(gs, i, w), pg, cap, ok}, vs, cs, bank, m2):
  +hroom = room.mk(m, top, q, hsz, fq, hle_end)
  +k = Nat.add(8n, i)
  +hk16 = L.le([i], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{8n}}], L.P{L.C{1n}, L.P{L.C{8n}, L.V{0n}}}, L.C{16n}, (hi8, {==}))
  +hk = N.fits.le(31n, k, 16n, L.le([k], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.V{0n}, L.C{16n}, (hk16, {==})), {==})
  +hge6 = L.le([i], [], L.C{6n}, L.P{L.C{8n}, L.V{0n}}, {==})
  +hk_end = L.le([k, Nat.mul(16n, Nat.double(top))], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{64n}, L.V{1n}}, (hk16, {==}))
  +hk_q = K.le.trans(1n+k, Fr.Frame.end(top), Q.times2(13n, q), hk_end, hle_end)
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m, 0), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(k), lo, hi, m2, 0, p), hsz)
  +p_comm : W.Put(m, 0, St.At(Nat.add(i, 8n)), lo, hi, m2) = (%K.add.comm(8n, i) : W.Put(m, 0, St.At(_), lo, hi, m2); p)
  +hk_q_comm : L.Le(1n+Nat.add(i, 8n), Q.times2(13n, q)) = (%K.add.comm(8n, i) : L.Le(1n+_, Q.times2(13n, q)); hk_q)
  +hgs_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, gs), 8n), 16n,
    L.le([List.length(&2, Nt.Wd, gs)], [L.F{L.V{0n}, L.C{8n}}], L.P{L.V{0n}, L.C{8n}}, L.C{16n}, (hgs, {==})), {==})
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hfp_lt = L.le([k, fp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}, L.F{L.C{64n}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (hk16, (Fr.fp.ge64(sp, top, bank), {==})))
  +hend = L.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.P{L.C{64n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{64n}, L.V{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), {==}))))
  +hfp_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = L.le([sp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.V{0n}, L.C{16n}, (hsp, {==}))
  +hk18 = L.le([k], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.P{L.C{1n}, L.V{0n}}, L.C{18n}, (hk16, {==}))
  +hk32 = L.le([k], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.P{L.C{1n}, L.V{0n}}, L.C{32n}, (hk16, {==}))
  (St.calm.put.ctl(m, k, lo, hi, m2, two, p, hk, hge6, hcalm),
   (Fr.room.put(m, 0, St.At(k), lo, hi, m2, top, p, hroom),
    ((Rf.words.put.set(gs, i, m, 0, q, lo, hi, m2, n, w, 8n, p_comm, hsz2, fq, hk_q_comm, hgs_fit, hr, hgs_w),
      (St.words.put.buf(ws, m, 0, St.At(k), lo, hi, m2, n, 1, 0n, p, {==}, hmem),
       (counts.put.below(m, k, lo, hi, m2, 1, 16n, pg, p, hk, {==}, hk16, hcnt),
        St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
          +fws => fa => St.words.put.buf(fws, m, 0, St.At(k), lo, hi, m2, n, 2, 0n, p, {==}, fa),
          +fpg => fc => counts.put.below(m, k, lo, hi, m2, 2, 18n, fpg, p, hk, {==}, hk18, fc))))),
     (Rf.words.put.below(vs, m, 0, k, lo, hi, m2, n, fp, p, hk, hfp_fit, hfp_lt, hvs_w),
      calls.put.below(cs, n, top, m, k, lo, hi, m2, p, hk, hroom, hsp16, hk32, hcalls)))))

# LAW: writing to buffer 0 at register slot 8 + i (i < 8) updates gs in Inv
def inv.put.reg(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +p: W.Put(m, 0, St.At(Nat.add(8n, i)), lo, hi, m2),
  +hi8: L.Le(1n+i, 8n),
  +hgs: L.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs: L.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: L.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hr: Re.Is(n, w, lo, hi),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Nt.State{ws, Nt.Wds.set(gs, i, w), pg, cap, ok}, vs, cs, bank, m2):
  (hcalm, ((+q, (hsz, (fq, hle_end))), ((hgs_w, (hmem, (hcnt, harr))), (hvs_w, hcalls)))) = hinv
  inv.put.reg.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, i, w, lo, hi, q, hsz, fq, hle_end, p, hi8, hgs, hvs, hsp, hr, hcalm, hgs_w, hmem, hcnt, harr, hvs_w, hcalls)

# Writing to buffer 0 in the next call frame Base(1 + sp, top) + i preserves Inv
# ------------------------------------------------------------------------------

# LAW: writing to buffer 0 at Base(1 + sp, top) + i (for call_arg / call_arg_two) preserves Inv
def inv.put.next(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +l0: U32, +h0: U32,
  +p: W.Put(m, 0, St.At(Nat.add(Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), i)), l0, h0, m2),
  +hsp: L.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hgs: L.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: L.Le(List.length(&2, Nt.Wd, vs), top),
  +hi: L.Le(1n+i, top),
  hinv: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Sp.Inv(n, top, two, s, vs, cs, bank, m2):
  (hcalm, (+hroom, (his, (hwords, hcalls)))) = hinv
  +sp = List.length(&2, Fr.Saved, cs)
  +k = Nat.add(Fr.Base(1n+sp, top), i)
  +hk = Fr.room.fits(m, top, k, hroom, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hi))
  +hge6 = L.le([Nat.mul(1n+sp, Nat.double(top)), i], [], L.C{6n}, L.P{L.P{L.C{64n}, L.V{0n}}, L.V{1n}}, {==})
  +hge20 = L.le([Nat.mul(1n+sp, Nat.double(top)), i], [], L.C{20n}, L.P{L.P{L.C{64n}, L.V{0n}}, L.V{1n}}, {==})
  +hregs = L.le([List.length(&2, Nt.Wd, St.State.regs(s)), Nat.mul(1n+sp, Nat.double(top)), i], [L.F{L.V{0n}, L.C{8n}}], L.P{L.V{0n}, L.C{8n}}, L.P{L.P{L.C{64n}, L.V{1n}}, L.V{2n}}, (hgs, {==}))
  +hvs_k = L.le([List.length(&2, Nt.Wd, vs), top, Fr.Fp(sp, top, bank), Fr.Base(1n+sp, top), i], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}, (hvs, (Fr.fp.end(sp, top, bank), {==})))
  +hsp16 = L.le([sp], [L.F{L.P{L.C{2n}, L.V{0n}}, L.C{16n}}], L.V{0n}, L.C{16n}, (hsp, {==}))
  +hbk = L.le([Nat.mul(sp, Nat.double(top)), Nat.double(top), i], [], L.P{L.C{64n}, L.V{0n}}, L.P{L.P{L.C{64n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}, {==})
  (St.calm.put.ctl(m, k, l0, h0, m2, two, p, hk, hge6, hcalm),
   (Fr.room.put(m, 0, St.At(k), l0, h0, m2, top, p, hroom),
    (St.is.put.ctl(m, k, l0, h0, m2, n, s, p, hk, hge20, hregs, his),
     (St.words.put.above(vs, m, 0, k, l0, h0, m2, n, Fr.Fp(sp, top, bank), p, hk, hvs_k, hwords),
      Fr.calls.put.above(cs, n, top, m, k, l0, h0, m2, p, hk, hsp16, hbk, hcalls)))))

# Pushing a saved call frame at slot 32 + sp
# ------------------------------------------

def calls.put.save(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +sp: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nat.add(32n, sp)), l0, h0, m2), +hr: Fr.Room(m, top),
  +hsp16: L.Le(1n+sp, 16n), +hle: L.Le(List.length(&2, Fr.Saved, cs), sp), h: Fr.Calls(cs, n, top, m)) ->
  Fr.Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Fr.Saved, rest)
      +k = Nat.add(32n, sp)
      +hk = N.fits.le(31n, k, 48n, L.le([sp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.P{L.C{32n}, L.V{0n}}, L.C{48n}, (hsp16, {==})), {==})
      +hd_lt = L.le([d, sp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.P{L.C{32n}, L.V{0n}}}, L.P{L.C{32n}, L.V{1n}}, (hle, {==}))
      +hd = N.fits.le(31n, Nat.add(32n, d), k, L.le([Nat.add(32n, d), k], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (hd_lt, {==})), hk)
      +hne = K.lt.ne(Nat.add(32n, d), k, K.le.lt(Nat.add(32n, d), k, hd_lt))
      +hfp_lt = L.le([sp, Fr.Fp(d, top, bank)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}, L.F{L.C{64n}, L.V{1n}}], L.P{L.C{1n}, L.P{L.C{32n}, L.V{0n}}}, L.V{1n}, (hsp16, (Fr.fp.ge64(d, top, bank), {==})))
      +hd16 = L.le([d, sp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.C{16n}}], L.P{L.C{1n}, L.V{0n}}, L.C{16n}, (hle, (hsp16, {==})))
      +hend = L.le([List.length(&2, Nt.Wd, ws), top, Fr.Fp(d, top, bank), Nat.mul(1n+d, Nat.double(top)), Nat.mul(16n, Nat.double(top))], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.P{L.C{64n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{64n}, L.V{4n}}, (hwle, (Fr.fp.end(d, top, bank), (Fr.mul.le.l(1n+d, 16n, Nat.double(top), hd16), {==}))))
      +hff = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, ws), Fr.Fp(d, top, bank)), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))
      ((hwle,
        (St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fr.Fp(d, top, bank)), p,
          St.apart.at.ll(0, k, Nat.add(32n, d), hk, hd, hne), St.apart.at.hl(0, k, Nat.add(32n, d), hk, hd),
          St.apart.at.lh(0, k, Nat.add(32n, d), hk, hd), St.apart.at.hh(0, k, Nat.add(32n, d), hk, hd, hne), hh),
         Rf.words.put.below(ws, m, 0, k, l0, h0, m2, n, Fr.Fp(d, top, bank), p, hk, hff, hfp_lt, hw))),
       calls.put.save(rest, n, top, m, sp, l0, h0, m2, p, hr, hsp16,
         L.le([d, sp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (hle, {==})), more))

# LAW: writing (pc, fp) at slot 32 + sp pushes Saved{pc, bank, vs} onto Calls and preserves all other Inv parts
def inv.call.push(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), m2),
  +hsp: L.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hgs: L.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: L.Le(List.length(&2, Nt.Wd, vs), top),
  hinv: Sp.Inv(n, top, two, s, vs, cs, bank, m)) ->
  K.P2(Aw.Calm(m2, two), K.P2(Fr.Room(m2, top), K.P2(St.Is(n, s, m2), Fr.Calls(Con{Fr.Saved{pc, bank, vs}, cs}, n, top, m2)))):
  (hcalm, (+hroom, (his, (hwords, hcalls)))) = hinv
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(32n, sp)
  +hk = N.fits.le(31n, k, 48n, L.le([sp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}], L.P{L.C{32n}, L.V{0n}}, L.C{48n}, (hsp, {==})), {==})
  +hge6 = L.le([sp], [], L.C{6n}, L.P{L.C{32n}, L.V{0n}}, {==})
  +hge20 = L.le([sp], [], L.C{20n}, L.P{L.C{32n}, L.V{0n}}, {==})
  +hregs = L.le([List.length(&2, Nt.Wd, St.State.regs(s)), sp], [L.F{L.V{0n}, L.C{8n}}], L.P{L.V{0n}, L.C{8n}}, L.P{L.C{32n}, L.V{1n}}, (hgs, {==}))
  +hfp_lt = L.le([sp, fp], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{16n}}, L.F{L.C{64n}, L.V{1n}}], L.P{L.C{1n}, L.P{L.C{32n}, L.V{0n}}}, L.V{1n}, (hsp, (Fr.fp.ge64(sp, top, bank), {==})))
  +hend = L.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.P{L.C{64n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{64n}, L.V{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), {==}))))
  +hfp_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  (St.calm.put.ctl(m, k, pc, U32.from_nat(fp), m2, two, p, hk, hge6, hcalm),
   (Fr.room.put(m, 0, St.At(k), pc, U32.from_nat(fp), m2, top, p, hroom),
    (St.is.put.ctl(m, k, pc, U32.from_nat(fp), m2, n, s, p, hk, hge20, hregs, his),
     ((hvs, (W.puts.there(m, 0, St.At(k), pc, U32.from_nat(fp), m2, St.at.ne.next(k, hk), p),
        Rf.words.put.below(vs, m, 0, k, pc, U32.from_nat(fp), m2, n, fp, p, hk, hfp_fit, hfp_lt, hwords))),
      calls.put.save(cs, n, top, m, sp, pc, U32.from_nat(fp), m2, p, hroom, hsp, K.le.refl(sp), hcalls)))))

# LAW: Ma.Op.return restores Alt(d, top, bank) from (d, two, Fp(d, top, bank))
def return.alt(+d: Nat, +top: Nat, +bank: Bool, +hd: {N.fits(32n, d) == True{} : Bool}, +ht: {N.fits(31n, top) == True{} : Bool}) ->
  {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.from_nat(d), U32.from_nat(Nat.double(top)))), 1n), O.Right(U32.from_nat(Nat.double(top)), 1n)), U32.from_nat(Fr.Fp(d, top, bank))) ==
    U32.from_nat(Fr.Alt(d, top, bank)) : U32}:
  +ebase : {U32.add(64, U32.mul(U32.from_nat(d), U32.from_nat(Nat.double(top)))) == Gr.U(Fr.Base(d, top)) : U32} =
    (%Equal.sym(U32, U32.mul(U32.from_nat(d), U32.from_nat(Nat.double(top))), Gr.U(Nat.mul(d, Nat.double(top))), u32.mul.nat(d, Nat.double(top), hd)) :
      {U32.add(64, _) == Gr.U(Nat.add(64n, Nat.mul(d, Nat.double(top)))) : U32};
     Equal.sym(U32, Gr.U(Nat.add(64n, Nat.mul(d, Nat.double(top)))), U32.add(Gr.U(64n), Gr.U(Nat.mul(d, Nat.double(top)))), Gr.nat(64n, Nat.mul(d, Nat.double(top)))))
  +e2base : {O.Left(Gr.U(Fr.Base(d, top)), 1n) == U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))) : U32} =
    Equal.trans(U32, O.Left(Gr.U(Fr.Base(d, top)), 1n), Gr.U(Nat.double(Fr.Base(d, top))), U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))),
      Nu.left(1n, Fr.Base(d, top)),
      (%Equal.sym(Nat, Nat.double(Fr.Base(d, top)), Nat.add(Fr.Base(d, top), Fr.Base(d, top)), Fr.dbl.add(Fr.Base(d, top))) : {Gr.U(_) == U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))) : U32};
       Gr.nat(Fr.Base(d, top), Fr.Base(d, top))))
  +eright : {O.Right(U32.from_nat(Nat.double(top)), 1n) == Gr.U(top) : U32} =
    (%Equal.sym(U32, U32.from_nat(Nat.double(top)), Gr.U(Nat.double(top)), N.u32.from(Nat.double(top))) : {O.Right(_, 1n) == Gr.U(top) : U32};
     Equal.trans(U32, O.Right(Gr.U(Nat.double(top)), 1n), Gr.U(Q.half(Nat.double(top))), Gr.U(top),
       Nu.right(1n, Nat.double(top), Q.fits.double(top, 31n, ht)),
       Equal.cong(Nat, U32, x => Gr.U(x), Q.half(Nat.double(top)), top, Rf.half.double(top))))
  %Equal.sym(U32, U32.add(64, U32.mul(U32.from_nat(d), U32.from_nat(Nat.double(top)))), Gr.U(Fr.Base(d, top)), ebase) :
    {U32.sub(U32.add(O.Left(_, 1n), O.Right(U32.from_nat(Nat.double(top)), 1n)), U32.from_nat(Fr.Fp(d, top, bank))) == U32.from_nat(Fr.Alt(d, top, bank)) : U32}
  %Equal.sym(U32, O.Left(Gr.U(Fr.Base(d, top)), 1n), U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))), e2base) :
    {U32.sub(U32.add(_, O.Right(U32.from_nat(Nat.double(top)), 1n)), U32.from_nat(Fr.Fp(d, top, bank))) == U32.from_nat(Fr.Alt(d, top, bank)) : U32}
  %Equal.sym(U32, O.Right(U32.from_nat(Nat.double(top)), 1n), Gr.U(top), eright) :
    {U32.sub(U32.add(U32.add(Gr.U(Fr.Base(d, top)), Gr.U(Fr.Base(d, top))), _), U32.from_nat(Fr.Fp(d, top, bank))) == U32.from_nat(Fr.Alt(d, top, bank)) : U32}
  return.alt.bank(bank, d, top)
