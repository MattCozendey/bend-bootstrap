# The answer of the host at the start
# ===================================
#
# LAW answer: Answer.law of ./lanes_boot_laws.bend. The host grows the buffer of the question, or gives it no pages, and says how many it has in the word 4; the end of the dispatch
# writes the status 0. The grown buffer has the words that it had, and zeros behind them (Whole). The steps of the line go on with the pages of the answer (Answered).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/frames.bend as Lf
import ./lanes_x2_both.bend as Xb
import ./lanes_follow_hat.bend as Fh
import ./lanes_solo_grown.bend as Gw
import ./lanes_control_zero.bend as Ze
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_done_put.bend as Pt
import ./lanes_done_give.bend as Gi
import ./lanes_follow_grant.bend as Fr
import ./lanes_follow_answer.bend as An
import ./lanes_solo_answer.bend as Sa
import ./lanes_like_host.bend as Lh
import ./lanes_done_turn.bend as Dt
import ../../Link/proofs/boot_line.bend as Ln
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/group.bend as G
import ./lanes_boot.bend as Lb
import ./lanes_solo.bend as So
import ./lanes_boot_keep.bend as Ke
import ./lanes_boot_puts.bend as Pu
import ./lanes_x2_one.bend as O
import ./lanes_x2.bend as X
import ./lanes_boot_goes.bend as Go
import ./lanes_done_answer.bend as Da
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/block.bend as Bl
import ./lanes_boot_laws.bend as Bw
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/group.bend as Sl
import ./lanes_boot_marks.bend as Mk
import ../../Link/proofs/state.bend as St
import ./lanes_boot_steps.bend as Bs
import ./lanes_boot_runs.bend as Ru
import ./lanes_boot_line.bend as Li
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The buffers behind the answer
# -----------------------------

# the host grew the buffer a to q pages, wrote q in the word 4, and the end of the dispatch the status 0
def Got(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer) -> Mm.Buffers:
  Gi.Real(u, a, q, d)

def longer(+u: Mm.Buffers, +a: U32, +p: U32, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, a) == Some{d} : MB()}, +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)), +le: Yes(U32.is_le(p, q)),
  +s: {W.Size(u, a) == Some{U32.mul(p, 16384)} : Mu()}) -> N.Longer(u, Fr.Given(u, a, q, d), a):
  Sa.grown(u, Fr.Given(u, a, q, d), a, U32.mul(p, 16384), s, An.longer(u, a, p, q, d, ed, lp, lq, le, s))

# a word that was there stays in the grown buffer
def kept.at(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +j: U32, +x: U32, +h: {Me.Read(u, a, j) == Some{x} : Mu()}) -> {Me.Read(Fr.Given(u, a, q, d), a, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Fr.Given(u, a, q, d), a, j), Me.Read(u, a, j), Some{x}, Equal.sym(Mu(), Me.Read(u, a, j), Me.Read(Fr.Given(u, a, q, d), a, j), Lh.longer.at(u, Fr.Given(u, a, q, d), a, j, lo, Dt.some.in(u, a, j, x, h))), h)

def kept.if(t: Bool, +u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +c: U32, e: {U32.is_eq(c, a) == t : Bool}, +j: U32, +x: U32, +h: {Me.Read(u, c, j) == Some{x} : Mu()}) ->
  {Me.Read(Fr.Given(u, a, q, d), c, j) == Some{x} : Mu()}:
  match t e:
    case True{} e0:
      +ec = {Q.eq.of(c, a, e0) : {c == a : U32}}
      %Equal.sym(U32, c, a, ec) : {Me.Read(Fr.Given(u, a, q, d), _, j) == Some{x} : Mu()}
      kept.at(u, a, q, d, lo, j, x, (%ec : {Me.Read(u, _, j) == Some{x} : Mu()}; h))
    case False{} e0:
      Equal.trans(Mu(), Me.Read(Fr.Given(u, a, q, d), c, j), Me.Read(u, c, j), Some{x}, Equal.cong(MB(), Mu(), y => Maybe.bind(&2, Mm.Buffer, U32, y, b => Me.Read.of(b, j)), Mm.Buffers.at(Fr.Given(u, a, q, d), c), Mm.Buffers.at(u, c), Fr.given.other(d, u, a, q, c, e0)), h)

def kept(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +c: U32, +j: U32, +x: U32, +h: {Me.Read(u, c, j) == Some{x} : Mu()}) -> {Me.Read(Fr.Given(u, a, q, d), c, j) == Some{x} : Mu()}:
  kept.if(U32.is_eq(c, a), u, a, q, d, lo, c, {==}, j, x, h)

# The count
# ---------

def holds.lo(+m: Mm.Buffers, +i: Nat, +lo: U32, +hi: U32, h: W.Holds(m, 0, St.At(i), lo, hi)) -> {Me.Read(m, 0, St.At(i)) == Some{lo} : Mu()}:
  (+a, _) = h
  a

# before the answer: from Ready of ./lanes_boot_runs.bend
def count.of(s: Ln.State, +u: Mm.Buffers, me: Bs.Means(s, u), b1: Bs.Blank(u, 1), b2: Bs.Blank(u, 2), r: Ru.Ready(s)) -> B.Count.zero(u):
  match s me r:
    case Ln.State{_, +q1, +q2, _, +rs} Tuple{Tuple{_, Tuple{+z1, +z2}}, +rg} Inl{+e}:
      Inl{holds.lo(u, 20n, 0, 0, Li.find(rs, 20n, 0, 0, u, rg, e))}
    case Ln.State{_, +q1, +q2, _, +rs} Tuple{Tuple{_, Tuple{+z1, +z2}}, +rg} Inr{Tuple{Tuple{+hi, +e}, Tuple{+o1, +o2}}}:
      Inr{(holds.lo(u, 27n, G.Start.bytes(), hi, Li.find(rs, 27n, G.Start.bytes(), hi, u, rg, e)), (Li.page.read(u, 1, q1, 128n, o1, {==}, b1, z1), (0, Li.page.read(u, 2, q2, 0n, o2, {==}, b2, z2))))}

# the buffers with the answer, before the end of the dispatch
def Gave(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer) -> Mm.Buffers:
  Sv.Spirv.with_control(Fr.Given(u, a, q, d), 4, q)

def in.four(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +n: U32, +r4: S.Control.is(u, 4, n)) -> Wa.In(Fr.Given(u, a, q, d), 4):
  Dt.some.in(Fr.Given(u, a, q, d), 0, 4, n, kept(u, a, q, d, lo, 0, 4, n, r4))

def gave.zero(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), +j: U32, +x: U32, +ne: {U32.is_eq(j, 4) == False{} : Bool}, +h: {Me.Read(u, 0, j) == Some{x} : Mu()}) ->
  {Me.Read(Gave(u, a, q, d), 0, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Gave(u, a, q, d), 0, j), Me.Read(Fr.Given(u, a, q, d), 0, j), Some{x}, Wh.kept(Fr.Given(u, a, q, d), 4, q, j, in4, ne), kept(u, a, q, d, lo, 0, j, x, h))

def gave.other(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +c: U32, +j: U32, +x: U32, +nc: {U32.is_eq(c, 0) == False{} : Bool}, +h: {Me.Read(u, c, j) == Some{x} : Mu()}) ->
  {Me.Read(Gave(u, a, q, d), c, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Gave(u, a, q, d), c, j), Me.Read(Fr.Given(u, a, q, d), c, j), Some{x},
    Equal.cong(MB(), Mu(), y => Maybe.bind(&2, Mm.Buffer, U32, y, b => Me.Read.of(b, j)), Mm.Buffers.at(Gave(u, a, q, d), c), Mm.Buffers.at(Fr.Given(u, a, q, d), c), Bh.other(Fr.Given(u, a, q, d), 4, q, c, nc)), kept(u, a, q, d, lo, c, j, x, h))

# behind the answer
def count.gave(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), h: B.Count.zero(u)) -> B.Count.zero(Gave(u, a, q, d)):
  match h:
    case Inl{+z}:
      Inl{gave.zero(u, a, q, d, lo, in4, 40, 0, {==}, z)}
    case Inr{Tuple{+b, Tuple{+r1, Tuple{+x, +r2}}}}:
      Inr{(gave.zero(u, a, q, d, lo, in4, 54, 8192, {==}, b), (gave.other(u, a, q, d, lo, 1, 128, 0, {==}, r1), (x, gave.other(u, a, q, d, lo, 2, 0, x, {==}, r2))))}

# Behind the end of the dispatch
# ------------------------------

def in.zero(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), +s0: U32, +r0: S.Control.is(u, 0, s0)) -> Wa.In(Gave(u, a, q, d), 0):
  Dt.some.in(Gave(u, a, q, d), 0, 0, s0, gave.zero(u, a, q, d, lo, in4, 0, s0, {==}, r0))

def got.zero(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), +in0: Wa.In(Gave(u, a, q, d), 0), +j: U32, +x: U32,
  +n0: {U32.is_eq(j, 0) == False{} : Bool}, +n4: {U32.is_eq(j, 4) == False{} : Bool}, +h: {Me.Read(u, 0, j) == Some{x} : Mu()}) -> {Me.Read(Got(u, a, q, d), 0, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Got(u, a, q, d), 0, j), Me.Read(Gave(u, a, q, d), 0, j), Some{x}, Wh.kept(Gave(u, a, q, d), 0, 0, j, in0, n0), gave.zero(u, a, q, d, lo, in4, j, x, n4, h))

def got.other(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +c: U32, +j: U32, +x: U32, +nc: {U32.is_eq(c, 0) == False{} : Bool}, +h: {Me.Read(u, c, j) == Some{x} : Mu()}) ->
  {Me.Read(Got(u, a, q, d), c, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Got(u, a, q, d), c, j), Me.Read(Gave(u, a, q, d), c, j), Some{x},
    Equal.cong(MB(), Mu(), y => Maybe.bind(&2, Mm.Buffer, U32, y, b => Me.Read.of(b, j)), Mm.Buffers.at(Got(u, a, q, d), c), Mm.Buffers.at(Gave(u, a, q, d), c), Bh.other(Gave(u, a, q, d), 0, 0, c, nc)), gave.other(u, a, q, d, lo, c, j, x, nc, h))

# a word of a register is no word of the status or of the answer
def small.if(t: Bool, +j: U32, +k: U32, e: {U32.is_eq(j, k) == t : Bool}, +far: {U32.is_lt(j, 12) == False{} : Bool}, +lk: {U32.is_lt(k, 12) == True{} : Bool}) -> {t == False{} : Bool}:
  match t e:
    case False{} _:
      {==}
    case True{} e0:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(k, 12), False{}, Equal.sym(Bool, U32.is_lt(k, 12), True{}, lk), (%Q.eq.of(j, k, e0) : {U32.is_lt(_, 12) == False{} : Bool}; far)))

def small(+j: U32, +k: U32, +far: {U32.is_lt(j, 12) == False{} : Bool}, +lk: {U32.is_lt(k, 12) == True{} : Bool}) -> {U32.is_eq(j, k) == False{} : Bool}:
  small.if(U32.is_eq(j, k), j, k, {==}, far, lk)

def holds.got(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), +in0: Wa.In(Gave(u, a, q, d), 0), +i: Nat, +l: U32, +hi: U32,
  +fi: {Nm.fits(Nu.n31(), i) == True{} : Bool}, +gi: Gc.Le(6n, i), h: W.Holds(u, 0, St.At(i), l, hi)) -> W.Holds(Got(u, a, q, d), 0, St.At(i), l, hi):
  (+h0, +h1) = h
  +f0 = {Pt.not.of(U32.is_lt(St.At(i), 12), St.at.far.lo(i, fi, gi)) : {U32.is_lt(St.At(i), 12) == False{} : Bool}}
  +f1 = {Pt.not.of(U32.is_lt(U32.add(St.At(i), 1), 12), St.at.far.hi(i, fi, gi)) : {U32.is_lt(U32.add(St.At(i), 1), 12) == False{} : Bool}}
  (got.zero(u, a, q, d, lo, in4, in0, St.At(i), l, small(St.At(i), 0, f0, {==}), small(St.At(i), 4, f0, {==}), h0),
    got.zero(u, a, q, d, lo, in4, in0, U32.add(St.At(i), 1), hi, small(U32.add(St.At(i), 1), 0, f1, {==}), small(U32.add(St.At(i), 1), 4, f1, {==}), h1))

def regs.got(rs: List<&2, Ln.Reg>, +u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), +in0: Wa.In(Gave(u, a, q, d), 0), h: Bs.Regs(rs, u)) -> Bs.Regs(rs, Got(u, a, q, d)):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Ln.Reg{+i, +l, +hi}, +rest} Tuple{Tuple{+fi, Tuple{+gi, +s}}, +t}:
      ((fi, (gi, Mk.says.to(Bs.Is.loose(i), u, Got(u, a, q, d), i, l, hi, s, g => holds.got(u, a, q, d, lo, in4, in0, i, l, hi, fi, gi, g)))), regs.got(rest, u, a, q, d, lo, in4, in0, t))

# The words behind the old end
# ----------------------------

def page.word(d: Mm.Buffer, +q: U32, +j: U32) -> {Mm.Buffer.word(Bh.Page(d, q), j) == Mm.Buffer.word(d, j) : Word(32n)}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

# a word below the new end is there
def has.new(d: Mm.Buffer, +q: U32, +p: Nat, +lq: Yes(U32.is_lt(q, 65536)), +lt: Gc.Lt(p, U32.to_nat(U32.mul(q, 16384)))) -> {Me.Has(Bh.Page(d, q), Gr.U(p)) == True{} : Bool}:
  +f30 = {Nm.fits.le(Nu.n30(), p, U32.to_nat(U32.mul(q, 16384)), K.lt.weak(p, U32.to_nat(U32.mul(q, 16384)), lt), Xb.pages.fit(q, lq)) : {Nm.fits(Nu.n30(), p) == True{} : Bool}}
  +ep = {Nm.fits.eq(Nu.n32(), p, Nm.fits.more(Nu.n30(), 2n, p, f30)) : {U32.to_nat(Gr.U(p)) == p : Nat}}
  +a2 = {Equal.trans(Bool, U32.is_lt(Gr.U(p), U32.mul(q, 16384)), Nat.is_lt(U32.to_nat(Gr.U(p)), U32.to_nat(U32.mul(q, 16384))), True{}, Na.lt.to(Gr.U(p), U32.mul(q, 16384)),
    (%Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, ep) : {Nat.is_lt(_, U32.to_nat(U32.mul(q, 16384))) == True{} : Bool}; lt)) : {U32.is_lt(Gr.U(p), U32.mul(q, 16384)) == True{} : Bool}}
  %Equal.sym(U32, Mm.Buffer.size(Bh.Page(d, q)), U32.mul(q, 16384), Bh.page.size(d, q)) : {(U32.is_lt(Gr.U(p), 1073741824) && U32.is_lt(Gr.U(p), _)) == True{} : Bool}
  K.and.i(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), U32.mul(q, 16384)), Lf.lt.pow30(p, f30), a2)

# a word behind the old end is 0
def fresh(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +p: Nat, +wh: Ze.Whole(Some{d}), +g: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Gr.U(p))), +hs: {Me.Has(Bh.Page(d, q), Gr.U(p)) == True{} : Bool}) ->
  {Me.Read(Fr.Given(u, a, q, d), a, Gr.U(p)) == Some{0} : Mu()}:
  %Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, a, q, d), a), Some{Bh.Page(d, q)}, An.page.at(d, u, a, q)) : {Maybe.bind(&2, Mm.Buffer, U32, _, b => Me.Read.of(b, Gr.U(p))) == Some{0} : Mu()}
  %Equal.sym(Bool, Me.Has(Bh.Page(d, q), Gr.U(p)), True{}, hs) : {Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(Bh.Page(d, q), Gr.U(p))}}, None{}) == Some{0} : Mu()}
  %Equal.sym(Word(32n), Mm.Buffer.word(Bh.Page(d, q), Gr.U(p)), Mm.Buffer.word(d, Gr.U(p)), page.word(d, q, Gr.U(p))) : {Some{U32{_}} == Some{0} : Mu()}
  %Equal.sym(Word(32n), Mm.Buffer.word(d, Gr.U(p)), Word.zero(32n), Xb.zero(d, Gr.U(p), wh, g)) : {Some{U32{_}} == Some{0} : Mu()}
  {==}

def Words(+n0: U32, +u: Mm.Buffers, +a: U32) -> Data:
  Bs.Blank.words(U32.to_nat(n0), u, a)

def word.grow(t: Bool, +u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +lq: Yes(U32.is_lt(q, 65536)), +wh: Ze.Whole(Some{d}), +n0: U32, +sd: {Mm.Buffer.size(d) == n0 : U32}, +bw: Words(n0, u, a),
  +p: Nat, e: {Nat.is_lt(p, U32.to_nat(n0)) == t : Bool}, +lt: Gc.Lt(p, U32.to_nat(U32.mul(q, 16384)))) -> {Me.Read(Fr.Given(u, a, q, d), a, U32.from_nat(p)) == Some{0} : Mu()}:
  match t e:
    case True{} e0:
      kept(u, a, q, d, lo, a, U32.from_nat(p), 0, Li.blank.read(U32.to_nat(n0), p, u, a, K.lt.le(p, U32.to_nat(n0), e0), bw))
    case False{} e0:
      +f30 = {Nm.fits.le(Nu.n30(), p, U32.to_nat(U32.mul(q, 16384)), K.lt.weak(p, U32.to_nat(U32.mul(q, 16384)), lt), Xb.pages.fit(q, lq)) : {Nm.fits(Nu.n30(), p) == True{} : Bool}}
      +ep = {Nm.fits.eq(Nu.n32(), p, Nm.fits.more(Nu.n30(), 2n, p, f30)) : {U32.to_nat(Gr.U(p)) == p : Nat}}
      +g = {(%Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, ep) : Gc.Le(U32.to_nat(Mm.Buffer.size(d)), _); (%Equal.sym(U32, Mm.Buffer.size(d), n0, sd) : Gc.Le(U32.to_nat(_), p); K.lt.not(p, U32.to_nat(n0), e0))) : Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Gr.U(p)))}
      %Equal.sym(U32, U32.from_nat(p), Gr.U(p), Nm.u32.from(p)) : {Me.Read(Fr.Given(u, a, q, d), a, _) == Some{0} : Mu()}
      fresh(u, a, q, d, p, wh, g, has.new(d, q, p, lq, lt))

def words.grow(k: Nat, +u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +lq: Yes(U32.is_lt(q, 65536)), +wh: Ze.Whole(Some{d}), +n0: U32, +sd: {Mm.Buffer.size(d) == n0 : U32}, +bw: Words(n0, u, a),
  +lk: Gc.Le(k, U32.to_nat(U32.mul(q, 16384)))) -> Bs.Blank.words(k, Fr.Given(u, a, q, d), a):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      (word.grow(Nat.is_lt(p, U32.to_nat(n0)), u, a, q, d, lo, lq, wh, n0, sd, bw, p, {==}, K.le.lt(p, U32.to_nat(U32.mul(q, 16384)), lk)), words.grow(p, u, a, q, d, lo, lq, wh, n0, sd, bw, K.lt.weak(p, U32.to_nat(U32.mul(q, 16384)), K.le.lt(p, U32.to_nat(U32.mul(q, 16384)), lk))))

# the grown buffer has nothing but zeros, as before
def blank.grow(+u: Mm.Buffers, +a: U32, +p: U32, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, a) == Some{d} : MB()}, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)),
  +le: Yes(U32.is_le(p, q)), +pu: {W.Size(u, a) == Some{U32.mul(p, 16384)} : Mu()}, bl: Bs.Blank(u, a)) -> Bs.Blank(Fr.Given(u, a, q, d), a):
  (+wh0, (+n0, (+sz0, +bw))) = bl
  +wh = {(%ed : Ze.Whole(_); wh0) : Ze.Whole(Some{d})}
  +sd = {K.some.inj(U32, Mm.Buffer.size(d), n0, Equal.trans(Mu(), Some{Mm.Buffer.size(d)}, W.Size(u, a), Some{n0}, Equal.sym(Mu(), W.Size(u, a), Some{Mm.Buffer.size(d)}, Bh.size.at(u, a, d, ed)), sz0)) : {Mm.Buffer.size(d) == n0 : U32}}
  +sdp = {An.size.of(u, a, p, d, ed, pu) : {Mm.Buffer.size(d) == U32.mul(p, 16384) : U32}}
  +wl = {(%Equal.sym(U32, Mm.Buffer.size(d), U32.mul(p, 16384), sdp) : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(q, 16384))); Q.le.nat(U32.mul(p, 16384), U32.mul(q, 16384), Fh.pages.le(p, q, lp, lq, le))) : Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(q, 16384)))}
  ((%Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, a, q, d), a), Some{Bh.Page(d, q)}, An.page.at(d, u, a, q)) : Ze.Whole(_); Xb.whole.wider(d, q, wh, wl)),
    (U32.mul(q, 16384), (Fr.given.size(d, u, a, q), words.grow(U32.to_nat(U32.mul(q, 16384)), u, a, q, d, lo, lq, wh, n0, sd, bw, K.le.refl(U32.to_nat(U32.mul(q, 16384)))))))

# The words of control that may not be there
# ------------------------------------------

def nought.pick(t: Bool, +w: Word(32n), +e: {w == Word.zero(32n) : Word(32n)}) -> Bs.Nought(Bool.pick(Mu(), t, Some{U32{w}}, None{})):
  match t:
    case True{}:
      (%Equal.sym(Word(32n), w, Word.zero(32n), e) : {U32{_} == 0 : U32}; {==})
    case False{}:
      Unit{}

# a word that control did not have is 0 or not there in the grown one
def none.of(t1: Bool, +t2: Bool, +j: U32, +d: Mm.Buffer, +q: U32, +wh: Ze.Whole(Some{d}), e1: {U32.is_lt(j, 1073741824) == t1 : Bool}, +e2: {U32.is_lt(j, Mm.Buffer.size(d)) == t2 : Bool}, h: {(t1 && t2) == False{} : Bool}) ->
  Bs.Nought(Bool.pick(Mu(), U32.is_lt(j, 1073741824) && U32.is_lt(j, Mm.Buffer.size(Bh.Page(d, q))), Some{U32{Mm.Buffer.word(Bh.Page(d, q), j)}}, None{})):
  match t1 e1 h:
    case False{} e10 _:
      (%Equal.sym(Bool, U32.is_lt(j, 1073741824), False{}, e10) : Bs.Nought(Bool.pick(Mu(), _ && U32.is_lt(j, Mm.Buffer.size(Bh.Page(d, q))), Some{U32{Mm.Buffer.word(Bh.Page(d, q), j)}}, None{})); Unit{})
    case True{} _ h0:
      +e3 = {Equal.trans(Bool, U32.is_lt(j, Mm.Buffer.size(d)), t2, False{}, e2, h0) : {U32.is_lt(j, Mm.Buffer.size(d)) == False{} : Bool}}
      nought.pick(U32.is_lt(j, 1073741824) && U32.is_lt(j, Mm.Buffer.size(Bh.Page(d, q))), Mm.Buffer.word(Bh.Page(d, q), j),
        Equal.trans(Word(32n), Mm.Buffer.word(Bh.Page(d, q), j), Mm.Buffer.word(d, j), Word.zero(32n), page.word(d, q, j), Xb.zero(d, j, wh, Gw.le.of(j, Mm.Buffer.size(d), e3))))

def pick.none(b: Bool, +x: U32, h: {Bool.pick(Mu(), b, Some{x}, None{}) == None{} : Mu()}) -> {b == False{} : Bool}:
  match b h:
    case True{} h0:
      K.none.some(U32, {True{} == False{} : Bool}, x, Equal.sym(Mu(), Some{x}, None{}, h0))
    case False{} _:
      {==}

def read.none(+u: Mm.Buffers, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, 0) == Some{d} : MB()}, +j: U32, +wh: Ze.Whole(Some{d}), +h: {Me.Read(u, 0, j) == None{} : Mu()}) -> Bs.Nought(Me.Read(Fr.Given(u, 0, q, d), 0, j)):
  +hd = {(%ed : {Maybe.bind(&2, Mm.Buffer, U32, _, b => Me.Read.of(b, j)) == None{} : Mu()}; h) : {Me.Read.of(d, j) == None{} : Mu()}}
  %Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, 0, q, d), 0), Some{Bh.Page(d, q)}, An.page.at(d, u, 0, q)) : Bs.Nought(Maybe.bind(&2, Mm.Buffer, U32, _, b => Me.Read.of(b, j)))
  none.of(U32.is_lt(j, 1073741824), U32.is_lt(j, Mm.Buffer.size(d)), j, d, q, wh, {==}, {==}, pick.none(Me.Has(d, j), U32{Mm.Buffer.word(d, j)}, hd))

def nought.x(x: Mu(), +u: Mm.Buffers, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, 0) == Some{d} : MB()}, +lo: N.Longer(u, Fr.Given(u, 0, q, d), 0), +wh: Ze.Whole(Some{d}), +j: U32, e: {Me.Read(u, 0, j) == x : Mu()}, h: Bs.Nought(x)) ->
  Bs.Nought(Me.Read(Fr.Given(u, 0, q, d), 0, j)):
  match x e h:
    case Some{+y} e0 h0:
      (%Equal.sym(Mu(), Me.Read(Fr.Given(u, 0, q, d), 0, j), Some{y}, kept(u, 0, q, d, lo, 0, j, y, e0)) : Bs.Nought(_); h0)
    case None{} e0 _:
      read.none(u, q, d, ed, j, wh, e0)

def nought.grow(+u: Mm.Buffers, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, 0) == Some{d} : MB()}, +lo: N.Longer(u, Fr.Given(u, 0, q, d), 0), +wh: Ze.Whole(Some{d}), +j: U32, h: Bs.Nought(Me.Read(u, 0, j))) -> Bs.Nought(Me.Read(Fr.Given(u, 0, q, d), 0, j)):
  nought.x(Me.Read(u, 0, j), u, q, d, ed, lo, wh, j, {==}, h)

# Common behind the grow
# ----------------------

def G0(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer) -> Mm.Buffers:
  Fr.Given(u, a, q, d)

def clear.grow(+two: Nat, +u: Mm.Buffers, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, 0) == Some{d} : MB()}, +lo: N.Longer(u, Fr.Given(u, 0, q, d), 0), +wh: Ze.Whole(Some{d}), cl: Bs.Clear(two, u)) -> Bs.Clear(two, Fr.Given(u, 0, q, d)):
  (+n1, (+n2, +n3)) = cl
  (nought.grow(u, q, d, ed, lo, wh, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), n1), (nought.grow(u, q, d, ed, lo, wh, U32.add(Gr.U(Sl.Slice.links(two)), G.At.follow()), n2), nought.grow(u, q, d, ed, lo, wh, U32.add(Gr.U(Sl.Slice.links(two)), G.At.copy()), n3)))

def clear.same(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +e0: {Mm.Buffers.at(w, 0) == Mm.Buffers.at(u, 0) : MB()}, cl: Bs.Clear(two, u)) -> Bs.Clear(two, w):
  (+n1, (+n2, +n3)) = cl
  ((%Equal.sym(Mu(), Me.Read(w, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode())), Me.Read(u, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode())), Pt.zero.read(w, u, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), e0)) : Bs.Nought(_); n1),
    ((%Equal.sym(Mu(), Me.Read(w, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.follow())), Me.Read(u, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.follow())), Pt.zero.read(w, u, U32.add(Gr.U(Sl.Slice.links(two)), G.At.follow()), e0)) : Bs.Nought(_); n2),
     (%Equal.sym(Mu(), Me.Read(w, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.copy())), Me.Read(u, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.copy())), Pt.zero.read(w, u, U32.add(Gr.U(Sl.Slice.links(two)), G.At.copy()), e0)) : Bs.Nought(_); n3)))

def zeros.same(+u: Mm.Buffers, +w: Mm.Buffers, +e0: {Mm.Buffers.at(w, 0) == Mm.Buffers.at(u, 0) : MB()}, ze: Ze.Zeros(u)) -> Ze.Zeros(w):
  (%Equal.sym(MB(), Mm.Buffers.at(w, 0), Mm.Buffers.at(u, 0), e0) : Ze.Whole(_); ze)

def big.same(+u: Mm.Buffers, +w: Mm.Buffers, +e0: {Mm.Buffers.at(w, 0) == Mm.Buffers.at(u, 0) : MB()}, bi: Lo.Big(u)) -> Lo.Big(w):
  (+n, (+e, +l)) = bi
  (n, (Equal.trans(Mu(), W.Size(w, 0), W.Size(u, 0), Some{n}, Gi.size.cong(w, u, 0, e0), e), l))

# the grown buffer has no word behind its end but 0
def whole.grow(+u: Mm.Buffers, +a: U32, +p: U32, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, a) == Some{d} : MB()}, +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)), +le: Yes(U32.is_le(p, q)),
  +pu: {W.Size(u, a) == Some{U32.mul(p, 16384)} : Mu()}, wh0: Ze.Whole(Mm.Buffers.at(u, a))) -> Ze.Whole(Mm.Buffers.at(Fr.Given(u, a, q, d), a)):
  +wh = {(%ed : Ze.Whole(_); wh0) : Ze.Whole(Some{d})}
  +sdp = {An.size.of(u, a, p, d, ed, pu) : {Mm.Buffer.size(d) == U32.mul(p, 16384) : U32}}
  +wl = {(%Equal.sym(U32, Mm.Buffer.size(d), U32.mul(p, 16384), sdp) : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(q, 16384))); Q.le.nat(U32.mul(p, 16384), U32.mul(q, 16384), Fh.pages.le(p, q, lp, lq, le))) : Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(q, 16384)))}
  (%Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, a, q, d), a), Some{Bh.Page(d, q)}, An.page.at(d, u, a, q)) : Ze.Whole(_); Xb.whole.wider(d, q, wh, wl))

def big.grow(+u: Mm.Buffers, +p: U32, +q: U32, +d: Mm.Buffer, +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)), +le: Yes(U32.is_le(p, q)), +pu: {W.Size(u, 0) == Some{U32.mul(p, 16384)} : Mu()}, bi: Lo.Big(u)) -> Lo.Big(Fr.Given(u, 0, q, d)):
  (+n, (+e, +l)) = bi
  +en = {K.some.inj(U32, n, U32.mul(p, 16384), Equal.trans(Mu(), Some{n}, W.Size(u, 0), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(u, 0), Some{n}, e), pu)) : {n == U32.mul(p, 16384) : U32}}
  +ln = {(%en : {Nat.is_lt(U32.to_nat(127), U32.to_nat(_)) == True{} : Bool}; Q.lt.nat(127, n, l)) : {Nat.is_lt(U32.to_nat(127), U32.to_nat(U32.mul(p, 16384))) == True{} : Bool}}
  +lt = {K.lt.le.lt(U32.to_nat(127), U32.to_nat(U32.mul(p, 16384)), U32.to_nat(U32.mul(q, 16384)), ln, Q.le.nat(U32.mul(p, 16384), U32.mul(q, 16384), Fh.pages.le(p, q, lp, lq, le))) : {Nat.is_lt(U32.to_nat(127), U32.to_nat(U32.mul(q, 16384))) == True{} : Bool}}
  (U32.mul(q, 16384), (Fr.given.size(d, u, 0, q), Equal.trans(Bool, U32.is_lt(127, U32.mul(q, 16384)), Nat.is_lt(U32.to_nat(127), U32.to_nat(U32.mul(q, 16384))), True{}, Na.lt.to(127, U32.mul(q, 16384)), lt)))

def count.given(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), h: B.Count.zero(u)) -> B.Count.zero(Fr.Given(u, a, q, d)):
  match h:
    case Inl{+z}:
      Inl{kept(u, a, q, d, lo, 0, 40, 0, z)}
    case Inr{Tuple{+b, Tuple{+r1, Tuple{+x, +r2}}}}:
      Inr{(kept(u, a, q, d, lo, 0, 54, 8192, b), (kept(u, a, q, d, lo, 1, 128, 0, r1), (x, kept(u, a, q, d, lo, 2, 0, x, r2))))}

def early.kept(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), h: So.Early.count(u)) -> So.Early.count(Fr.Given(u, a, q, d)):
  match h:
    case Inl{+z}:
      Inl{kept(u, a, q, d, lo, 0, 54, 0, z)}
    case Inr{+c}:
      Inr{count.given(u, a, q, d, lo, c)}

# Behind the grow, in each case
# -----------------------------

def First(+z: X.Fixed) -> MB():
  Mm.Buffers.at(Sv.Spirv.first(O.Fixed.code(z)), 3)

def common.control(+z: X.Fixed, +u: Mm.Buffers, +p: U32, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, 0) == Some{d} : MB()}, +lo: N.Longer(u, Fr.Given(u, 0, q, d), 0), +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)),
  +le: Yes(U32.is_le(p, q)), +pu: {W.Size(u, 0) == Some{U32.mul(p, 16384)} : Mu()}, co: Bs.Common(z, 4, u)) -> Bs.Common(z, 4, Fr.Given(u, 0, q, d)):
  ((+c0, (+c1, +c5)), ((+prog, (+b1, +b2)), ((+cl, (+ze, +bi)), +ec))) = co
  ((kept(u, 0, q, d, lo, 0, 0, 4, c0), (kept(u, 0, q, d, lo, 0, 1, 0, c1), kept(u, 0, q, d, lo, 0, 5, 0, c5))),
    (((%Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, 0, q, d), 3), Mm.Buffers.at(u, 3), Fr.given.other(d, u, 0, q, 3, {==})) : {_ == First(z) : MB()}; prog),
      (Ke.blank(u, Fr.Given(u, 0, q, d), 1, Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, 0, q, d), 1), Mm.Buffers.at(u, 1), Fr.given.other(d, u, 0, q, 1, {==})), b1),
        Ke.blank(u, Fr.Given(u, 0, q, d), 2, Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, 0, q, d), 2), Mm.Buffers.at(u, 2), Fr.given.other(d, u, 0, q, 2, {==})), b2))),
    ((clear.grow(Bs.Two(z), u, q, d, ed, lo, (%ed : Ze.Whole(_); ze), cl), (whole.grow(u, 0, p, q, d, ed, lp, lq, le, pu, ze), big.grow(u, p, q, d, lp, lq, le, pu, bi))), early.kept(u, 0, q, d, lo, ec))))

def common.cells(+z: X.Fixed, +u: Mm.Buffers, +p: U32, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, 1) == Some{d} : MB()}, +lo: N.Longer(u, Fr.Given(u, 1, q, d), 1), +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)),
  +le: Yes(U32.is_le(p, q)), +pu: {W.Size(u, 1) == Some{U32.mul(p, 16384)} : Mu()}, co: Bs.Common(z, 4, u)) -> Bs.Common(z, 4, Fr.Given(u, 1, q, d)):
  ((+c0, (+c1, +c5)), ((+prog, (+b1, +b2)), ((+cl, (+ze, +bi)), +ec))) = co
  +e0 = {Fr.given.other(d, u, 1, q, 0, {==}) : {Mm.Buffers.at(Fr.Given(u, 1, q, d), 0) == Mm.Buffers.at(u, 0) : MB()}}
  ((kept(u, 1, q, d, lo, 0, 0, 4, c0), (kept(u, 1, q, d, lo, 0, 1, 0, c1), kept(u, 1, q, d, lo, 0, 5, 0, c5))),
    (((%Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, 1, q, d), 3), Mm.Buffers.at(u, 3), Fr.given.other(d, u, 1, q, 3, {==})) : {_ == First(z) : MB()}; prog),
      (blank.grow(u, 1, p, q, d, ed, lo, lp, lq, le, pu, b1),
        Ke.blank(u, Fr.Given(u, 1, q, d), 2, Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, 1, q, d), 2), Mm.Buffers.at(u, 2), Fr.given.other(d, u, 1, q, 2, {==})), b2))),
    ((clear.same(Bs.Two(z), u, Fr.Given(u, 1, q, d), e0, cl), (zeros.same(u, Fr.Given(u, 1, q, d), e0, ze), big.same(u, Fr.Given(u, 1, q, d), e0, bi))), early.kept(u, 1, q, d, lo, ec))))

def common.bytes(+z: X.Fixed, +u: Mm.Buffers, +p: U32, +q: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, 2) == Some{d} : MB()}, +lo: N.Longer(u, Fr.Given(u, 2, q, d), 2), +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)),
  +le: Yes(U32.is_le(p, q)), +pu: {W.Size(u, 2) == Some{U32.mul(p, 16384)} : Mu()}, co: Bs.Common(z, 4, u)) -> Bs.Common(z, 4, Fr.Given(u, 2, q, d)):
  ((+c0, (+c1, +c5)), ((+prog, (+b1, +b2)), ((+cl, (+ze, +bi)), +ec))) = co
  +e0 = {Fr.given.other(d, u, 2, q, 0, {==}) : {Mm.Buffers.at(Fr.Given(u, 2, q, d), 0) == Mm.Buffers.at(u, 0) : MB()}}
  ((kept(u, 2, q, d, lo, 0, 0, 4, c0), (kept(u, 2, q, d, lo, 0, 1, 0, c1), kept(u, 2, q, d, lo, 0, 5, 0, c5))),
    (((%Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, 2, q, d), 3), Mm.Buffers.at(u, 3), Fr.given.other(d, u, 2, q, 3, {==})) : {_ == First(z) : MB()}; prog),
      (Ke.blank(u, Fr.Given(u, 2, q, d), 1, Equal.sym(MB(), Mm.Buffers.at(Fr.Given(u, 2, q, d), 1), Mm.Buffers.at(u, 1), Fr.given.other(d, u, 2, q, 1, {==})), b1),
        blank.grow(u, 2, p, q, d, ed, lo, lp, lq, le, pu, b2))),
    ((clear.same(Bs.Two(z), u, Fr.Given(u, 2, q, d), e0, cl), (zeros.same(u, Fr.Given(u, 2, q, d), e0, ze), big.same(u, Fr.Given(u, 2, q, d), e0, bi))), early.kept(u, 2, q, d, lo, ec))))

# The end of the dispatch
# -----------------------

def puts.got(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +in4: Wa.In(Fr.Given(u, a, q, d), 4), +in0: Wa.In(Gave(u, a, q, d), 0)) -> Pu.Puts([4, 0], Fr.Given(u, a, q, d), Got(u, a, q, d)):
  (q, (Gave(u, a, q, d), ({==}, (Wh.puts(Fr.Given(u, a, q, d), 4, q, in4), (0, (Got(u, a, q, d), ({==}, (Wh.puts(Gave(u, a, q, d), 0, 0, in0), {==}))))))))

def control.zero(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +in0: Wa.In(Gave(u, a, q, d), 0)) -> S.Control.is(Got(u, a, q, d), 0, 0):
  Pt.do.read([Pt.Put{0, 0}], Gave(u, a, q, d), 0, Gi.has.in(Gave(u, a, q, d), 0, in0))

def control.four(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +in4: Wa.In(Fr.Given(u, a, q, d), 4), +in0: Wa.In(Gave(u, a, q, d), 0)) -> S.Control.is(Got(u, a, q, d), 4, q):
  Equal.trans(Mu(), Me.Read(Got(u, a, q, d), 0, 4), Me.Read(Gave(u, a, q, d), 0, 4), Some{q}, Wh.kept(Gave(u, a, q, d), 0, 0, 4, in0, {==}), Pt.do.read([Pt.Put{4, q}], Fr.Given(u, a, q, d), 4, Gi.has.in(Fr.Given(u, a, q, d), 4, in4)))

def count.got(+u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), +in0: Wa.In(Gave(u, a, q, d), 0), h: B.Count.zero(u)) -> B.Count.zero(Got(u, a, q, d)):
  match h:
    case Inl{+z}:
      Inl{got.zero(u, a, q, d, lo, in4, in0, 40, 0, {==}, {==}, z)}
    case Inr{Tuple{+b, Tuple{+r1, Tuple{+x, +r2}}}}:
      Inr{(got.zero(u, a, q, d, lo, in4, in0, 54, 8192, {==}, {==}, b), (got.other(u, a, q, d, lo, 1, 128, 0, {==}, r1), (x, got.other(u, a, q, d, lo, 2, 0, x, {==}, r2))))}

def common.got(+z: X.Fixed, +fine: X.Fixed.fine(z), +u: Mm.Buffers, +a: U32, +q: U32, +d: Mm.Buffer, +lo: N.Longer(u, Fr.Given(u, a, q, d), a), +in4: Wa.In(Fr.Given(u, a, q, d), 4), +in0: Wa.In(Gave(u, a, q, d), 0),
  +cz: B.Count.zero(u), c4: Bs.Common(z, 4, Fr.Given(u, a, q, d))) -> Bs.Common(z, 0, Got(u, a, q, d)):
  Ke.common(z, 4, 0, [4, 0], Fr.Given(u, a, q, d), Got(u, a, q, d), fine, puts.got(u, a, q, d, in4, in0), {==}, {==}, control.zero(u, a, q, d, in0), Inr{count.got(u, a, q, d, lo, in4, in0, cz)}, c4)
