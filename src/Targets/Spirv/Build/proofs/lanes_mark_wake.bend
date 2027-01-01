# A dispatch ends while the machine is at a mark
# =============================================
#
# As wake.same5 of ../../Link/proofs/ruled_exp.bend, and the words that the end of the dispatch and the host write are the first eleven (Few). LEMMA puts: so they are an answer that the turns with the cells know (N.Break.puts).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Link/proofs/buffers.bend as Bf
import ../../Link/proofs/step.bend as Sp
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Sl0
import ../../Link/proofs/exp.bend as Own
import ../../../../Shared/proofs/nat.bend as Na0
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Grp
import ../../Model/shared/shared/tree.bend as Mtr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_twin.bend as Pt
import ../../Machine/proofs/floats/numbers.bend as Fl0
import ../../../../Shared/proofs/numop.bend as Nop
import ./lanes_state.bend as Ls
import ./lanes_now.bend as Nw
import ./lanes_asks_walk.bend as Aw0

# The turns go on
# ---------------

# each of these words is one of the first eleven
def Few(ws: List<&2, Lo.Low>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Lo.Low{+i, _}, rest}:
      K.P2({U32.is_lt(i, 11) == True{} : Bool}, Few(rest))

def few(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +t: Nat) -> Few(List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t))):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def Woke(+ru: Qr.Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
      K.P2(L.Le(k, 1n), K.P2(K.P2(Few(ws), Lo.Lows(ws, m, m2)), K.P2(Aw.Calm(m2, two),
        K.P2({Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>},
          Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io))))))>>>>>>

def idle.of(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Sure.Step(ru, c, most) == Sl0.After(0, a, Md.Serve(0, m5, a, n, Sp.Rest(ts, io), most), most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, lr)
  +m_r = Md.Ready(m5, t)
  +g_r = Lo.big.move(m5, m_r, g5, Lo.size(Ov.Given(t), m5, m_r, 0, lr))
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two},
    Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  +r0_r = Ov.stays(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), m_r, 0, 0,
    Lo.wrote(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), Lo.big.move(m5, Sv.Spirv.with_control(m5, 0, 0), g5, W.size(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), 0, Lo.wrote(m5, 0, 0, g5, {==}))), {==}),
    {==}, W.there(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), Lo.wrote(m5, 0, 0, g5, {==})))
  +one_r = Ov.after(m5, t, 1, 0, g5, {==}, {==}, one5)
  +r4_r = Equal.trans(Maybe<&2, U32>, Me.Read(m_r, 3, 4), Me.Read(m5, 3, 4), Some{two}, Lo.other(Ov.Given(t), m5, m_r, 3, 4, lr, {==}), r4_5)
  +er5 = Equal.trans(Maybe<&2, U32>, Me.Read(m_r, 0, 5), Me.Read(m5, 0, 5), Me.Read(m, 0, 5),
    Own.read5.given(m5, t, g5), Own.read5.keeps(m, m5, pc, fp, alt, sp, acc, l))
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts),
    ({==}, ((few(pc, fp, alt, sp, acc, t), lall), ((g_r, (r0_r, (one_r, r4_r))), (er5,
      (Aw.kept.move(Sure.Step(ru, c, most), Sl0.Idle(Md.Shared(most), Md.Next(m5, Sp.Rest(ts, io))), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), e, Ac.idle(Md.Shared(most), Md.Next(m5, Sp.Rest(ts, io)), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), Ov.next(m5, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k))), Na.bits.le(t))))))))))))

def idle.in(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Qr.Served(ru, c, m, pc, fp, alt, sp, acc, Sp.Rest(ts, io), most, 0, a, n)) ->
  Woke(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+m5, (e, (k, l))) = h
  idle.of(ru, c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4, m5, e, k, l)

def idle.at(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), +nz: Ov.Yes(U32.is_ne(fp, 0)), +st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  Woke(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+a, +i) = h3
  (+n, j) = h4
  idle.in(ru, c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4,
    Qr.over(ru, c, m, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io), most, 0, a, n, g, l, st, i, j, Qr.asked(m, fp, 0, a, st, i, nz)))

def wake.of(+ru: Qr.Rule, up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  match up l h:
    case True{} l0 h0:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ((Unit{}, {==}), ((g, (st, (one, r4))), ({==}, (l0, h0)))))))))))
    case False{} l0 _:
      idle.at(ru, c, m, pc, fp, alt, sp, two, acc, left, b, ts, io, most, g, nz, st, one, r4, l0,
        Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  calm: Aw.Calm(m, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  at: Sp.At(c, m, pc, fp, alt, sp, two, acc, io)) ->
  Woke(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (g, (st, (one, r4))) = calm
  (+up, (+left, (+b, (+ts, (l, h))))) = at
  wake.of(ru, up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, io, most, g, st, one, r4, nz, l, h)

# What the lane sees then
# -----------------------

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def apart.if(b: Bool, +i: U32, +q: Nat, +f: Pc.Fits(Nat.add(11n, q)), +l: {U32.is_lt(i, 11) == True{} : Bool}, e: {U32.is_eq(Grp.U(Nat.add(11n, q)), i) == b : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({False{} == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(Grp.U(Nat.add(11n, q)), 11), False{}, Equal.sym(Bool, U32.is_lt(Grp.U(Nat.add(11n, q)), 11), True{}, (%Equal.sym(U32, Grp.U(Nat.add(11n, q)), i, Nop.eq.of(Grp.U(Nat.add(11n, q)), i, e)) : {U32.is_lt(_, 11) == True{} : Bool}; l)), Fl0.lt.no(Nat.add(11n, q), 11n, f, {==}, K.le.add(11n, q))))
    case False{}:
      {==}

def apart(+i: U32, +q: Nat, +f: Pc.Fits(Nat.add(11n, q)), +l: {U32.is_lt(i, 11) == True{} : Bool}) -> {W.Apart(0, i, 0, Grp.U(Nat.add(11n, q))) == True{} : Bool}:
  apart.if(U32.is_eq(Grp.U(Nat.add(11n, q)), i), i, q, f, l, {==})

# the word 11 + q is as it was
def word(ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +q: Nat, +f: Pc.Fits(Nat.add(11n, q)), fw: Few(ws), h: Lo.Lows(ws, m, m2)) -> {Me.Read(m, 0, Grp.U(Nat.add(11n, q))) == Me.Read(m2, 0, Grp.U(Nat.add(11n, q))) : Mu()}:
  match ws fw h:
    case Nil{} _ h0:
      Equal.cong(Mm.Buffers, Mu(), d => Me.Read(d, 0, Grp.U(Nat.add(11n, q))), m, m2, h0)
    case Con{Lo.Low{+i, +x}, +rest} Tuple{+l, fr} Tuple{+d, Tuple{_, Tuple{w, hr}}}:
      +j = Grp.U(Nat.add(11n, q))
      Equal.trans(Mu(), Me.Read(m, 0, j), Me.Read(d, 0, j), Me.Read(m2, 0, j), Equal.sym(Mu(), Me.Read(d, 0, j), Me.Read(m, 0, j), W.other(m, 0, i, x, d, 0, j, w, apart(i, q, f, l))), word(rest, d, m2, q, f, fr, hr))

# n of the words from 11 + q on
def words(n: Nat, +t: Nat, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +q: Nat, +f: Pc.Fits(Nat.add(Nat.add(11n, q), t)), +le: Li.Le(n, t), +fw: Few(ws), +h: Lo.Lows(ws, m, m2)) -> Ls.Words.both(n, m, 0, Nat.add(11n, q), m2, 0, Nat.add(11n, q)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (word(ws, m, m2, Nat.add(q, p), Pt.fits.at(t, Nat.add(11n, q), p, f, le), fw, h), words(p, t, ws, m, m2, q, f, Aw0.less(p, t, le), fw, h))

def longer(+m: Mm.Buffers, +m2: Mm.Buffers, +c: U32, +n: U32, +s: {W.Size(m, c) == Some{n} : Mu()}, +e: {Mm.Buffers.at(m2, c) == Mm.Buffers.at(m, c) : MB()}) -> Nw.Longer(m, m2, c):
  (n, (s, Aw0.alike(U32.to_nat(n), m, m2, c, Equal.sym(MB(), Mm.Buffers.at(m2, c), Mm.Buffers.at(m, c), e))))

# LEMMA. n1: how many pages the memory has, n2: the length of the arrays
def puts(+two: Nat, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +n1: U32, +n2: U32, +fits: Pc.Fits(Sl.Slice.size(two)), +z: Ls.Control.is(m, 0, 0), +z2: Ls.Control.is(m2, 0, 0), +s1: Nw.Pages.are(m, 1, n1), +s2: {W.Size(m, 2) == Some{n2} : Mu()}, +fw: Few(ws), +h: Lo.Lows(ws, m, m2)) -> Nw.Break.puts(m, m2, two):
  +r = Nat.sub(Sl.Slice.size(two), 39n)
  +e1 = {Bf.low(ws, m, m2, 1, {==}, h) : {Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : MB()}}
  +e2 = {Bf.low(ws, m, m2, 2, {==}, h) : {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : MB()}}
  ((z2, (words(23n, 23n, ws, m, m2, 0n, {==}, {==}, fw, h), ((Inl{z}, (n1, (n1, ((s1, Aw0.are.at(m2, m, n1, e1, s1)), (Aw0.refl.u(n1), Inl{{==}}))))), (Inl{z}, (words(3n, 3n, ws, m, m2, 24n, {==}, {==}, fw, h), (words(r, r, ws, m, m2, 28n, fits, Aw0.refl(r), fw, h),
    (Inl{Equal.sym(Mu(), Me.Read(m, 0, 34), Me.Read(m2, 0, 34), word(ws, m, m2, 23n, {==}, fw, h))}, (Inl{Equal.sym(Mu(), Me.Read(m, 0, 38), Me.Read(m2, 0, 38), word(ws, m, m2, 27n, {==}, fw, h))},
      (longer(m, m2, 1, U32.mul(n1, 16384), Aw0.size.of(m, n1, s1), e1), (longer(m, m2, 2, n2, s2, e2), Bf.low(ws, m, m2, 3, {==}, h))))))))))), (Equal.cong(MB(), Maybe<&2, Mtr.Tree<Word(Nm.n32())>>, d => Nw.Buffer.all(d), Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e2), Lo.size(ws, m, m2, 0, h)))
