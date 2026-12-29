import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../impl.bend as Lk
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./layout.bend as Ly
import ./host_step.bend as Hs
import ./exp.bend as Ex

# L8 Control & Call Simulation Proofs
# ===================================
#
# End-to-end model-step simulation lemmas for control-flow, argument passing,
# tail jumps, dynamic gotos, runtime calls, returns, and traps.

# Section 1: List, U32, and Address Algebra
# -----------------------------------------

def Out.xs(o: Cd.Out) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}:
      xs

def out.uses.xs(o: Cd.Out, +d: Nat) -> {Out.xs(Cd.Out.uses(o, d)) == Out.xs(o) : List<&2, Cd.Instr>}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.ins.xs(o: Cd.Out, +i: Cd.Instr) -> {Out.xs(Cd.Out.ins(o, i)) == Con{i, Out.xs(o)} : List<&2, Cd.Instr>}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def number.k(n: Re.Nums, +x: U32) -> {Re.Number(n, Cd.Word32.k{x}) == x : U32}:
  match n:
    case Re.Nums{_, _}:
      {==}

def snoc.len(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {List.length(&2, Nt.Wd, Nt.Wds.snoc(ws, w)) == 1n+List.length(&2, Nt.Wd, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Wd, Nt.Wds.snoc(rest, w)), 1n+List.length(&2, Nt.Wd, rest), snoc.len(rest, w))

def snoc.app(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nt.Wds.snoc(ws, w) == List.append(&2, Nt.Wd, ws, [w]) : List<&2, Nt.Wd>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, zs => Con{x, zs}, Nt.Wds.snoc(rest, w), List.append(&2, Nt.Wd, rest, [w]), snoc.app(rest, w))

def app.snoc.cons(+acc: List<&2, Nt.Wd>, +w: Nt.Wd, +rest: List<&2, Nt.Wd>) ->
  {List.append(&2, Nt.Wd, Nt.Wds.snoc(acc, w), rest) == List.append(&2, Nt.Wd, acc, Con{w, rest}) : List<&2, Nt.Wd>}:
  Equal.trans(List<&2, Nt.Wd>,
    List.append(&2, Nt.Wd, Nt.Wds.snoc(acc, w), rest),
    List.append(&2, Nt.Wd, List.append(&2, Nt.Wd, acc, [w]), rest),
    List.append(&2, Nt.Wd, acc, Con{w, rest}),
    Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, zs => List.append(&2, Nt.Wd, zs, rest), Nt.Wds.snoc(acc, w), List.append(&2, Nt.Wd, acc, [w]), snoc.app(acc, w)),
    K.app.assoc(Nt.Wd, acc, [w], rest))

def at.add2(+k: Nat) -> {U32.add(St.At(k), 2) == St.At(1n+k) : U32}:
  %Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : {U32.add(_, 2) == St.At(1n+k) : U32}
  %Equal.sym(U32, St.At(1n+k), Gr.U(2n+Nat.double(k)), St.at.u(1n+k)) : {U32.add(Gr.U(Nat.double(k)), 2) == _ : U32}
  Gr.eq([Nat.double(k)], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{2}}, Gr.G.n{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, {==})

def add2.add1(+x: U32) -> {U32.add(U32.add(x, 2), 1) == U32.add(x, 3) : U32}:
  Gr.eq([], [x], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{3}}, {==})

def fp.swap(+sp: Nat, +top: Nat, bank: Bool) -> {Fr.Alt(sp, top, bank) == Fr.Fp(sp, top, Bool.not(bank)) : Nat}:
  match bank:
    case False{}:
      {==}
    case True{}:
      {==}

def alt.swap(+sp: Nat, +top: Nat, bank: Bool) -> {Fr.Fp(sp, top, bank) == Fr.Alt(sp, top, Bool.not(bank)) : Nat}:
  match bank:
    case False{}:
      {==}
    case True{}:
      {==}

def u32.add1.succ(+k: Nat) -> {U32.add(U32.from_nat(k), 1) == U32.from_nat(1n+k) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(_, 1) == U32.from_nat(1n+k) : U32}
  %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.add(Gr.U(k), 1) == _ : U32}
  Gr.eq([k], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

def u32.or.zero(x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, w, Word.zero(32n)), w, Wd.or.zero(32n, w))

def u32.zero.or(x: U32) -> {U32.or(0, x) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Word.zero(32n), w), w, Wd.zero.or(32n, w))

def fits20.from_nat(+i: Nat, +hi: {N.fits(20n, i) == True{} : Bool}) ->
  {N.fits(20n, U32.to_nat(U32.from_nat(i))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, N.fits.more(20n, 12n, i, hi))) : {N.fits(20n, _) == True{} : Bool}
  hi

def room.fits.top(+m: Mm.Buffers, +top: Nat, hr: Fr.Room(m, top)) -> {N.fits(31n, top) == True{} : Bool}:
  +h1 : Li.Le(top, Fr.Frame.end(top)) =
    (%Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Fr.dbl.add(top)) : Li.Le(top, Nat.add(64n, Nat.add(_, Nat.mul(15n, Nat.double(top)))));
     Li.le([top, Nat.mul(15n, Nat.double(top))], [], Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Unit{}, {==}))
  N.fits.le(31n, top, Fr.Frame.end(top), h1, Fr.room.fits.end(m, top, hr))

def call.base.eq(+sp: Nat, +top: Nat, +hsp: Li.Le(1n+sp, 16n)) ->
  {U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top)))) == U32.from_nat(Fr.Base(1n+sp, top)) : U32}:
  +hf = N.fits.le(32n, 1n+sp, 16n, hsp, {==})
  %Equal.sym(U32, U32.add(U32.from_nat(sp), 1), U32.from_nat(1n+sp), u32.add1.succ(sp)) :
    {U32.add(64, U32.mul(_, U32.from_nat(Nat.double(top)))) == U32.from_nat(Fr.Base(1n+sp, top)) : U32}
  %Equal.sym(U32, U32.mul(U32.from_nat(1n+sp), U32.from_nat(Nat.double(top))), Gr.U(Nat.mul(1n+sp, Nat.double(top))), Wr.u32.mul.nat(1n+sp, Nat.double(top), hf)) :
    {U32.add(64, _) == U32.from_nat(Fr.Base(1n+sp, top)) : U32}
  %Equal.sym(U32, U32.from_nat(Fr.Base(1n+sp, top)), Gr.U(Fr.Base(1n+sp, top)), N.u32.from(Fr.Base(1n+sp, top))) :
    {U32.add(64, Gr.U(Nat.mul(1n+sp, Nat.double(top)))) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(64n, Nat.mul(1n+sp, Nat.double(top)))), U32.add(Gr.U(64n), Gr.U(Nat.mul(1n+sp, Nat.double(top)))), Gr.nat(64n, Nat.mul(1n+sp, Nat.double(top))))

def call.alt.eq(+sp: Nat, +top: Nat, +hsp: Li.Le(1n+sp, 16n), +ht: {N.fits(31n, top) == True{} : Bool}) ->
  {U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top)))), O.Right(U32.from_nat(Nat.double(top)), 1n)) == U32.from_nat(Fr.Alt(1n+sp, top, False{})) : U32}:
  %Equal.sym(U32, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top)))), U32.from_nat(Fr.Base(1n+sp, top)), call.base.eq(sp, top, hsp)) :
    {U32.add(_, O.Right(U32.from_nat(Nat.double(top)), 1n)) == U32.from_nat(Fr.Alt(1n+sp, top, False{})) : U32}
  +eright : {O.Right(U32.from_nat(Nat.double(top)), 1n) == Gr.U(top) : U32} =
    (%Equal.sym(U32, U32.from_nat(Nat.double(top)), Gr.U(Nat.double(top)), N.u32.from(Nat.double(top))) : {O.Right(_, 1n) == Gr.U(top) : U32};
     Equal.trans(U32, O.Right(Gr.U(Nat.double(top)), 1n), Gr.U(Q.half(Nat.double(top))), Gr.U(top),
       Nu.right(1n, Nat.double(top), Q.fits.double(top, 31n, ht)),
       Equal.cong(Nat, U32, x => Gr.U(x), Q.half(Nat.double(top)), top, Rf.half.double(top))))
  %Equal.sym(U32, O.Right(U32.from_nat(Nat.double(top)), 1n), Gr.U(top), eright) :
    {U32.add(U32.from_nat(Fr.Base(1n+sp, top)), _) == U32.from_nat(Nat.add(Fr.Base(1n+sp, top), top)) : U32}
  %Equal.sym(U32, U32.from_nat(Fr.Base(1n+sp, top)), Gr.U(Fr.Base(1n+sp, top)), N.u32.from(Fr.Base(1n+sp, top))) :
    {U32.add(_, Gr.U(top)) == U32.from_nat(Nat.add(Fr.Base(1n+sp, top), top)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(Fr.Base(1n+sp, top), top)), Gr.U(Nat.add(Fr.Base(1n+sp, top), top)), N.u32.from(Nat.add(Fr.Base(1n+sp, top), top))) :
    {U32.add(Gr.U(Fr.Base(1n+sp, top)), Gr.U(top)) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(Fr.Base(1n+sp, top), top)), U32.add(Gr.U(Fr.Base(1n+sp, top)), Gr.U(top)), Gr.nat(Fr.Base(1n+sp, top), top))

def call.save.addr(+sp: Nat) -> {U32.add(O.Left(U32.from_nat(sp), 1n), 64) == St.At(Nat.add(32n, sp)) : U32}:
  %Equal.sym(U32, St.At(sp), Gr.U(Nat.double(sp)), St.at.u(sp)) : {U32.add(_, 64) == St.At(Nat.add(32n, sp)) : U32}
  %Equal.sym(U32, St.At(Nat.add(32n, sp)), Gr.U(Nat.double(Nat.add(32n, sp))), St.at.u(Nat.add(32n, sp))) : {U32.add(Gr.U(Nat.double(sp)), 64) == _ : U32}
  %Equal.sym(Nat, Nat.double(Nat.add(32n, sp)), Nat.add(64n, Nat.double(sp)), Rf.double.add(32n, sp)) : {U32.add(Gr.U(Nat.double(sp)), 64) == Gr.U(_) : U32}
  Gr.eq([Nat.double(sp)], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{64}}, Gr.G.n{Li.E.a{Li.E.k{64n}, Li.E.v{0n}}}, {==})

def number.fn(n: Re.Nums, +f: Nt.Fn, +place: U32, hp: Re.Place.at(n, f, place)) -> {Re.Number(n, Cd.Word32.fn{f}) == place : U32}:
  match n hp:
    case Re.Nums{+ps, _} e:
      %Equal.sym(Maybe<&2, U32>, Pl.Places.get(ps, Lk.Fn.key(f), 5), Some{place}, e) : {Lk.Found(_) == place : U32}
      {==}

def fun.word.lo(+n: Re.Nums, +f: Nt.Fn, +place: U32, +lo: U32, +hi: U32,
  hr: Re.Is(n, Nt.Wd.fun{f}, lo, hi), hp: Re.Place.at(n, f, place)) -> {lo == place : U32}:
  (_, (elo, _)) = hr
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.fn{f}), place, elo, number.fn(n, f, place, hp))

def exp.word.lo(+n: Re.Nums, +f: Nt.Fn, +place: U32, +lo: U32, +hi: U32,
  hr: Re.Is(n, Nt.Wd.exp{f}, lo, hi), hp: Re.Place.at(n, f, place)) -> {lo == place : U32}:
  (_, (elo, _)) = hr
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.fn{f}), place, elo, number.fn(n, f, place, hp))

def hdr.word.lo(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +place: U32, +lo: U32, +hi: U32,
  hr: Re.Is(n, Nt.Wd.hdr{m, f}, lo, hi), hp: Re.Place.at(n, f, place)) -> {lo == place : U32}:
  (_, (elo, _)) = hr
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.fn{f}), place, elo, number.fn(n, f, place, hp))

# Memory preservation (buf 1, buf 2, control word 5) and uniform step budgets
def Same125(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2(Ex.Same1(m, m2), K.P2(Ex.Same2(m, m2), {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}))

def same125.refl(+m: Mm.Buffers) -> Same125(m, m):
  ({==}, ({==}, {==}))

def same125.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  a: Same125(m, m1), b: Same125(m1, m2)) -> Same125(m, m2):
  (s1_1, (s2_1, r5_1)) = a
  (s1_2, (s2_2, r5_2)) = b
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 1), Mm.Buffers.at(m1, 1), Mm.Buffers.at(m, 1), s1_2, s1_1),
   (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2), s2_2, s2_1),
    Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m1, 0, 5), Me.Read(m, 0, 5), r5_2, r5_1)))

def same125.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +l: Lo.Lows(vs, m, m2), +er5: {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}) -> Same125(m, m2):
  (Ex.same1.low(vs, m, m2, l), (Ex.same2.low(vs, m, m2, l), er5))

def same125.put(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hge: Li.Le(6n, k)) -> Same125(m, m2):
  (Ex.same1.put(m, 0, St.At(k), l0, h0, m2, p, {==}),
   (Ex.same2.put(m, 0, St.At(k), l0, h0, m2, p, {==}),
    Ex.read5.put.ctl(m, k, l0, h0, m2, p, hk, hge)))

def ge6.add.r(+a: Nat, +b: Nat, h: Li.Le(6n, a)) -> Li.Le(6n, Nat.add(a, b)):
  Li.le([a, b], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (h, Unit{}), {==})

def Exps.budget(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      3n
    case Con{e, rest}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 2n), Exps.budget(rest))

def le.add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, hab: L.Le(a, b), hcd: L.Le(c, d)) -> L.Le(Nat.add(a, c), Nat.add(b, d)):
  Li.le([a, b, c, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hab, (hcd, Unit{})), {==})

def le.add3(+a: Nat, +b: Nat, +c: Nat, +x: Nat, +y: Nat, +z: Nat,
  ha: L.Le(a, x), hb: L.Le(b, y), hc: L.Le(c, z)) -> L.Le(Nat.add(Nat.add(a, b), c), Nat.add(x, Nat.add(y, z))):
  Li.le([a, b, c, x, y, z],
    [Li.Two{Li.E.v{0n}, Li.E.v{3n}}, Li.Two{Li.E.v{1n}, Li.E.v{4n}}, Li.Two{Li.E.v{2n}, Li.E.v{5n}}],
    Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}},
    (ha, (hb, (hc, Unit{}))), {==})

def out.top.need.go(b: Bool, +e: Nt.Exp, +t: Nat, +r: Cd.Out, +top: Nat,
  ht: Li.Le(t, top), ho: Li.Le(Ex.Out.top(Bool.pick(Cd.Out, b, r, Cd.Exp.put(e, t, t, r))), top)) ->
  K.P2(Li.Le(Bool.pick(Nat, b, t, 1n+t), top), Li.Le(Ex.Out.top(r), top)):
  match b ho:
    case True{} ho0:
      (ht, ho0)
    case False{} +ho0:
      +he = Ex.out.top.exp(e, t, t, r)
      (K.le.trans(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, r)), top,
         K.p2.fst(Li.Le(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, r))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Exp.put(e, t, t, r))), he), ho0),
       K.le.trans(Ex.Out.top(r), Ex.Out.top(Cd.Exp.put(e, t, t, r)), top,
         K.p2.snd(Li.Le(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, r))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Exp.put(e, t, t, r))), he), ho0))

def out.top.need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +top: Nat,
  ht: Li.Le(t, top), ho: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top)) ->
  K.P2(Li.Le(Cd.Exp.next(e, ok, t), top), Li.Le(Ex.Out.top(r), top)):
  out.top.need.go(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), e, t, r, top, ht, ho)

def out.top.next(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +top: Nat,
  ht: Li.Le(t, top), ho: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top)) ->
  Li.Le(Cd.Exp.next(e, ok, t), top):
  K.p2.fst(Li.Le(Cd.Exp.next(e, ok, t), top), Li.Le(Ex.Out.top(r), top), out.top.need(e, ok, t, r, top, ht, ho))

def out.top.rest(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +top: Nat,
  ht: Li.Le(t, top), ho: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top)) ->
  Li.Le(Ex.Out.top(r), top):
  K.p2.snd(Li.Le(Cd.Exp.next(e, ok, t), top), Li.Le(Ex.Out.top(r), top), out.top.need(e, ok, t, r, top, ht, ho))

def out.top.args_one(+op: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +top: Nat,
  ht: Li.Le(t, top), ho: Li.Le(Ex.Out.top(Cd.Args.one(op, x, i, t, r)), top)) ->
  Li.Le(Ex.Out.top(r), top):
  +h1 = out.top.rest(x, True{}, t, Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), top, ht, ho)
  %Ex.out.top.ins(r, Cd.Instr{op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}) : Li.Le(_, top)
  h1

def out.top.args_two(+op: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +top: Nat,
  +ht: Li.Le(t, top), +ho: Li.Le(Ex.Out.top(Cd.Args.two(op, x, y, i, t, r)), top)) ->
  Li.Le(Ex.Out.top(r), top):
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), i, r)
  +r1 = Cd.Exp.need(y, ok2, u, p)
  +hu = out.top.next(x, True{}, t, r1, top, ht, ho)
  +hr1 = out.top.rest(x, True{}, t, r1, top, ht, ho)
  +hp = out.top.rest(y, ok2, u, p, top, hu, hr1)
  %Ex.out.top.ins(r, Cd.Instr{op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), 0, Cd.Word32.k{U32.from_nat(i)}}) : Li.Le(_, top)
  hp

# Section 2: Operands (RefVal, RefHolds) and Generic Bl.Block Decoding
# --------------------------------------------------------------------

# Raw machine value held by a non-any operand Ref (independent of pc/kc)
def RefVal(r: Cd.Ref, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +fp: Nat) -> Data:
  match r:
    case Cd.Ref.local{j}:
      K.P2({N.fits(31n, Nat.add(j, fp)) == True{} : Bool},
        K.P2(Li.Le(6n, Nat.add(j, fp)), W.Holds(m, 0, St.At(Nat.add(j, fp)), lo, hi)))
    case Cd.Ref.const{wl, wh}:
      K.P2({lo == Re.Number(n, wl) : U32}, {hi == Re.Number(n, wh) : U32})
    case Cd.Ref.cell{j, k}:
      Sigma<&2, &2, U32, p =>
        K.P2({N.fits(31n, Nat.add(j, fp)) == True{} : Bool},
          K.P2(Li.Le(6n, Nat.add(j, fp)),
            K.P2({N.fits(20n, k) == True{} : Bool},
              K.P2(F.At(m, 0, St.At(Nat.add(j, fp)), p),
                W.Holds(m, 1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)), lo, hi)))))>
    case Cd.Ref.reg{i}:
      K.P2({N.fits(31n, U32.to_nat(i)) == True{} : Bool},
        K.P2(Li.Le(6n, U32.to_nat(i)), W.Holds(m, 0, St.At(U32.to_nat(i)), lo, hi)))
    case Cd.Ref.any{}:
      Empty

# An operand Ref holds Native word w in buffer m at frame base fp
def RefHolds(r: Cd.Ref, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +fp: Nat) -> Data:
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), RefVal(r, n, lo, hi, m, fp))>>

def NonCell(r: Cd.Ref) -> Data:
  match r:
    case Cd.Ref.cell{_, _}:
      Empty
    case _:
      Unit

def mode.e.noncell(r: Cd.Ref, +at: U32, h: NonCell(r)) -> {De.Mode.e(Cd.Ref.mode(r, at)) == 0 : U32}:
  match r h:
    case Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.cell{j, k} h0:
      Empty.absurd({De.Mode.e(Cd.Ref.mode(Cd.Ref.cell{j, k}, at)) == 0 : U32}, h0)
    case Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.any{} _:
      {==}

def wd.ref.noncell.of(+w: Nt.Wd, h: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>) -> NonCell(Cd.Wd.ref(w)):
  (+wl, (+wh, er)) = h
  %Equal.sym(Cd.Ref, Cd.Wd.ref(w), Cd.Ref.const{wl, wh}, er) : NonCell(_)
  Unit{}

def wd.ref.noncell(+w: Nt.Wd) -> NonCell(Cd.Wd.ref(w)):
  wd.ref.noncell.of(w, Bl.wd.ref.is_const(w))

def exp.ref.noncell(e: Nt.Exp, +t: Nat) -> NonCell(Cd.Exp.ref(e, False{}, t)):
  match e:
    case Nt.Exp.loc{_}:
      Unit{}
    case Nt.Exp.imm{w}:
      wd.ref.noncell(w)
    case Nt.Exp.reg{_}:
      Unit{}
    case Nt.Exp.load{_, _}:
      Unit{}
    case Nt.Exp.field{_, _, _}:
      Unit{}
    case Nt.Exp.byte{_, _}:
      Unit{}
    case Nt.Exp.op{_, _, _}:
      Unit{}
    case Nt.Exp.if{_, _, _, _, _}:
      Unit{}

def leaves.noncell(r: Cd.Ref, +e: Nt.Exp, +t: Nat, h: {Cd.Ref.leaves(r) == False{} : Bool}) -> NonCell(Cd.Exp.ref(e, Cd.Ref.leaves(r), t)):
  %Equal.sym(Bool, Cd.Ref.leaves(r), False{}, h) : NonCell(Cd.Exp.ref(e, _, t))
  exp.ref.noncell(e, t)

def ref.val.low(r: Cd.Ref, +ws: List<&2, Lo.Low>, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +l: Lo.Lows(ws, m, m2), h: RefVal(r, n, lo, hi, m, fp)) -> RefVal(r, n, lo, hi, m2, fp):
  match r h:
    case Cd.Ref.local{+j} Tuple{+hf, Tuple{+h6, hh}}:
      (hf, (h6, St.holds.low(ws, m, m2, 0, St.At(Nat.add(j, fp)), lo, hi, l, St.at.far.lo(Nat.add(j, fp), hf, h6), St.at.far.hi(Nat.add(j, fp), hf, h6), hh)))
    case Cd.Ref.const{_, _} h0:
      h0
    case Cd.Ref.cell{+j, +k} Tuple{+p, Tuple{+hf, Tuple{+h6, Tuple{+hk, Tuple{hp, hh}}}}}:
      (p, (hf, (h6, (hk,
        (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(Nat.add(j, fp))), Me.Read(m, 0, St.At(Nat.add(j, fp))), Some{p},
          Lo.other(ws, m, m2, 0, St.At(Nat.add(j, fp)), l, St.at.far.lo(Nat.add(j, fp), hf, h6)), hp),
         St.holds.low(ws, m, m2, 1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)), lo, hi, l, {==}, {==}, hh))))))
    case Cd.Ref.reg{+i} Tuple{+hf, Tuple{+h6, hh}}:
      (hf, (h6, St.holds.low(ws, m, m2, 0, St.At(U32.to_nat(i)), lo, hi, l, St.at.far.lo(U32.to_nat(i), hf, h6), St.at.far.hi(U32.to_nat(i), hf, h6), hh)))
    case Cd.Ref.any{} h0:
      Empty.absurd(Empty, h0)

def ref.holds.low(r: Cd.Ref, +ws: List<&2, Lo.Low>, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +l: Lo.Lows(ws, m, m2), h: RefHolds(r, n, w, m, fp)) -> RefHolds(r, n, w, m2, fp):
  (+lo, (+hi, (hr, hv))) = h
  (lo, (hi, (hr, ref.val.low(r, ws, n, lo, hi, m, m2, fp, l, hv))))

def ref.val.fn_const(n: Re.Nums, +f: Nt.Fn, +place: U32, +m: Mm.Buffers, +fp: Nat, hp: Re.Place.at(n, f, place)) ->
  RefVal(Cd.Ref.const{Cd.Word32.fn{f}, Cd.Word32.k{0}}, n, place, 0, m, fp):
  match n hp:
    case Re.Nums{+ps, +ls} hp0:
      (Equal.sym(U32, Re.Number(Re.Nums{ps, ls}, Cd.Word32.fn{f}), place, number.fn(Re.Nums{ps, ls}, f, place, hp0)), {==})

# Extract the constant-pool slice for y from Bl.Block's combined constant pool hk
def hk.for.y(x: Cd.Ref, +y: Cd.Ref, +at: U32, n: Re.Nums, +m: Mm.Buffers, +kc: U32,
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), n, Nil{}), m, kc)) ->
  De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(Cd.Ref.mode(x, at)))):
  match x n hk:
    case Cd.Ref.local{_} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.const{_, _} Re.Nums{_, _} Tuple{_, Tuple{_, h2}}:
      %De.add.two(kc) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 2)), Nil{}), n, Nil{}), m, _)
      h2
    case Cd.Ref.cell{_, _} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.reg{_} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.any{} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0

# Decode Ref.any{} from the 4-word instruction slice hc
def any.arg.of(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e0: U32, +d: Cd.Word32, n: Re.Nums, +m: Mm.Buffers, +ee: U32, +pc: U32, +fp: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, my, o, e0, d, Nil{}), n, Nil{}), m, pc)) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.const{}, 0, ee, pc, fp, m, l, h)>>:
  match mx my n hc:
    case Cd.Mode{+mv, +av, +iv, _} Cd.Mode{+lv, +bv, +jv, _} Re.Nums{+ps, +ls} Tuple{h0, Tuple{h1, _}}:
      +w0 = De.Pack(o, mv, lv, U32.or(e0, U32.or(iv, jv)))
      (w0, (av,
        ((%Equal.sym(U32, U32.add(pc, 0), pc, Bl.u32.add.zero(pc)) : F.At(m, 3, _, w0); h0),
         (%Equal.sym(U32, U32.add(U32.add(pc, 0), 1), U32.add(pc, 1), Equal.cong(U32, U32, z => U32.add(z, 1), U32.add(pc, 0), pc, Bl.u32.add.zero(pc))) : F.At(m, 3, _, av); h1))))

def ref.const.arg.of(+wl: Cd.Word32, +wh: Cd.Word32, +at: U32, +ee: U32, +pc: U32, +fp: Nat, +kc: U32, +tl: List<&2, Cd.Word32>,
  +n: Re.Nums, +m: Mm.Buffers, +lo: U32, +hi: U32,
  +eq: {U32.add(pc, at) == kc : U32}, +el: {lo == Re.Number(n, wl) : U32}, +eh: {hi == Re.Number(n, wh) : U32},
  hsplit: K.P2(De.Code(De.Link.words([wl, wh], n, Nil{}), m, kc), De.Code(De.Link.words(tl, n, Nil{}), m, U32.add(kc, U32.from_nat(List.length(&2, U32, De.Link.words([wl, wh], n, Nil{}))))))) ->
  Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.const{wl, wh}, at)) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(Cd.Ref.const{wl, wh}, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>:
  (hk2, _) = hsplit
  (O.Mode.const{}, ({==},
    (%Equal.sym(U32, lo, Re.Number(n, wl), el) : O.Arg(O.Mode.const{}, at, ee, pc, U32.from_nat(fp), m, _, hi);
     %Equal.sym(U32, hi, Re.Number(n, wh), eh) : O.Arg(O.Mode.const{}, at, ee, pc, U32.from_nat(fp), m, Re.Number(n, wl), _);
     Bl.const.arg(wl, wh, Nil{}, n, m, at, ee, pc, U32.from_nat(fp), kc, eq, hk2))))

# Decode any non-any Ref from RefVal + constant pool slice
def ref.val.arg(r: Cd.Ref, +at: U32, +ee: U32, +pc: U32, +fp: Nat, +kc: U32, +tl: List<&2, Cd.Word32>,
  +n: Re.Nums, +m: Mm.Buffers, +lo: U32, +hi: U32,
  +eq: {U32.add(pc, at) == kc : U32},
  ecell: @+j: Nat -> @+k: Nat -> {r == Cd.Ref.cell{j, k} : Cd.Ref} -> {ee == U32.from_nat(k) : U32},
  hv: RefVal(r, n, lo, hi, m, fp),
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(r, at), tl), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(r, at)) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(r, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>:
  match r ecell hv hk:
    case Cd.Ref.local{+j} _ Tuple{_, Tuple{_, hh}} _:
      (O.Mode.local{}, ({==}, (%St.at.place(j, fp) : O.Two(m, 0, _, lo, hi); hh)))
    case Cd.Ref.const{+wl, +wh} _ Tuple{+el, +eh} hk0:
      +hk1 = {(%Bl.link.words.app([wl, wh], n, De.Link.words(tl, n, Nil{})) : De.Code(_, m, kc);
        %Bl.link.append([wl, wh], tl, n, Nil{}) : De.Code(_, m, kc); hk0) : De.Code(List.append(&2, U32, De.Link.words([wl, wh], n, Nil{}), De.Link.words(tl, n, Nil{})), m, kc)}
      ref.const.arg.of(wl, wh, at, ee, pc, fp, kc, tl, n, m, lo, hi, eq, el, eh,
        Bl.code.split(De.Link.words([wl, wh], n, Nil{}), De.Link.words(tl, n, Nil{}), m, kc, hk1))
    case Cd.Ref.cell{+j, +k} ec Tuple{+p, Tuple{_, Tuple{_, Tuple{_, Tuple{hp, hh}}}}} _:
      +ee_k : {ee == U32.from_nat(k) : U32} = ec(j)(k)({==})
      +hp2 : F.At(m, 0, O.Left(U32.add(U32.from_nat(fp), U32.from_nat(j)), 1n), p) =
        (%St.at.place(fp, j) : F.At(m, 0, _, p); %K.add.comm(j, fp) : F.At(m, 0, St.At(_), p); hp)
      (O.Mode.cell{p}, ({==}, (hp2, (%Equal.sym(U32, ee, U32.from_nat(k), ee_k) : O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(_, 1n)), lo, hi); hh))))
    case Cd.Ref.reg{+i} _ Tuple{_, Tuple{_, hh}} _:
      +ei : {U32.add(i, 0) == U32.from_nat(U32.to_nat(i)) : U32} =
        Equal.trans(U32, U32.add(i, 0), i, U32.from_nat(U32.to_nat(i)), Bl.u32.add.zero(i), Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, U321.back(i)))
      (O.Mode.reg{}, ({==}, (%Equal.sym(U32, U32.add(i, 0), U32.from_nat(U32.to_nat(i)), ei) : O.Two(m, 0, O.Left(_, 1n), lo, hi); hh)))
    case Cd.Ref.any{} _ h0 _:
      Empty.absurd(Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.any{}, at)) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(Cd.Ref.any{}, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>, h0)

def ee.eq.noncell(+e0: U32, +x: Cd.Ref, +y: Cd.Ref, +at: U32, +a2: U32, hx: NonCell(x), hy: NonCell(y)) ->
  {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, at)), De.Mode.e(Cd.Ref.mode(y, a2)))) == e0 : U32}:
  +ex = mode.e.noncell(x, at, hx)
  +ey = mode.e.noncell(y, a2, hy)
  %Equal.sym(U32, De.Mode.e(Cd.Ref.mode(x, at)), 0, ex) : {U32.or(e0, U32.or(_, De.Mode.e(Cd.Ref.mode(y, a2)))) == e0 : U32}
  %Equal.sym(U32, De.Mode.e(Cd.Ref.mode(y, a2)), 0, ey) : {U32.or(e0, U32.or(0, _)) == e0 : U32}
  u32.or.zero(e0)

def cell.fits20(r: Cd.Ref, +at: U32, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +fp: Nat, hv: RefVal(r, n, lo, hi, m, fp)) ->
  {N.fits(20n, U32.to_nat(De.Mode.e(Cd.Ref.mode(r, at)))) == True{} : Bool}:
  match r hv:
    case Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.cell{_, +k} Tuple{_, Tuple{_, Tuple{_, Tuple{+hk, _}}}}:
      fits20.from_nat(k, hk)
    case Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.any{} h0:
      Empty.absurd({N.fits(20n, U32.to_nat(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, at)))) == True{} : Bool}, h0)

def noncell.absurd(-G: Type, +r: Cd.Ref, +j: Nat, +k: Nat, h: NonCell(r), e: {r == Cd.Ref.cell{j, k} : Cd.Ref}) -> G:
  Empty.absurd(G, (%e : NonCell(_); h))

# Universal Bl.Block -> S.Ins decoders:
# 1) both operands are Ref.any{}
def block.ins.none.of(+o: Ma.Op, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))) == e0 : U32},
  +he: {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc),
  ha: Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, l, h)>>) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>>>:
  (+xl, (+xh, +hx)) = ha
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
  (xl, (xh, (xl, (xh,
    (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, xl, xh);
     De.instr(m, pc, U32.from_nat(fp), o, mx, my, e0, d, Nil{}, n, O.Mode.const{}, O.Mode.const{}, xl, xh, xl, xh, {==}, {==}, he, hc, hx, hx))))))

def block.ins.none(+o: Ma.Op, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +he0: {N.fits(20n, U32.to_nat(e0)) == True{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{o, Cd.Ref.any{}, Cd.Ref.any{}, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>>>:
  (+hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
  +ee_eq = ee.eq.noncell(e0, Cd.Ref.any{}, Cd.Ref.any{}, at, U32.add(at, 0), Unit{}, Unit{})
  +he : {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), e0, ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; he0)
  block.ins.none.of(o, e0, d, n, m, pc, kc, fp, ee_eq, he, hc,
    any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, U32.from_nat(fp), hc))

# 2) x is a value operand (may be Ref.cell when e0 == 0), y is Ref.any{}
def block.ins.x.of(+o: Ma.Op, +x: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)) == U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))) : U32},
  +he: {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)), pc, U32.from_nat(fp), m, xl, xh))>,
  hay: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)), pc, U32.from_nat(fp), m, yl, yh)>>) ->
  Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))), Re.Number(n, d), xl, xh, yl, yh)>>:
  (+p, (+hm, hx)) = hpx
  (+yl, (+yh, hy)) = hay
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  (yl, (yh,
    (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, yl, yh);
     De.instr(m, pc, U32.from_nat(fp), o, mx, my, e0, d, Nil{}, n, p, O.Mode.const{}, xl, xh, yl, yh, hm, {==}, he, hc, hx, hy))))

def block.ins.x(+o: Ma.Op, +x: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +he0: {N.fits(20n, U32.to_nat(U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == True{} : Bool},
  ecell: @+j: Nat -> @+k: Nat -> {x == Cd.Ref.cell{j, k} : Cd.Ref} -> {U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))) == U32.from_nat(k) : U32},
  hx_val: RefVal(x, n, xl, xh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, Cd.Ref.any{}, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))), Re.Number(n, d), xl, xh, yl, yh)>>:
  (+hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  +ee_eq : {U32.or(e0, U32.or(De.Mode.e(mx), 0)) == U32.or(e0, De.Mode.e(mx)) : U32} =
    Equal.cong(U32, U32, z => U32.or(e0, z), U32.or(De.Mode.e(mx), 0), De.Mode.e(mx), u32.or.zero(De.Mode.e(mx)))
  +he : {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), 0)))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), 0)), U32.or(e0, De.Mode.e(mx)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; he0)
  block.ins.x.of(o, x, e0, d, n, m, pc, kc, fp, xl, xh, ee_eq, he, hc,
    ref.val.arg(x, at, U32.or(e0, U32.or(De.Mode.e(mx), 0)), pc, fp, kc, Nil{}, n, m, xl, xh, Bl.u32.sub.cancel(pc, kc),
      +j => +k => eq => Equal.trans(U32, U32.or(e0, U32.or(De.Mode.e(mx), 0)), U32.or(e0, De.Mode.e(mx)), U32.from_nat(k), ee_eq, ecell(j)(k)(eq)), hx_val, hk),
    any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, U32.or(De.Mode.e(mx), 0)), pc, U32.from_nat(fp), hc))

# 3) x is Ref.any{}, y is a NonCell value operand (used by Ma.Op.call)
def block.ins.y.of(+o: Ma.Op, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +yl: U32, +yh: U32,
  +ee_eq: {U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))) == e0 : U32},
  +he: {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc),
  hax: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, xl, xh)>>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))) == O.Mode.number(q) : U32}, O.Arg(q, De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))), U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>:
  (+xl, (+xh, +hx)) = hax
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(y, U32.add(at, 0))
  (xl, (xh,
    (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, yl, yh);
     De.instr(m, pc, U32.from_nat(fp), o, mx, my, e0, d, Nil{}, n, O.Mode.const{}, q, xl, xh, yl, yh, {==}, hl, he, hc, hx, hy))))

def block.ins.y(+o: Ma.Op, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +yl: U32, +yh: U32,
  +hy_nc: NonCell(y),
  +he0: {N.fits(20n, U32.to_nat(e0)) == True{} : Bool},
  hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, Cd.Ref.any{}, y, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>:
  (+hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +a2 = U32.add(at, 0)
  +my = Cd.Ref.mode(y, a2)
  +ee_eq = ee.eq.noncell(e0, Cd.Ref.any{}, y, at, a2, Unit{}, hy_nc)
  +he : {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(0, De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(0, De.Mode.e(my))), e0, ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; he0)
  +hk_y = hk.for.y(Cd.Ref.any{}, y, at, n, m, kc, hk)
  block.ins.y.of(o, y, e0, d, n, m, pc, kc, fp, yl, yh, ee_eq, he, hc,
    any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, U32.or(0, De.Mode.e(my))), pc, U32.from_nat(fp), hc),
    ref.val.arg(y, a2, U32.or(e0, U32.or(0, De.Mode.e(my))), pc, fp, U32.add(kc, 0), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, 0),
      +j => +k => eq => noncell.absurd({U32.or(e0, U32.or(0, De.Mode.e(my))) == U32.from_nat(k) : U32}, y, j, k, hy_nc, eq), hy_val, hk_y))

# 4) both x and y are NonCell value operands (arbitrary e0 fitting in 20 bits)
def block.ins.xy.nc.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))) == e0 : U32},
  +he: {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, xl, xh))>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == O.Mode.number(q) : U32}, O.Arg(q, De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh):
  (+p, (+hm, hx)) = hpx
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  %ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, yl, yh)
  De.instr(m, pc, U32.from_nat(fp), o, mx, my, e0, d, Nil{}, n, p, q, xl, xh, yl, yh, hm, hl, he, hc, hx, hy)

def block.ins.xy.nc(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hx_nc: NonCell(x), +hy_nc: NonCell(y),
  +he0: {N.fits(20n, U32.to_nat(e0)) == True{} : Bool},
  hx_val: RefVal(x, n, xl, xh, m, fp), hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e0, d}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh):
  (hc, (+hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +ee_eq = ee.eq.noncell(e0, x, y, at, a2, hx_nc, hy_nc)
  +he : {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), e0, ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; he0)
  +hk_y = hk.for.y(x, y, at, n, m, kc, hk)
  block.ins.xy.nc.of(o, x, y, e0, d, n, m, pc, kc, fp, xl, xh, yl, yh, ee_eq, he, hc,
    ref.val.arg(x, at, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh,
      Bl.u32.sub.cancel(pc, kc),
      +j => +k => eq => noncell.absurd({U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k) : U32}, x, j, k, hx_nc, eq), hx_val, hk),
    ref.val.arg(y, a2, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, U32.add(kc, Cd.Mode.size(mx)), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)),
      +j => +k => eq => noncell.absurd({U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k) : U32}, y, j, k, hy_nc, eq), hy_val, hk_y))

# 5) both x and y with e0 == 0 and at most one Ref.cell (used by arg_two / call_arg_two)
def block.ins.xy.e0.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +he: {N.fits(20n, U32.to_nat(U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, xl, xh))>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == O.Mode.number(q) : U32}, O.Arg(q, De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  (+p, (+hm, hx)) = hpx
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  (U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))),
    De.instr(m, pc, U32.from_nat(fp), o, mx, my, 0, d, Nil{}, n, p, q, xl, xh, yl, yh, hm, hl, he, hc, hx, hy))

def block.ins.xy.e0.noncell(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hx_nc: NonCell(x), hx_val: RefVal(x, n, xl, xh, m, fp), +hy_val: RefVal(y, n, yl, yh, m, fp),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc),
  +hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Mode.words(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Nil{})), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +ex = mode.e.noncell(x, at, hx_nc)
  +ee_eq : {U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == De.Mode.e(my) : U32} =
    (%Equal.sym(U32, De.Mode.e(mx), 0, ex) : {U32.or(0, U32.or(_, De.Mode.e(my))) == De.Mode.e(my) : U32};
     Equal.trans(U32, U32.or(0, U32.or(0, De.Mode.e(my))), U32.or(0, De.Mode.e(my)), De.Mode.e(my), u32.zero.or(U32.or(0, De.Mode.e(my))), u32.zero.or(De.Mode.e(my))))
  +he : {N.fits(20n, U32.to_nat(U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), De.Mode.e(my), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; cell.fits20(y, a2, n, yl, yh, m, fp, hy_val))
  +hk_y = hk.for.y(x, y, at, n, m, kc, hk)
  block.ins.xy.e0.of(o, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, he, hc,
    ref.val.arg(x, at, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh,
      Bl.u32.sub.cancel(pc, kc),
      +j2 => +k2 => eq => noncell.absurd({U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k2) : U32}, x, j2, k2, hx_nc, eq), hx_val, hk),
    ref.val.arg(y, a2, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, U32.add(kc, Cd.Mode.size(mx)), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)),
      +j2 => +k2 => eq => Equal.trans(U32, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), De.Mode.e(my), U32.from_nat(k2), ee_eq,
        Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, a2)), y, Cd.Ref.cell{j2, k2}, eq)), hy_val, hk_y))

def block.ins.xy.e0.go(+o: Ma.Op, x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  hx_val: RefVal(x, n, xl, xh, m, fp), hy_val: RefVal(y, n, yl, yh, m, fp),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc),
  +hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Mode.words(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Nil{})), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  match x hy_if hx_val hc hk:
    case Cd.Ref.cell{+j, +k} hyn Tuple{+p0, Tuple{+hf0, Tuple{+h60, Tuple{+hk20, Tuple{hp0, hh0}}}}} hc0 +hk0:
      +at = U32.sub(kc, pc)
      +a2 = U32.add(at, 0)
      +my = Cd.Ref.mode(y, a2)
      +hy_nc = hyn({==})
      +ey = mode.e.noncell(y, a2, hy_nc)
      +ee_eq : {U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == U32.from_nat(k) : U32} =
        (%Equal.sym(U32, De.Mode.e(my), 0, ey) : {U32.or(0, U32.or(U32.from_nat(k), _)) == U32.from_nat(k) : U32};
         Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(k), 0)), U32.or(U32.from_nat(k), 0), U32.from_nat(k), u32.zero.or(U32.or(U32.from_nat(k), 0)), u32.or.zero(U32.from_nat(k))))
      +he : {N.fits(20n, U32.to_nat(U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), U32.from_nat(k), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; fits20.from_nat(k, hk20))
      +hk_y = hk.for.y(Cd.Ref.cell{j, k}, y, at, n, m, kc, hk0)
      block.ins.xy.e0.of(o, Cd.Ref.cell{j, k}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, he, hc0,
        ref.val.arg(Cd.Ref.cell{j, k}, at, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh,
          Bl.u32.sub.cancel(pc, kc),
          +j2 => +k2 => eq => Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), U32.from_nat(k), U32.from_nat(k2), ee_eq,
            Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, 0)), Cd.Ref.cell{j, k}, Cd.Ref.cell{j2, k2}, eq)),
          (p0, (hf0, (h60, (hk20, (hp0, hh0))))), hk0),
        ref.val.arg(y, a2, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), pc, fp, U32.add(kc, 0), Nil{}, n, m, yl, yh,
          Bl.u32.sub.cancel.off(pc, kc, 0),
          +j2 => +k2 => eq => noncell.absurd({U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == U32.from_nat(k2) : U32}, y, j2, k2, hy_nc, eq), hy_val, hk_y))
    case Cd.Ref.local{+j} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(o, Cd.Ref.local{j}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.const{+wl, +wh} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(o, Cd.Ref.const{wl, wh}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.reg{+ri} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(o, Cd.Ref.reg{ri}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.any{} _ h0 _ _:
      Empty.absurd(Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>, h0)

def block.ins.xy.e0(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  hx_val: RefVal(x, n, xl, xh, m, fp), hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  (hc, (hk, _)) = hb
  block.ins.xy.e0.go(o, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, hy_if, hx_val, hy_val, hc, hk)

# Helper: extract the 4th word (d) of an instruction directly from Bl.Block
def block.d.at.of(mx: Cd.Mode, my: Cd.Mode, +o: Ma.Op, +e0: U32, +d: Cd.Word32, n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc)) ->
  F.At(m, 3, U32.add(pc, 3), Re.Number(n, d)):
  match mx my n hc:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _} Re.Nums{_, _} Tuple{_, Tuple{_, Tuple{_, Tuple{h3, _}}}}:
      %De.add.three(pc) : F.At(m, 3, _, Re.Number(n, d))
      h3

def block.d.at(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e0, d}, rest}, n, m, pc, kc)) ->
  F.At(m, 3, U32.add(pc, 3), Re.Number(n, d)):
  (hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  block.d.at.of(mx, my, o, e0, d, n, m, pc, hc)

# Helper: skipping k instructions in a Bl.Block advances pc by 4*k
def block.drop.step(+k: Nat, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  h: Sigma<&2, &2, U32, kc2 => Bl.Block(xs, n, m, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)), kc2)>) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(xs, n, m, U32.add(pc, U32.shln(U32.from_nat(1n+k), 2n)), kc2)>:
  (+kc2, hb) = h
  +ef = Ly.four.succ(k)
  +epc : {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) == U32.add(pc, U32.shln(U32.from_nat(1n+k), 2n)) : U32} =
    (%Equal.sym(U32, U32.shln(U32.from_nat(1n+k), 2n), U32.add(4, U32.shln(U32.from_nat(k), 2n)), ef) :
      {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) == U32.add(pc, _) : U32};
     Gr.eq([], [pc, U32.shln(U32.from_nat(k), 2n)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==}))
  (kc2, (%epc : Bl.Block(xs, n, m, _, kc2); hb))

def block.drop(xs: List<&2, Cd.Instr>, k: Nat, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  h: Bl.Block(xs, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(List.drop(&2, Cd.Instr, xs, k), n, m, U32.add(pc, U32.shln(U32.from_nat(k), 2n)), kc2)>:
  match xs k h:
    case _ 0n h0:
      (kc, (%Equal.sym(U32, U32.add(pc, 0), pc, Bl.u32.add.zero(pc)) : Bl.Block(xs, n, m, _, kc); h0))
    case Nil{} 1n+_ _:
      (kc, Unit{})
    case Con{Cd.Instr{_, +x, +y, _, _}, +rest} 1n++p Tuple{_, Tuple{_, hr}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
      block.drop.step(p, List.drop(&2, Cd.Instr, rest, p), n, m, pc, block.drop(rest, p, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(mx, my)), hr))

# Shared helper: stopping with control[0] == 6 reaches Outcome.no_result in <= 3 steps
def stop6.served(+c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32,
  +r: Md.Rest, +most: U32, +a: U32, +n: U32,
  hk1: L.Le(k1, 1n), hs: Ac.Served(Md.Step(Md.Steps(k1, c, most), most), m2, pc2, fp2, alt2, sp2, acc2, r, most, 6, a, n)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>:
  (_, (esrv, _)) = hs
  +ec = Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, 2n), c, most), Md.Step(Md.Step(Md.Steps(k1, c, most), most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
    Hs.steps.add(k1, 2n, c, most), esrv)
  (Nat.add(k1, 2n), (Li.le([k1], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}, (hk1, Unit{}), {==}), ec))

def stop6.words(+c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +left2: U32, +b2: Nat, +ts2: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), r0: Ov.Reads(m2, 0, 0, 6),
  hlive: Lv.Live(Md.Step(Md.Steps(k1, c, most), most), T.Kept{0, left2, pc2, fp2, alt2, sp2, two, acc2, m2}, b2, Md.Rest{ts2, gs, xs, qs}),
  h3: Sigma<&2, &2, U32, a => Ov.Reads(m2, 0, 3, a)>,
  h4: Sigma<&2, &2, U32, nv => Ov.Reads(m2, 0, 4, nv)>) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>:
  (+a, ha) = h3
  (+nv, hn) = h4
  stop6.served(c, k1, m2, pc2, fp2, alt2, sp2, acc2, Md.Rest{ts2, gs, xs, qs}, most, a, nv, hk1,
    Ac.over(Md.Step(Md.Steps(k1, c, most), most), m2, left2, pc2, fp2, alt2, sp2, two, acc2, b2, Md.Rest{ts2, gs, xs, qs}, most, 6, a, nv, g2, hlive, r0, ha, hn))

def stop6.none(+c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), r0: Ov.Reads(m2, 0, 0, 6),
  hst: Aw.Stopped(Md.Step(Md.Steps(k1, c, most), most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>:
  (+left2, (+b2, (+ts2, hlive))) = hst
  stop6.words(c, k1, m2, pc2, fp2, alt2, sp2, two, acc2, left2, b2, ts2, gs, xs, qs, most, hk1, g2, r0, hlive,
    Aw.word(m2, 3, g2, {==}), Aw.word(m2, 4, g2, {==}))

# Section 3: Ma.Op.go (Cd.Go)
# ---------------------------

def GoStep(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m2),
        K.P2(Same125(m, m2),
          K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
            Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)))))>>

def go.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Cd.Word32, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Same125(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 61, 0, Re.Number(n, d), xl, xh, yl, yh)>>>>) ->
  GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, Re.Number(n, d)), c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (+yl, (+yh, ins)))) = hins
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, Re.Number(n, d)), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, b, ts, gs, xs, qs, most, up,
    D.none(61, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, Re.Number(n, d), xl, xh, yl, yh, m2, False{}, U32.add(pc, Re.Number(n, d)), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, Re.Number(n, d), xl, xh, U32.from_nat(fp), m2,
      ins, Ch.go(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, Re.Number(n, d), xl, xh, yl, yh, m2), ({==}, {==})))
  (1n+k, (m2, (hk, (s3, (s125, (hi2,
    %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m2, U32.add(pc, Re.Number(n, d)), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
    at2))))))

def go.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, d}, rest}, n, m, pc, kc),
  wk: Ex.WokeCalm5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, Re.Number(n, d)), c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (+er5, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = same125.low(ws, m, m2, lw, er5)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, d}, rest}, n, m, m2, pc, kc, s3, hb)
  go.exec(n, top, two, s, vs, cs, bank, d, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, hi2, up,
    block.ins.none(Ma.Op.go{}, 0, d, rest, n, m2, pc, kc, fp, {==}, hb2))

# LAW: Ma.Op.go advances pc by Re.Number(n, d) in <= 2 steps, preserving Inv, Same125, and buffer 3
def go.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, d}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, Re.Number(n, d)), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  go.woke(n, top, two, s, vs, cs, bank, d, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hi, hb,
    Ex.wake.same5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Arithmetic for Cd.Far(kn, r): (1 + len(xs) - kn) << 2 == 4 + ((len(xs) - kn) << 2)
def nat.add.sub(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Nat.add(Nat.sub(a, b), b) == a : Nat}:
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+q h0:
      K.ff({Nat.add(0n, 1n+q) == 0n : Nat}, h0)
    case 1n+p 0n _:
      K.add.zero(1n+p)
    case 1n++p 1n++q h0:
      Equal.trans(Nat, Nat.add(Nat.sub(p, q), 1n+q), 1n+Nat.add(Nat.sub(p, q), q), 1n+p,
        K.add.succ(Nat.sub(p, q), q), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.sub(p, q), q), p, nat.add.sub(p, q, h0)))

def far.u32.sub(+len: Nat, +kn: Nat, hle: Li.Le(kn, len)) ->
  {U32.sub(U32.inc(U32.from_nat(len)), U32.from_nat(kn)) == U32.from_nat(1n+Nat.sub(len, kn)) : U32}:
  +es = nat.add.sub(len, kn, hle)
  %es : {U32.sub(U32.inc(U32.from_nat(_)), U32.from_nat(kn)) == U32.from_nat(1n+Nat.sub(len, kn)) : U32}
  %Equal.sym(U32, U32.from_nat(1n+Nat.add(Nat.sub(len, kn), kn)), Gr.U(1n+Nat.add(Nat.sub(len, kn), kn)), N.u32.from(1n+Nat.add(Nat.sub(len, kn), kn))) :
    {U32.sub(_, U32.from_nat(kn)) == U32.from_nat(1n+Nat.sub(len, kn)) : U32}
  %Equal.sym(U32, U32.from_nat(kn), Gr.U(kn), N.u32.from(kn)) :
    {U32.sub(Gr.U(1n+Nat.add(Nat.sub(len, kn), kn)), _) == U32.from_nat(1n+Nat.sub(len, kn)) : U32}
  %Equal.sym(U32, U32.from_nat(1n+Nat.sub(len, kn)), Gr.U(1n+Nat.sub(len, kn)), N.u32.from(1n+Nat.sub(len, kn))) :
    {U32.sub(Gr.U(1n+Nat.add(Nat.sub(len, kn), kn)), Gr.U(kn)) == _ : U32}
  Gr.eq([Nat.sub(len, kn), kn], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

def far.num(n: Re.Nums, +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs))) ->
  {Re.Number(n, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})) == U32.add(4, U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)) : U32}:
  match n:
    case Re.Nums{_, _}:
      +skip = Nat.sub(List.length(&2, Cd.Instr, rxs), kn)
      %Equal.sym(U32, cnt, U32.from_nat(List.length(&2, Cd.Instr, rxs)), ecnt) : {U32.shln(U32.sub(U32.inc(_), U32.from_nat(kn)), 2n) == U32.add(4, U32.shln(U32.from_nat(skip), 2n)) : U32}
      %Equal.sym(U32, U32.sub(U32.inc(U32.from_nat(List.length(&2, Cd.Instr, rxs))), U32.from_nat(kn)), U32.from_nat(1n+skip), far.u32.sub(List.length(&2, Cd.Instr, rxs), kn, hle)) :
        {U32.shln(_, 2n) == U32.add(4, U32.shln(U32.from_nat(skip), 2n)) : U32}
      Ly.four.succ(skip)

def go.far.fin(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs)),
  +hk: L.Le(k, 2n), +s3: Bl.Same3(m, m2), +s125: Same125(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  at2: Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, Re.Number(n, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs}))), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  hd: Sigma<&2, &2, U32, kc2 => Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m2, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2)>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Same125(m, m0),
          K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
            K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m0),
              Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>>:
  (+kc2, hdrop) = hd
  +d = Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})
  +skip = Nat.sub(List.length(&2, Cd.Instr, rxs), kn)
  +sp = List.length(&2, Fr.Saved, cs)
  +enum = far.num(n, kn, cnt, top_r, rxs, ecnt, hle)
  +epc : {U32.add(pc, Re.Number(n, d)) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(skip), 2n)) : U32} =
    (%Equal.sym(U32, Re.Number(n, d), U32.add(4, U32.shln(U32.from_nat(skip), 2n)), enum) :
      {U32.add(pc, _) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(skip), 2n)) : U32};
     Gr.eq([], [pc, U32.shln(U32.from_nat(skip), 2n)], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, {==}))
  (k, (m2, (kc2, (hk, (s3, (s125, (hdrop, (hi2, (%epc : Aw.At(Md.Steps(k, c, most), m2, _, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))))))))

def go.far.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})}, rxs}, n, m, pc, kc),
  hgo: GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, Re.Number(n, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs}))), c, m, acc, gs, xs, qs, most)) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Same125(m, m0),
          K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
            K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m0),
              Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>>:
  (_, (_, hbrest)) = hb
  (+k, (+m2, (+hk, (+s3, (+s125, (hi2, at2)))))) = hgo
  +skip = Nat.sub(List.length(&2, Cd.Instr, rxs), kn)
  +hbrest2 = Bl.block.same3(rxs, n, m, m2, U32.add(pc, 4), U32.add(kc, 0), s3, hbrest)
  go.far.fin(n, top, two, s, vs, cs, bank, kn, cnt, top_r, rxs, c, k, m, m2, pc, acc, gs, xs, qs, most, ecnt, hle, hk, s3, s125, hi2, at2,
    block.drop(rxs, skip, n, m2, U32.add(pc, 4), U32.add(kc, 0), hbrest2))

# LAW: Cd.Go(U32.from_nat(kn), r) jumps from pc to the last kn instructions of r and yields their Bl.Block
def go.far(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs)),
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Go(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Same125(m, m0),
          K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
            K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m0),
              Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>>:
  go.far.of(n, top, two, s, vs, cs, bank, kn, cnt, top_r, rxs, c, m, pc, kc, acc, gs, xs, qs, most, ecnt, hle, hb,
    go.step(n, top, two, s, vs, cs, bank, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs}), rxs, c, m, pc, kc, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hi, hb, at))

# Section 4: Argument Passing (`arg`, `arg_two`) and Tail Jumps (`jump*`, `Cd.Jump.put`)
# --------------------------------------------------------------------------------------

# Helpers for Alt-bank St.Words bounds
def alt.fits(+m: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +acc_vs: List<&2, Nt.Wd>,
  hr: Fr.Room(m, top), hsp: Li.Le(1n+sp, 16n), hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top)) ->
  {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), Fr.Alt(sp, top, bank))) == True{} : Bool}:
  +hswap = fp.swap(sp, top, bank)
  +hend = Li.le([List.length(&2, Nt.Wd, acc_vs), top, Fr.Fp(sp, top, Bool.not(bank)), Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}},
    (hacc, (Fr.fp.end(sp, top, Bool.not(bank)), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  %Equal.sym(Nat, Fr.Alt(sp, top, bank), Fr.Fp(sp, top, Bool.not(bank)), hswap) : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), _)) == True{} : Bool}
  N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), Fr.Fp(sp, top, Bool.not(bank))), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))

def alt.ge6(+sp: Nat, +top: Nat, +bank: Bool) -> Li.Le(6n, Fr.Alt(sp, top, bank)):
  +hswap = fp.swap(sp, top, bank)
  %Equal.sym(Nat, Fr.Alt(sp, top, bank), Fr.Fp(sp, top, Bool.not(bank)), hswap) : Li.Le(6n, _)
  Li.le([Fr.Fp(sp, top, Bool.not(bank))], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, Bool.not(bank)), Unit{}), {==})

def inv.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, (hr, _)) = hi
  hr

def inv.swap(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hacc: St.Words(vs2, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank))) ->
  Sp.Inv(n, top, two, s, vs2, cs, Bool.not(bank), m):
  (hcalm, (hroom, (his, (_, hcalls)))) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  (hcalm, (hroom, (his,
    ((%fp.swap(sp, top, bank) : St.Words(vs2, n, m, 0, _); hacc), hcalls))))

# Result of a single arg / arg_two step writing to Alt bank
def ArgStep(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs2: List<&2, Nt.Wd>, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
          K.P2(St.Words(acc_vs2, n, m3, 0, Fr.Alt(sp, top, bank)),
            Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)))))>>

def arg.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 51, ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(31n, Nat.add(i, alt)) == True{} : Bool} =
    (%K.add.comm(alt, i) : {N.fits(31n, _) == True{} : Bool}; Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(51, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.from_nat(alt), m2, m3,
      ins, Ch.arg(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp, {==}), s3),
     (Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2),
      (St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp_snoc, hf_k, rwx, hwords2),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
       at3))))))

def arg.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx2: RefHolds(x, n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs})) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, +hxv))) = hx2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +at = U32.sub(kc, pc)
  +ee_eq = u32.zero.or(De.Mode.e(Cd.Ref.mode(x, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; cell.fits20(x, at, n, xl, xh, m2, fp, hxv))
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hins0 = block.ins.x(Ma.Op.arg{}, x, 0, Cd.Word32.k{U32.from_nat(i)}, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), x, Cd.Ref.cell{j, k0}, eq)),
    hxv, hb2)
  +en = number.k(n, U32.from_nat(i))
  +hins = {(%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 51, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), _, xl, xh, yl, yh)>>; hins0) :
    Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 51, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), xl, xh, yl, yh)>>}
  arg.put(n, top, two, s, vs, cs, bank, acc_vs, wx, xl, xh, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)))

def arg.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, alt.ge6(sp, top, bank), alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hx2 = ref.holds.low(x, ws, n, wx, m, m2, fp, lw, hx)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.arg{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, m2, pc, kc, s3, hb)
  arg.exec(n, top, two, s, vs, cs, bank, acc_vs, x, wx, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, hx2, hb2, up)

# LAW: Ma.Op.arg writes 1 argument word to Alt bank at len(acc_vs) in <= 2 steps
def arg.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  arg.woke(n, top, two, s, vs, cs, bank, acc_vs, x, wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hi, hwords, hx, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.arg_two (writes 2 argument words to Alt bank at i and 1 + i)
def arg_two.put2(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Bl.Same3(m, m3),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi3: Sp.Inv(n, top, two, s, vs, cs, bank, m3),
  hwords3: St.Words(Nt.Wds.snoc(acc_vs, wx), n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 52, ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh),
  +hp1_pl: {T.Puts(m2, 0, S.Place(U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Nt.Wd, acc_vs))), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), 1n+List.length(&2, Nt.Wd, acc_vs))), yl, yh)) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+m4, +hp2) = can2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hr3 = inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +eaddr2 : {U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2) == St.At(Nat.add(alt, 1n+i)) : U32} =
    (%St.at.place(alt, i) : {U32.add(_, 2) == St.At(Nat.add(alt, 1n+i)) : U32};
     %Equal.sym(Nat, Nat.add(alt, 1n+i), 1n+Nat.add(alt, i), K.add.succ(alt, i)) : {U32.add(St.At(Nat.add(alt, i)), 2) == St.At(_) : U32};
     at.add2(Nat.add(alt, i)))
  +hp2_pl : {T.Puts(m3, 0, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), St.At(Nat.add(alt, 1n+i)), eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +elen1 : {Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt) == Nat.add(alt, 1n+i) : Nat} =
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, snoc.len(acc_vs, wx)) : {Nat.add(_, alt) == Nat.add(alt, 1n+i) : Nat}; K.add.comm(1n+i, alt))
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt)), yl, yh, m4) =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt), Nat.add(alt, 1n+i), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2)
  +hf_k2 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt), Nat.add(alt, 1n+i), elen1) : {N.fits(31n, _) == True{} : Bool};
     Fr.room.fits(m3, top, Nat.add(alt, 1n+i), hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)))
  +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m4, b, ts, gs, xs, qs, most, up,
    D.both(52, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.from_nat(alt), m2, m3, m4,
      ins, Ch.arg_two(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2), ({==}, {==}), hp1_pl, hp2_pl, add2.add1(S.Place(U32.from_nat(alt), U32.from_nat(i)))))
  (1n+k, (m4, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m3, 0, St.At(Nat.add(alt, 1n+i)), yl, yh, m4, hp2, {==}), s3_2),
     (Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m3, m4, 1n+i, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3),
      (St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, alt, hp2_snoc, hf_k2, rwy, hwords3),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m4, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
       at4))))))

def arg_two.put1(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 52, ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh)>,
  can1: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+ee, ins) = hins
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp1_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : {N.fits(31n, Nat.add(i, alt)) == True{} : Bool} =
    (%K.add.comm(alt, i) : {N.fits(31n, _) == True{} : Bool}; Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1)))
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp1_snoc, hf_k1, rwx, hwords2)
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp1, {==}), s3)
  +hr3 = inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  arg_two.put2(n, top, two, s, vs, cs, bank, acc_vs, wx, wy, xl, xh, yl, yh, ee, c, k, m, m2, m3, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3_2, hgs, hvs, hsp, hacc, hi3, hwords3, rwy, up, ins, hp1_pl,
    Fr.room.can(m3, top, Nat.add(alt, 1n+i), yl, yh, hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)))

def arg_two.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx2: RefHolds(x, n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy2: RefHolds(y, n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs})) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv))) = hx2
  (+yl, (+yh, (rwy, hyv))) = hy2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hins0 = block.ins.xy.e0(Ma.Op.arg_two{}, x, y, Cd.Word32.k{U32.from_nat(i)}, rest, n, m2, pc, kc, fp, xl, xh, yl, yh, hy_if, hxv, hyv, hb2)
  +en = number.k(n, U32.from_nat(i))
  +hins = {(%en : Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(fp), 52, ee, _, xl, xh, yl, yh)>; hins0) :
    Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(fp), 52, ee, U32.from_nat(i), xl, xh, yl, yh)>}
  arg_two.put1(n, top, two, s, vs, cs, bank, acc_vs, wx, wy, xl, xh, yl, yh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, rwy, up, hins,
    Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1)))

def arg_two.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, alt.ge6(sp, top, bank), alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hx2 = ref.holds.low(x, ws, n, wx, m, m2, fp, lw, hx)
  +hy2 = ref.holds.low(y, ws, n, wy, m, m2, fp, lw, hy)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.arg_two{}, x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, m2, pc, kc, s3, hb)
  arg_two.exec(n, top, two, s, vs, cs, bank, acc_vs, x, y, wx, wy, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hy_if, hi2, hwords2, hx2, hy2, hb2, up)

# LAW: Ma.Op.arg_two writes 2 argument words to Alt bank at len(acc_vs) and 1 + len(acc_vs) in <= 2 steps
def arg_two.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  arg_two.woke(n, top, two, s, vs, cs, bank, acc_vs, x, y, wx, wy, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hy_if, hi, hwords, hx, hy, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Result of a jump / goto step: swaps Fp/Alt (bank -> not bank) and jumps to place + 1
def JumpStep(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m2),
        K.P2(Sp.Inv(n, top, two, s, vs2, cs, Bool.not(bank), m2),
          Aw.At(Md.Steps(k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs))))>>

# Ma.Op.jump (62)
def jump.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 62, 0, Re.Number(n, f), xl, xh, yl, yh)>>>>) ->
  JumpStep(n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (+yl, (+yh, ins)))) = hins
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +place = Re.Number(n, f)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m2, b, ts, gs, xs, qs, most, up,
    D.none(62, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, 0, xl, xh, U32.from_nat(alt), m2,
      ins, Ch.jump(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, place, xl, xh, yl, yh, m2), ({==}, {==})))
  (1n+k, (m2, (hk, (s3, (inv.swap(n, top, two, s, vs, acc_vs, cs, bank, m2, hi2, hwords2),
    %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
    %fp.swap(sp, top, bank) :
      Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
    %alt.swap(sp, top, bank) :
      Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
    at2)))))

def jump.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep(n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, alt.ge6(sp, top, bank), alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc), hwords)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, m2, pc, kc, s3, hb)
  jump.exec(n, top, two, s, vs, acc_vs, cs, bank, f, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hi2, hwords2, up,
    block.ins.none(Ma.Op.jump{}, 0, f, rest, n, m2, pc, kc, fp, {==}, hb2))

# LAW: Ma.Op.jump swaps Fp/Alt and jumps to Re.Number(n, f) + 1 in <= 2 steps
def jump.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep(n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump.woke(n, top, two, s, vs, acc_vs, cs, bank, f, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hi, hwords, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.jump_one (63)
def jump_one.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 63, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Re.Number(n, f), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +place = Re.Number(n, f)
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(31n, Nat.add(i, alt)) == True{} : Bool} =
    (%K.add.comm(alt, i) : {N.fits(31n, _) == True{} : Bool}; Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)))
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp_snoc, hf_k, rwx, hwords2)
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(63, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.from_nat(alt), m2, m3,
      ins, Ch.jump_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp, {==}), s3),
     (inv.swap(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, m3, hi3, hwords3),
      %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
        Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
      %fp.swap(sp, top, bank) :
        Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
      %alt.swap(sp, top, bank) :
        Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
      at3)))))

def jump_one.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx2: RefHolds(x, n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs})) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv))) = hx2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +at = U32.sub(kc, pc)
  +ex = mode.e.noncell(x, at, hx_nc)
  +ee_eq : {U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))) == U32.from_nat(i) : U32} =
    (%Equal.sym(U32, De.Mode.e(Cd.Ref.mode(x, at)), 0, ex) : {U32.or(U32.from_nat(i), _) == U32.from_nat(i) : U32}; u32.or.zero(U32.from_nat(i)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; fits20.from_nat(i, hfi))
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hins0 = block.ins.x(Ma.Op.jump_one{}, x, U32.from_nat(i), f, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => noncell.absurd({U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))) == U32.from_nat(k0) : U32}, x, j, k0, hx_nc, eq), hxv, hb2)
  +hins = {(%ee_eq : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 63, _, Re.Number(n, f), xl, xh, yl, yh)>>; hins0) :
    Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 63, U32.from_nat(i), Re.Number(n, f), xl, xh, yl, yh)>>}
  jump_one.put(n, top, two, s, vs, acc_vs, cs, bank, f, wx, xl, xh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)))

def jump_one.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, alt.ge6(sp, top, bank), alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hx2 = ref.holds.low(x, ws, n, wx, m, m2, fp, lw, hx)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, m2, pc, kc, s3, hb)
  jump_one.exec(n, top, two, s, vs, acc_vs, cs, bank, f, x, wx, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hfi, hx_nc, hi2, hwords2, hx2, hb2, up)

# LAW: Ma.Op.jump_one writes the last arg to Alt bank, swaps Fp/Alt, and jumps to Re.Number(n, f) + 1 in <= 2 steps
def jump_one.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump_one.woke(n, top, two, s, vs, acc_vs, cs, bank, f, x, wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, hx_nc, hi, hwords, hx, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.jump_two (64)
def jump_two.put2(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Bl.Same3(m, m3),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi3: Sp.Inv(n, top, two, s, vs, cs, bank, m3),
  hwords3: St.Words(Nt.Wds.snoc(acc_vs, wx), n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 64, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Re.Number(n, f), xl, xh, yl, yh),
  +hp1_pl: {T.Puts(m2, 0, S.Place(U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Nt.Wd, acc_vs))), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), 1n+List.length(&2, Nt.Wd, acc_vs))), yl, yh)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+m4, +hp2) = can2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +place = Re.Number(n, f)
  +hr3 = inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +eaddr2 : {U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2) == St.At(Nat.add(alt, 1n+i)) : U32} =
    (%St.at.place(alt, i) : {U32.add(_, 2) == St.At(Nat.add(alt, 1n+i)) : U32};
     %Equal.sym(Nat, Nat.add(alt, 1n+i), 1n+Nat.add(alt, i), K.add.succ(alt, i)) : {U32.add(St.At(Nat.add(alt, i)), 2) == St.At(_) : U32};
     at.add2(Nat.add(alt, i)))
  +hp2_pl : {T.Puts(m3, 0, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), St.At(Nat.add(alt, 1n+i)), eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +elen1 : {Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt) == Nat.add(alt, 1n+i) : Nat} =
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, snoc.len(acc_vs, wx)) : {Nat.add(_, alt) == Nat.add(alt, 1n+i) : Nat}; K.add.comm(1n+i, alt))
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt)), yl, yh, m4) =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt), Nat.add(alt, 1n+i), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2)
  +hf_k2 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt), Nat.add(alt, 1n+i), elen1) : {N.fits(31n, _) == True{} : Bool};
     Fr.room.fits(m3, top, Nat.add(alt, 1n+i), hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)))
  +hi4 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m3, m4, 1n+i, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3)
  +hwords4 = St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, alt, hp2_snoc, hf_k2, rwy, hwords3)
  +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m4, b, ts, gs, xs, qs, most, up,
    D.both(64, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.from_nat(alt), m2, m3, m4,
      ins, Ch.jump_two(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2), ({==}, {==}), hp1_pl, hp2_pl, add2.add1(S.Place(U32.from_nat(alt), U32.from_nat(i)))))
  (1n+k, (m4, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m3, 0, St.At(Nat.add(alt, 1n+i)), yl, yh, m4, hp2, {==}), s3_2),
     (inv.swap(n, top, two, s, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, m4, hi4, hwords4),
      %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
        Aw.At(_, m4, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
      %fp.swap(sp, top, bank) :
        Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
      %alt.swap(sp, top, bank) :
        Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
      at4)))))

def jump_two.put1(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 64, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Re.Number(n, f), xl, xh, yl, yh),
  can1: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp1_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : {N.fits(31n, Nat.add(i, alt)) == True{} : Bool} =
    (%K.add.comm(alt, i) : {N.fits(31n, _) == True{} : Bool}; Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1)))
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp1_snoc, hf_k1, rwx, hwords2)
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp1, {==}), s3)
  +hr3 = inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  jump_two.put2(n, top, two, s, vs, acc_vs, cs, bank, f, wx, wy, xl, xh, yl, yh, c, k, m, m2, m3, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3_2, hgs, hvs, hsp, hacc, hi3, hwords3, rwy, up, ins, hp1_pl,
    Fr.room.can(m3, top, Nat.add(alt, 1n+i), yl, yh, hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)))

def jump_two.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x), +hy_nc: NonCell(y),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx2: RefHolds(x, n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy2: RefHolds(y, n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs})) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv))) = hx2
  (+yl, (+yh, (rwy, hyv))) = hy2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +ins = block.ins.xy.nc(Ma.Op.jump_two{}, x, y, U32.from_nat(i), f, rest, n, m2, pc, kc, fp, xl, xh, yl, yh, hx_nc, hy_nc, fits20.from_nat(i, hfi), hxv, hyv, hb2)
  jump_two.put1(n, top, two, s, vs, acc_vs, cs, bank, f, wx, wy, xl, xh, yl, yh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, rwy, up, ins,
    Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1)))

def jump_two.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x), +hy_nc: NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, alt.ge6(sp, top, bank), alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hx2 = ref.holds.low(x, ws, n, wx, m, m2, fp, lw, hx)
  +hy2 = ref.holds.low(y, ws, n, wy, m, m2, fp, lw, hy)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, m2, pc, kc, s3, hb)
  jump_two.exec(n, top, two, s, vs, acc_vs, cs, bank, f, x, y, wx, wy, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hfi, hx_nc, hy_nc, hi2, hwords2, hx2, hy2, hb2, up)

# LAW: Ma.Op.jump_two writes the last 2 args to Alt bank, swaps Fp/Alt, and jumps to Re.Number(n, f) + 1 in <= 2 steps
def jump_two.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x), +hy_nc: NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump_two.woke(n, top, two, s, vs, acc_vs, cs, bank, f, x, y, wx, wy, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, hx_nc, hy_nc, hi, hwords, hx, hy, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Abstract Exp.need runner for multi-argument Cd.Jump.put / Cd.Goto.put / Cd.Call.put / Nt.Ins.ret
# ------------------------------------------------------------------------------------------------

type Keep is Data:
  Keep.none{}
  Keep.ref{r: Cd.Ref, w: Nt.Wd}

def Keep.holds(kp: Keep, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat) -> Data:
  match kp:
    case Keep.none{}:
      Unit
    case Keep.ref{r, w}:
      RefHolds(r, n, w, m, fp)

def Ref.below(r: Cd.Ref, +t: Nat) -> Data:
  match r:
    case Cd.Ref.local{j}:
      Li.Le(1n+j, t)
    case Cd.Ref.cell{j, _}:
      Li.Le(1n+j, t)
    case _:
      Unit

def Keep.below(kp: Keep, +t: Nat) -> Data:
  match kp:
    case Keep.none{}:
      Unit
    case Keep.ref{r, _}:
      Ref.below(r, t)

def pick.ge(b: Bool, +t: Nat) -> Li.Le(t, Bool.pick(Nat, b, t, 1n+t)):
  match b:
    case True{}:
      K.le.refl(t)
    case False{}:
      K.le.succ(t, t, K.le.refl(t))

def pick.le(b: Bool, +t: Nat) -> Li.Le(Bool.pick(Nat, b, t, 1n+t), 1n+t):
  match b:
    case True{}:
      K.le.succ(t, t, K.le.refl(t))
    case False{}:
      K.le.refl(1n+t)

def exp.next.ge(+e: Nt.Exp, +ok: Bool, +t: Nat) -> Li.Le(t, Cd.Exp.next(e, ok, t)):
  pick.ge(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), t)

def exp.next.le(+e: Nt.Exp, +ok: Bool, +t: Nat) -> Li.Le(Cd.Exp.next(e, ok, t), 1n+t):
  pick.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), t)

def NeedOne(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +dest: Nat, +t0: Nat, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +e: Nt.Exp, +w: Nt.Wd) -> Type:
  @+ok: Bool -> @+t: Nat -> @+r: Cd.Out -> @+acc_vs: List<&2, Nt.Wd> -> @+kp: Keep ->
    @+c: Md.Cfg -> @+m: Mm.Buffers -> @+pc: U32 -> @+kc: U32 ->
      Li.Le(t0, t) ->
      Li.Le(t, 1n+t0) ->
      Keep.below(kp, t) ->
      Bl.Block(Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc) ->
      Sp.Inv(n, top, two, s, vs, cs, bank, m) ->
      St.Words(acc_vs, n, m, 0, dest) ->
      Keep.holds(kp, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)) ->
      Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
        K.P2(Bl.Same3(m, m2),
          K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
            K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
              K.P2(St.Words(acc_vs, n, m2, 0, dest),
                K.P2(Keep.holds(kp, n, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  K.P2(Ref.below(Cd.Exp.ref(e, ok, t), Cd.Exp.next(e, ok, t)),
                    K.P2(RefHolds(Cd.Exp.ref(e, ok, t), n, w, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                      Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>

def Needs(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +dest: Nat, +t0: Nat, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Type:
  match es ws:
    case Nil{} Nil{}:
      Unit
    case Con{e, er} Con{w, wr}:
      Sigma<&1, &1, NeedOne(n, top, two, s, vs, cs, bank, dest, t0, acc, gs, xs, qs, most, e, w),
        _ => Needs(er, wr, n, top, two, s, vs, cs, bank, dest, t0, acc, gs, xs, qs, most)>
    case _ _:
      Empty

def JumpOut(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(Bl.Same3(m, m2),
      K.P2(Sp.Inv(n, top, two, s, vs2, cs, Bool.not(bank), m2),
        Aw.At(Md.Steps(k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs)))>>

def jump.out.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1),
  h2: JumpStep(n, top, two, s, vs2, cs, bank, place, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  JumpOut(n, top, two, s, vs2, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (_, (s3_2, (hi2, at2))))) = h2
  +sp = List.length(&2, Fr.Saved, cs)
  (Nat.add(k1, k2), (m2,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
     (hi2,
      %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
        Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
      at2))))

def jump.out.chain(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1),
  h2: JumpOut(n, top, two, s, vs2, cs, bank, place, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  JumpOut(n, top, two, s, vs2, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (s3_2, (hi2, at2)))) = h2
  +sp = List.length(&2, Fr.Saved, cs)
  (Nat.add(k1, k2), (m2,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
     (hi2,
      %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
        Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
      at2))))

def jump.put.one(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), f, r)), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(x, False{}, t), n, wx, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, [wx]), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (_, (hx1, at1))))))))))) = hn1
  +rxs = Out.xs(r)
  +ins1 : Cd.Instr = Cd.Instr{Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}
  +hb1a : Bl.Block(Con{ins1, rxs}, n, m1, pc1, kc1) =
    (%out.ins.xs(r, ins1) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  %snoc.app(acc_vs, wx) :
    JumpOut(n, top, two, s, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
  jump.out.step(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    jump_one.step(n, top, two, s, vs, acc_vs, cs, bank, f, Cd.Exp.ref(x, False{}, t), wx, rxs, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      hgs, hvs, hsp, hacc, hfi, exp.ref.noncell(x, t), hi1, hwords1, hx1, hb1a, at1))

def jump.put.two.y(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  s3_1: Bl.Same3(m, m1),
  hn2: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m1, m2),
      K.P2(Bl.Block(Out.xs(Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), List.length(&2, Nt.Wd, acc_vs), f, r)), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
          K.P2(St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(RefHolds(Cd.Exp.ref(x, False{}, t), n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
              K.P2(Ref.below(Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), Cd.Exp.next(y, False{}, Cd.Exp.next(x, False{}, t))),
                K.P2(RefHolds(Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+pc2, (+kc2, (s3_2, (hb2, (hi2, (hwords2, (hx2, (_, (hy2, at2))))))))))) = hn2
  +u = Cd.Exp.next(x, False{}, t)
  +rxs = Out.xs(r)
  +ins2 : Cd.Instr = Cd.Instr{Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}
  +hb2a : Bl.Block(Con{ins2, rxs}, n, m2, pc2, kc2) =
    (%out.ins.xs(r, ins2) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +evs : {Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy) == List.append(&2, Nt.Wd, acc_vs, [wx, wy]) : List<&2, Nt.Wd>} =
    Equal.trans(List<&2, Nt.Wd>, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), List.append(&2, Nt.Wd, acc_vs, [wx, wy]),
      snoc.app(Nt.Wds.snoc(acc_vs, wx), wy), app.snoc.cons(acc_vs, wx, [wy]))
  %evs :
    JumpOut(n, top, two, s, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
  jump.out.chain(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    jump.out.step(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), Md.Steps(k1, c, most), k2, m1, m2, acc, gs, xs, qs, most, s3_2,
      jump_two.step(n, top, two, s, vs, acc_vs, cs, bank, f, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), wx, wy, rxs, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, gs, xs, qs, most,
        hgs, hvs, hsp, hacc, hfi, exp.ref.noncell(x, t), exp.ref.noncell(y, u), hi2, hwords2, hx2, hy2, hb2a, at2)))

def jump.put.two(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  hny: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, y, wy),
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Exp.need(y, False{}, Cd.Exp.next(x, False{}, t), Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), List.length(&2, Nt.Wd, acc_vs), f, r))), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(x, False{}, t), n, wx, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (hbel1, (hx1, at1))))))))))) = hn1
  +u = Cd.Exp.next(x, False{}, t)
  +rx = Cd.Exp.ref(x, False{}, t)
  jump.put.two.y(n, top, two, s, vs, acc_vs, cs, bank, f, x, y, wx, wy, t, r, c, k1, m, m1, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, s3_1,
    hny(False{})(u)(Cd.Last(Ma.Op.jump_two{}, rx, Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), f, r))(acc_vs)(Keep.ref{rx, wx})(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(exp.next.ge(x, False{}, t))(exp.next.le(x, False{}, t))(hbel1)(hb1)(hi1)(hwords1)(hx1)(at1))

def args_two.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1), s3_2: Bl.Same3(m1, m2),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, Out.xs(r)}, n, m2, pc2, kc2),
  harg: ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, acc, gs, xs, qs, most)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, U32.add(pc2, 4), kc3),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>:
  (_, (_, hbr)) = hb2
  (+k3, (+m3, (_, (+s3_3, (hi3, (hwords3, at3)))))) = harg
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))
  +at2 = U32.sub(kc2, pc2)
  +mx = Cd.Ref.mode(rx, at2)
  +my = Cd.Ref.mode(ry, U32.add(at2, Cd.Mode.size(mx)))
  +sp = List.length(&2, Fr.Saved, cs)
  +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3,
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1))
  +ec1 = Equal.trans(Md.Cfg, Md.Steps(Nat.add(Nat.add(k1, k2), k3), c, most), Md.Steps(k3, Md.Steps(Nat.add(k1, k2), c, most), most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most),
    Hs.steps.add(Nat.add(k1, k2), k3, c, most), Equal.cong(Md.Cfg, Md.Cfg, z => Md.Steps(k3, z, most), Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)))
  (Nat.add(Nat.add(k1, k2), k3), (m3, (U32.add(kc2, Bl.Mode.consts(mx, my)),
    (s3_all, (Bl.block.same3(Out.xs(r), n, m2, m3, U32.add(pc2, 4), U32.add(kc2, Bl.Mode.consts(mx, my)), s3_3, hbr),
      (hi3, (hwords3,
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(Nat.add(k1, k2), k3), c, most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), ec1) :
          Aw.At(_, m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
        at3)))))))

def args_two.pack(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc3, kc3),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
          K.P2(St.Words(acc_vs2, n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m3, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, pc0 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc0, kc3),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
          K.P2(St.Words(acc_vs2, n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m3, pc0, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>:
  (+k, (+m3, (+kc3, hrest))) = h
  (k, (m3, (pc3, (kc3, hrest))))

def args_two.y(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  s3_1: Bl.Same3(m, m1),
  hn2: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m1, m2),
      K.P2(Bl.Block(Out.xs(Cd.Put(Ma.Op.arg_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), List.length(&2, Nt.Wd, acc_vs), r)), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
          K.P2(St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(RefHolds(Cd.Exp.ref(x, True{}, t), n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
              K.P2(Ref.below(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), Cd.Exp.next(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))),
                K.P2(RefHolds(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, pc3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc3, kc3),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m3, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>:
  (+k2, (+m2, (+pc2, (+kc2, (s3_2, (hb2, (hi2, (hwords2, (hx2, (_, (hy2, at2))))))))))) = hn2
  +rx = Cd.Exp.ref(x, True{}, t)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +rxs = Out.xs(r)
  +ins2 : Cd.Instr = Cd.Instr{Ma.Op.arg_two{}, rx, ry, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}
  +hb2a : Bl.Block(Con{ins2, rxs}, n, m2, pc2, kc2) = (%out.ins.xs(r, ins2) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +res = args_two.step(n, top, two, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r, c, k1, k2, m, m1, m2, pc2, kc2, acc, gs, xs, qs, most, s3_1, s3_2, hb2a,
    arg_two.step(n, top, two, s, vs, cs, bank, acc_vs, rx, ry, wx, wy, rxs, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, gs, xs, qs, most,
      hgs, hvs, hsp, hacc, h => leaves.noncell(rx, y, u, h), hi2, hwords2, hx2, hy2, hb2a, at2))
  args_two.pack(n, top, two, s, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, r, c, m, U32.add(pc2, 4), acc, gs, xs, qs, most, res)

def args_two.x(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hny: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, y, wy),
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Put(Ma.Op.arg_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), List.length(&2, Nt.Wd, acc_vs), r))), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(x, True{}, t), n, wx, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, pc3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc3, kc3),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m3, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>:
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (hbel1, (hx1, at1))))))))))) = hn1
  +rx = Cd.Exp.ref(x, True{}, t)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  args_two.y(n, top, two, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r, c, k1, m, m1, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, s3_1,
    hny(ok2)(u)(Cd.Put(Ma.Op.arg_two{}, rx, Cd.Exp.ref(y, ok2, u), List.length(&2, Nt.Wd, acc_vs), r))(acc_vs)(Keep.ref{rx, wx})(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(exp.next.ge(x, True{}, t))(exp.next.le(x, True{}, t))(hbel1)(hb1)(hi1)(hwords1)(hx1)(at1))

def args_two.alt(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hnx: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, x, wx),
  hny: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, y, wy),
  hb: Bl.Block(Out.xs(Cd.Args.two(Ma.Op.arg_two{}, x, y, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, pc3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc3, kc3),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m3, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>:
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +r1 = Cd.Exp.need(y, ok2, u, Cd.Put(Ma.Op.arg_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), List.length(&2, Nt.Wd, acc_vs), r))
  args_two.x(n, top, two, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r, c, m, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hny,
    hnx(True{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb)(hi)(hwords)(Unit{})(at))

def jump.put.cons(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +wy: Nt.Wd, +wz: Nt.Wd, +wrest: List<&2, Nt.Wd>,
  +r2: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(r2), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>,
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Block(Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    JumpOut(n, top, two, s, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, Re.Number(n, f), c1, m1, acc, gs, xs, qs, most)) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, at1)))))))) = h1
  +evs : {List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
    Equal.trans(List<&2, Nt.Wd>,
      List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}),
      List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
      List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
      app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
      app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
  %evs : JumpOut(n, top, two, s, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
  jump.out.chain(n, top, two, s, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, Re.Number(n, f), c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hb1)(hi1)(hwords1)(at1))

# LAW: Cd.Jump.put(es, f, len(acc_vs), t, r) writes all arguments to Alt bank, swaps Fp/Alt, and jumps to Re.Number(n, f) + 1
def jump.put(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hft: {N.fits(20n, top) == True{} : Bool},
  hneeds: Needs(es, ws, n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most),
  hb: Bl.Block(Out.xs(Cd.Jump.put(es, f, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  match es ws hlen hneeds hb:
    case Nil{} Nil{} hle _ hb0:
      +rxs = Out.xs(r)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}
      +hb0a : Bl.Block(Con{ins0, rxs}, n, m, pc, kc) = (%out.ins.xs(r, ins0) : Bl.Block(_, n, m, pc, kc); hb0)
      +hacc : Li.Le(List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.zero(List.length(&2, Nt.Wd, acc_vs)) : Li.Le(_, top); hle)
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        JumpOut(n, top, two, s, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
      jump.out.step(n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, 0n, m, m, acc, gs, xs, qs, most, {==},
        jump.step(n, top, two, s, vs, acc_vs, cs, bank, f, rxs, c, m, pc, kc, acc, gs, xs, qs, most, htop, hgs, hvs, hacc, hsp, hi, hwords, hb0a, at))
    case Con{+x, Nil{}} Con{+wx, Nil{}} hle Tuple{hnx, _} hb0:
      +hacc : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top) =
        (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, top); hle)
      +hfi = N.fits.le(20n, List.length(&2, Nt.Wd, acc_vs), top, Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==}), hft)
      +r1 = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), f, r)
      jump.put.one(n, top, two, s, vs, acc_vs, cs, bank, f, x, wx, t, r, c, m, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi,
        hnx(False{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb0)(hi)(hwords)(Unit{})(at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hle Tuple{hnx, Tuple{hny, _}} hb0:
      +hacc : Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top) =
        (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 2n) : Li.Le(_, top); hle)
      +hfi = N.fits.le(20n, List.length(&2, Nt.Wd, acc_vs), top, Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==}), hft)
      +u = Cd.Exp.next(x, False{}, t)
      +r1 = Cd.Exp.need(y, False{}, u, Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), f, r))
      jump.put.two(n, top, two, s, vs, acc_vs, cs, bank, f, x, y, wx, wy, t, r, c, m, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, hny,
        hnx(False{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb0)(hi)(hwords)(Unit{})(at))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hle Tuple{hnx, Tuple{hny, hnr}} hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hacc : Li.Le(2n+i, top) =
        Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {List.length(&2, Nt.Wd, acc2) == 2n+i : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}],
           Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +r2 = Cd.Jump.put(Con{z, erest}, f, 2n+i, t, r)
      jump.put.cons(n, top, two, s, vs, acc_vs, cs, bank, f, wx, wy, wz, wrest, r2, c, m, acc, gs, xs, qs, most,
        args_two.alt(n, top, two, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hnx, hny, hb0, hi, hwords, at),
        +c1 => +m1 => +pc1 => +kc1 => hb1 => hi1 => hwords1 => at1 =>
          jump.put(Con{z, erest}, Con{wz, wrest}, n, top, two, s, vs, acc2, cs, bank, f, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hlen2, hft, hnr,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Bl.Block(Out.xs(Cd.Jump.put(Con{z, erest}, f, _, t, r)), n, m1, pc1, kc1); hb1), hi1, hwords1, at1))
    case Nil{} Con{wa, wb} _ h0 _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, _} Nil{} _ h0 _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Nil{}} Con{wa, Con{wb, wc}} _ Tuple{_, h0} _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, _}} Con{wa, Nil{}} _ Tuple{_, h0} _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ Tuple{_, Tuple{_, h0}} _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Con{_, _}}} Con{wa, Con{wb, Nil{}}} _ Tuple{_, Tuple{_, h0}} _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)

# Section 5: Dynamic Jumps (`goto`, `goto_one`, `Cd.Goto.put`)
# ------------------------------------------------------------

# Trap outcome types (reused by goto.wrong, goto_one.wrong, and trap.step)
def TrapStep(-c: Md.Cfg, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>

def TrapOut(-c: Md.Cfg, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}>

def trap.out.step(+c: Md.Cfg, +k1: Nat, +most: U32, h2: TrapStep(Md.Steps(k1, c, most), most)) -> TrapOut(c, most):
  (+k2, (_, eq2)) = h2
  (Nat.add(k1, k2), Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
    Hs.steps.add(k1, k2, c, most), eq2))

def trap.out.chain(+c: Md.Cfg, +k1: Nat, +most: U32, h2: TrapOut(Md.Steps(k1, c, most), most)) -> TrapOut(c, most):
  (+k2, eq2) = h2
  (Nat.add(k1, k2), Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
    Hs.steps.add(k1, k2, c, most), eq2))

def ref.holds.place(+r: Cd.Ref, +n: Re.Nums, +w: Nt.Wd, +place: U32, +m: Mm.Buffers, +fp: Nat,
  h: RefHolds(r, n, w, m, fp),
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, w, lo, hi) -> {lo == place : U32}) ->
  Sigma<&2, &2, U32, gh => RefVal(r, n, place, gh, m, fp)>:
  (+gl, (+gh, (rw, hv))) = h
  +eq = hlo(gl)(gh)(rw)
  (gh, (%eq : RefVal(r, n, _, gh, m, fp); hv))

# Ma.Op.goto (65) — arity matches
def goto.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hat2: F.At(m2, 3, place, arity),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 65, ee, arity, place, gh, yl, yh)>>) ->
  JumpStep(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m2, b, ts, gs, xs, qs, most, up,
    D.none(65, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, ee, yl, yh, U32.from_nat(alt), m2,
      ins, Ch.goto(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, hat2), ({==}, {==})))
  (1n+k, (m2, (hk, (s3, (inv.swap(n, top, two, s, vs, acc_vs, cs, bank, m2, hi2, hwords2),
    %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
    %fp.swap(sp, top, bank) :
      Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
    %alt.swap(sp, top, bank) :
      Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
    at2)))))

def goto.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, alt.ge6(sp, top, bank), alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc), hwords)
  +hg2 = ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; cell.fits20(g, at, n, place, gh, m2, fp, hg2))
  +hins0 = block.ins.x(Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), g, Cd.Ref.cell{j, k0}, eq)),
    hg2, hb2)
  +en = number.k(n, arity)
  +hins = {(%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), _, place, gh, yl, yh)>>; hins0) :
    Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), arity, place, gh, yl, yh)>>}
  goto.exec(n, top, two, s, vs, acc_vs, cs, bank, place, gh, arity, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hi2, hwords2, hat2, up, hins)

# LAW: Ma.Op.goto swaps Fp/Alt and jumps to place + 1 when code[place] == arity
def goto.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto.woke(n, top, two, s, vs, acc_vs, cs, bank, g, place, gh, arity, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hi, hwords, hg, hat, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.goto (65) — arity mismatch traps to Outcome.no_result
def goto.wrong.exec(+top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +g2: Lo.Big(m2),
  hat2: F.At(m2, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), 65, ee, arity, place, gh, yl, yh)>>) ->
  TrapStep(c, most):
  (+yl, (+yh, ins)) = hins
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +m3 = Sv.Spirv.with_control(m2, 0, 6)
  +hw = Lo.wrote(m2, 0, 6, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw))
  +r0_3 = W.there(m2, 0, 0, 6, m3, hw)
  +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.none(65, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3,
      ins, Ch.goto.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), ({==}, {==})))
  stop6.none(c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g3, r0_3, hst)

def goto.wrong.woke(+n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hg: RefVal(g, n, place, gh, m, Fr.Fp(sp, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most)) ->
  TrapStep(c, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hg2 = ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; cell.fits20(g, at, n, place, gh, m2, fp, hg2))
  +hins0 = block.ins.x(Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), g, Cd.Ref.cell{j, k0}, eq)),
    hg2, hb2)
  +en = number.k(n, arity)
  +hins = {(%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), _, place, gh, yl, yh)>>; hins0) :
    Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), arity, place, gh, yl, yh)>>}
  goto.wrong.exec(top, two, sp, bank, place, gh, arity, f_arity, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), c, k, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, g2, hat2, ne, up, hins)

# LAW: Ma.Op.goto traps with Outcome.no_result in <= 3 steps when code[place] != arity
def goto.wrong.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto.wrong.woke(n, top, two, sp, bank, g, place, gh, arity, f_arity, rest, c, m, pc, kc, acc, gs, xs, qs, most, hg, hat, ne, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.goto_one (66) — arity matches
def goto_one.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  hat2: F.At(m2, 3, place, arity),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 66, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), arity, place, gh, yl, yh),
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), yl, yh)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), yl, yh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), yl, yh, m3); hp)
  +hf_k : {N.fits(31n, Nat.add(i, alt)) == True{} : Bool} =
    (%K.add.comm(alt, i) : {N.fits(31n, _) == True{} : Bool}; Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)))
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, yl, yh, hp, hsp, hgs, hvs, hacc, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, yl, yh, m3, n, wy, alt, hp_snoc, hf_k, rwy, hwords2)
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), yl, yh, U32.from_nat(alt), m2, m3,
      ins, Ch.goto_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, hat2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), yl, yh, m3, hp, {==}), s3),
     (inv.swap(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wy), cs, bank, m3, hi3, hwords3),
      %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
        Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
      %fp.swap(sp, top, bank) :
        Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
      %alt.swap(sp, top, bank) :
        Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
      at3)))))

def goto_one.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hg_nc: NonCell(g), +hy_nc: NonCell(y),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg2: RefVal(g, n, place, gh, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy2: RefHolds(y, n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat2: F.At(m2, 3, place, arity),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs})) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+yl, (+yh, (rwy, hyv))) = hy2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +ins0 = block.ins.xy.nc(Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, fits20.from_nat(i, hfi), hg2, hyv, hb2)
  +en = number.k(n, arity)
  +ins = {(%en : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0) :
    S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh)}
  goto_one.put(n, top, two, s, vs, acc_vs, cs, bank, place, gh, arity, wy, yl, yh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, rwy, hat2, up, ins,
    Fr.room.can(m2, top, Nat.add(alt, i), yl, yh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)))

def goto_one.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hg_nc: NonCell(g), +hy_nc: NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, alt.ge6(sp, top, bank), alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hg2 = ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hy2 = ref.holds.low(y, ws, n, wy, m, m2, fp, lw, hy)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  goto_one.exec(n, top, two, s, vs, acc_vs, cs, bank, g, y, place, gh, arity, wy, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hfi, hg_nc, hy_nc, hi2, hwords2, hg2, hy2, hat2, hb2, up)

# LAW: Ma.Op.goto_one writes the last arg to Alt bank, swaps Fp/Alt, and jumps to place + 1 when code[place] == arity
def goto_one.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hg_nc: NonCell(g), +hy_nc: NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto_one.woke(n, top, two, s, vs, acc_vs, cs, bank, g, y, place, gh, arity, wy, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, hg_nc, hy_nc, hi, hwords, hg, hy, hat, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.goto_one (66) — arity mismatch traps to Outcome.no_result
def goto_one.wrong.woke(+n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfi: {N.fits(20n, i) == True{} : Bool},
  +hg_nc: NonCell(g), +hy_nc: NonCell(y),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(sp, top, bank)),
  hy: RefVal(y, n, yl, yh, m, Fr.Fp(sp, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most)) ->
  TrapStep(c, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hg2 = ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hy2 = ref.val.low(y, ws, n, yl, yh, m, m2, fp, lw, hy)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +ins0 = block.ins.xy.nc(Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, fits20.from_nat(i, hfi), hg2, hy2, hb2)
  +en = number.k(n, arity)
  +ins = {(%en : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0) :
    S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh)}
  +m3 = Sv.Spirv.with_control(m2, 0, 6)
  +hw = Lo.wrote(m2, 0, 6, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw))
  +r0_3 = W.there(m2, 0, 0, 6, m3, hw)
  +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.none(66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3,
      ins, Ch.goto_one.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), ({==}, {==})))
  stop6.none(c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g3, r0_3, hst)

# LAW: Ma.Op.goto_one traps with Outcome.no_result in <= 3 steps when code[place] != arity
def goto_one.wrong.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, i) == True{} : Bool},
  +hg_nc: NonCell(g), +hy_nc: NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefVal(y, n, yl, yh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto_one.wrong.woke(n, top, two, sp, bank, g, y, i, place, gh, yl, yh, arity, f_arity, rest, c, m, pc, kc, acc, gs, xs, qs, most, hfi, hg_nc, hy_nc, hg, hy, hat, ne, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Args.one writing to Alt bank
def args_one.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1),
  hb1: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, Out.xs(r)}, n, m1, pc1, kc1),
  harg: ArgStep(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m, m2),
      K.P2(Bl.Block(Out.xs(r), n, m2, U32.add(pc1, 4), kc2),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
          K.P2(St.Words(Nt.Wds.snoc(acc_vs, wx), n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m2, U32.add(pc1, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>:
  (_, (_, hbr)) = hb1
  (+k2, (+m2, (_, (+s3_2, (hi2, (hwords2, at2)))))) = harg
  +rx = Cd.Exp.ref(x, True{}, t)
  +at1 = U32.sub(kc1, pc1)
  +mx = Cd.Ref.mode(rx, at1)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at1, Cd.Mode.size(mx)))
  +sp = List.length(&2, Fr.Saved, cs)
  +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  (Nat.add(k1, k2), (m2, (U32.add(kc1, Bl.Mode.consts(mx, my)),
    (s3_all, (Bl.block.same3(Out.xs(r), n, m1, m2, U32.add(pc1, 4), U32.add(kc1, Bl.Mode.consts(mx, my)), s3_2, hbr),
      (hi2, (hwords2,
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, U32.add(pc1, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
        at2)))))))

def args_one.x(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Put(Ma.Op.arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), r)), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(x, True{}, t), n, wx, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m, m2),
      K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
          K.P2(St.Words(Nt.Wds.snoc(acc_vs, wx), n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>:
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (_, (hx1, at1))))))))))) = hn1
  +rx = Cd.Exp.ref(x, True{}, t)
  +rxs = Out.xs(r)
  +ins1 : Cd.Instr = Cd.Instr{Ma.Op.arg{}, rx, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}
  +hb1a : Bl.Block(Con{ins1, rxs}, n, m1, pc1, kc1) = (%out.ins.xs(r, ins1) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +res = args_one.step(n, top, two, s, vs, acc_vs, cs, bank, x, wx, t, r, c, k1, m, m1, pc1, kc1, acc, gs, xs, qs, most, s3_1, hb1a,
    arg.step(n, top, two, s, vs, cs, bank, acc_vs, rx, wx, rxs, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      hgs, hvs, hsp, hacc, hi1, hwords1, hx1, hb1a, at1))
  args_two.pack(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, r, c, m, U32.add(pc1, 4), acc, gs, xs, qs, most, res)

def args_one.alt(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  hnx: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, x, wx),
  hb: Bl.Block(Out.xs(Cd.Args.one(Ma.Op.arg{}, x, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m, m2),
      K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
          K.P2(St.Words(Nt.Wds.snoc(acc_vs, wx), n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>:
  +r1 = Cd.Put(Ma.Op.arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), r)
  args_one.x(n, top, two, s, vs, acc_vs, cs, bank, x, wx, t, r, c, m, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc,
    hnx(True{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb)(hi)(hwords)(Unit{})(at))

# End-to-end Cd.Goto.put (matching arity)
def goto.put.nil.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +s3_1: Bl.Same3(m, m1),
  hat: F.At(m, 3, place, arity),
  hb1: Bl.Block(Out.xs(Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)), n, m1, pc1, kc1),
  hi1: Sp.Inv(n, top, two, s, vs, cs, bank, m1),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hgv: Sigma<&2, &2, U32, gh => RefVal(Cd.Exp.ref(g, False{}, t), n, place, gh, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))>,
  at1: Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpOut(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+gh, hv) = hgv
  +rxs = Out.xs(r)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{arity}}
  +hb1a : Bl.Block(Con{ins0, rxs}, n, m1, pc1, kc1) = (%out.ins.xs(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  jump.out.step(n, top, two, s, acc_vs, cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    goto.step(n, top, two, s, vs, acc_vs, cs, bank, Cd.Exp.ref(g, False{}, t), place, gh, arity, rxs, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      htop, hgs, hvs, hacc, hsp, hi1, hwords1, hv, hat1, hb1a, at1))

def goto.put.nil(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hat: F.At(m, 3, place, arity),
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(g, False{}, t), Cd.Exp.next(g, False{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(g, False{}, t), n, wg, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  JumpOut(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (_, (hg1, at1))))))))))) = hn1
  goto.put.nil.of(n, top, two, s, vs, acc_vs, cs, bank, g, place, arity, t, r, c, k1, m, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hgs, hvs, hacc, hsp, s3_1, hat, hb1, hi1, hwords1,
    ref.holds.place(Cd.Exp.ref(g, False{}, t), n, wg, place, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), hg1, hlo), at1)

def goto.put.one.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +place: U32, +arity: U32, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +s3_1: Bl.Same3(m, m1), +s3_2: Bl.Same3(m1, m2),
  hat: F.At(m, 3, place, arity),
  hb2: Bl.Block(Out.xs(Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r)), n, m2, pc2, kc2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hgv: Sigma<&2, &2, U32, gh => RefVal(Cd.Exp.ref(g, False{}, t), n, place, gh, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))>,
  hy2: RefHolds(Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  at2: Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, [wy]), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+gh, hv) = hgv
  +u = Cd.Exp.next(g, False{}, t)
  +rxs = Out.xs(r)
  +ins1 : Cd.Instr = Cd.Instr{Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}
  +hb2a : Bl.Block(Con{ins1, rxs}, n, m2, pc2, kc2) = (%out.ins.xs(r, ins1) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m2, place, s3_02), hat)
  %snoc.app(acc_vs, wy) : JumpOut(n, top, two, s, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
  jump.out.chain(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    jump.out.step(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, Md.Steps(k1, c, most), k2, m1, m2, acc, gs, xs, qs, most, s3_2,
      goto_one.step(n, top, two, s, vs, acc_vs, cs, bank, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), place, gh, arity, wy, rxs, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, gs, xs, qs, most,
        hgs, hvs, hsp, hacc, hfi, exp.ref.noncell(g, t), exp.ref.noncell(y, u), hi2, hwords2, hv, hy2, hat2, hb2a, at2)))

def goto.put.one.y(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +y: Nt.Exp, +place: U32, +arity: U32, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +s3_1: Bl.Same3(m, m1),
  hat: F.At(m, 3, place, arity),
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hn2: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m1, m2),
      K.P2(Bl.Block(Out.xs(Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r)), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
          K.P2(St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(RefHolds(Cd.Exp.ref(g, False{}, t), n, wg, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
              K.P2(Ref.below(Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), Cd.Exp.next(y, False{}, Cd.Exp.next(g, False{}, t))),
                K.P2(RefHolds(Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, [wy]), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+pc2, (+kc2, (s3_2, (hb2, (hi2, (hwords2, (hg2, (_, (hy2, at2))))))))))) = hn2
  goto.put.one.of(n, top, two, s, vs, acc_vs, cs, bank, g, y, place, arity, wy, t, r, c, k1, k2, m, m1, m2, pc2, kc2, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, s3_1, s3_2, hat, hb2, hi2, hwords2,
    ref.holds.place(Cd.Exp.ref(g, False{}, t), n, wg, place, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), hg2, hlo), hy2, at2)

def goto.put.one(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +y: Nt.Exp, +place: U32, +arity: U32, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  hat: F.At(m, 3, place, arity),
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hny: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, y, wy),
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Exp.need(y, False{}, Cd.Exp.next(g, False{}, t), Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r))), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(g, False{}, t), Cd.Exp.next(g, False{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(g, False{}, t), n, wg, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, [wy]), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (hbel1, (hg1, at1))))))))))) = hn1
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  goto.put.one.y(n, top, two, s, vs, acc_vs, cs, bank, g, wg, y, place, arity, wy, t, r, c, k1, m, m1, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, s3_1, hat, hlo,
    hny(False{})(u)(Cd.Last(Ma.Op.goto_one{}, rg, Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r))(acc_vs)(Keep.ref{rg, wg})(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(exp.next.ge(g, False{}, t))(exp.next.le(g, False{}, t))(hbel1)(hb1)(hi1)(hwords1)(hg1)(at1))

def goto.put.two.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +arity: U32, +wx: Nt.Wd, +wy: Nt.Wd,
  +r2: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hat: F.At(m, 3, place, arity),
  h1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(r2), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(Nt.Wds.snoc(acc_vs, wx), n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>,
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    F.At(m1, 3, place, arity) ->
    Bl.Block(Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    St.Words(Nt.Wds.snoc(acc_vs, wx), n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    JumpOut(n, top, two, s, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), cs, bank, place, c1, m1, acc, gs, xs, qs, most)) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+s3_1, (hb1, (hi1, (hwords1, at1)))))))) = h1
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  %app.snoc.cons(acc_vs, wx, [wy]) : JumpOut(n, top, two, s, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
  jump.out.chain(n, top, two, s, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hat1)(hb1)(hi1)(hwords1)(at1))

def goto.put.cons(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +arity: U32, +wx: Nt.Wd, +wy: Nt.Wd, +wz: Nt.Wd, +wrest: List<&2, Nt.Wd>,
  +r2: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hat: F.At(m, 3, place, arity),
  h1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(r2), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>,
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    F.At(m1, 3, place, arity) ->
    Bl.Block(Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    JumpOut(n, top, two, s, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, c1, m1, acc, gs, xs, qs, most)) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+s3_1, (hb1, (hi1, (hwords1, at1)))))))) = h1
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  +evs : {List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
    Equal.trans(List<&2, Nt.Wd>,
      List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}),
      List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
      List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
      app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
      app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
  %evs : JumpOut(n, top, two, s, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
  jump.out.chain(n, top, two, s, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hat1)(hb1)(hi1)(hwords1)(at1))

# LAW: Cd.Goto.put(es, g, Word32.k{arity}, len(acc_vs), t, r) writes all arguments to Alt bank, checks arity, swaps Fp/Alt, and jumps to place + 1
def goto.put.ok(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hft: {N.fits(20n, top) == True{} : Bool},
  hat: F.At(m, 3, place, arity),
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hng: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, g, wg),
  hneeds: Needs(es, ws, n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most),
  hb: Bl.Block(Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most):
  match es ws hlen hneeds hb:
    case Nil{} Nil{} hle _ hb0:
      +hacc : Li.Le(List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.zero(List.length(&2, Nt.Wd, acc_vs)) : Li.Le(_, top); hle)
      +r1 = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        JumpOut(n, top, two, s, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
      goto.put.nil(n, top, two, s, vs, acc_vs, cs, bank, g, wg, place, arity, t, r, c, m, acc, gs, xs, qs, most, htop, hgs, hvs, hacc, hsp, hat, hlo,
        hng(False{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb0)(hi)(hwords)(Unit{})(at))
    case Con{+y, Nil{}} Con{+wy, Nil{}} hle Tuple{hny, _} hb0:
      +hacc : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top) =
        (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, top); hle)
      +hfi = N.fits.le(20n, List.length(&2, Nt.Wd, acc_vs), top, Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==}), hft)
      +u = Cd.Exp.next(g, False{}, t)
      +r1 = Cd.Exp.need(y, False{}, u, Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r))
      goto.put.one(n, top, two, s, vs, acc_vs, cs, bank, g, wg, y, place, arity, wy, t, r, c, m, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, hat, hlo, hny,
        hng(False{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb0)(hi)(hwords)(Unit{})(at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hle Tuple{hnx, Tuple{hny, _}} hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hacc : Li.Le(1n+i, top) =
        Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle, Unit{}), {==})
      +acc1 = Nt.Wds.snoc(acc_vs, wx)
      +elen1 : {List.length(&2, Nt.Wd, acc1) == 1n+i : Nat} = snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc1), 1n), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.v{1n}, (hle, Unit{}), {==}))
      +r2 = Cd.Goto.put(Con{y, Nil{}}, g, Cd.Word32.k{arity}, 1n+i, t, r)
      goto.put.two.of(n, top, two, s, vs, acc_vs, cs, bank, place, arity, wx, wy, r2, c, m, acc, gs, xs, qs, most, hat,
        args_one.alt(n, top, two, s, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hnx, hb0, hi, hwords, at),
        +c1 => +m1 => +pc1 => +kc1 => hat1 => hb1 => hi1 => hwords1 => at1 =>
          goto.put.ok(Con{y, Nil{}}, Con{wy, Nil{}}, n, top, two, s, vs, acc1, cs, bank, g, wg, place, arity, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hlen1, hft, hat1, hlo, hng, (hny, Unit{}),
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Bl.Block(Out.xs(Cd.Goto.put(Con{y, Nil{}}, g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), hi1, hwords1, at1))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hle Tuple{hnx, Tuple{hny, hnr}} hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hacc : Li.Le(2n+i, top) =
        Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {List.length(&2, Nt.Wd, acc2) == 2n+i : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}],
           Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +r2 = Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, 2n+i, t, r)
      goto.put.cons(n, top, two, s, vs, acc_vs, cs, bank, place, arity, wx, wy, wz, wrest, r2, c, m, acc, gs, xs, qs, most, hat,
        args_two.alt(n, top, two, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hnx, hny, hb0, hi, hwords, at),
        +c1 => +m1 => +pc1 => +kc1 => hat1 => hb1 => hi1 => hwords1 => at1 =>
          goto.put.ok(Con{z, erest}, Con{wz, wrest}, n, top, two, s, vs, acc2, cs, bank, g, wg, place, arity, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hlen2, hft, hat1, hlo, hng, hnr,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Bl.Block(Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), hi1, hwords1, at1))
    case Nil{} Con{wa, wb} _ h0 _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, _} Nil{} _ h0 _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Nil{}} Con{wa, Con{wb, wc}} _ Tuple{_, h0} _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, _}} Con{wa, Nil{}} _ Tuple{_, h0} _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ Tuple{_, Tuple{_, h0}} _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Con{_, _}}} Con{wa, Con{wb, Nil{}}} _ Tuple{_, Tuple{_, h0}} _:
      Empty.absurd(JumpOut(n, top, two, s, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)

# End-to-end Cd.Goto.put (mismatched arity -> Outcome.no_result)
def goto.wrong.nil.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +place: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +s3_1: Bl.Same3(m, m1),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb1: Bl.Block(Out.xs(Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)), n, m1, pc1, kc1),
  hi1: Sp.Inv(n, top, two, s, vs, cs, bank, m1),
  hgv: Sigma<&2, &2, U32, gh => RefVal(Cd.Exp.ref(g, False{}, t), n, place, gh, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))>,
  at1: Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapOut(c, most):
  (+gh, hv) = hgv
  +rxs = Out.xs(r)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{arity}}
  +hb1a : Bl.Block(Con{ins0, rxs}, n, m1, pc1, kc1) = (%out.ins.xs(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  trap.out.step(c, k1, most,
    goto.wrong.step(n, top, two, s, vs, cs, bank, Cd.Exp.ref(g, False{}, t), place, gh, arity, f_arity, rxs, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      htop, hsp, hi1, hv, hat1, ne, hb1a, at1))

def goto.wrong.nil(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(g, False{}, t), Cd.Exp.next(g, False{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(g, False{}, t), n, wg, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  TrapOut(c, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (_, (_, (_, (hg1, at1))))))))))) = hn1
  goto.wrong.nil.of(n, top, two, s, vs, cs, bank, g, place, arity, f_arity, t, r, c, k1, m, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hsp, s3_1, hat, ne, hb1, hi1,
    ref.holds.place(Cd.Exp.ref(g, False{}, t), n, wg, place, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), hg1, hlo), at1)

def goto.wrong.one.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +i: Nat, +place: U32, +arity: U32, +f_arity: U32, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, i) == True{} : Bool},
  +s3_1: Bl.Same3(m, m1), +s3_2: Bl.Same3(m1, m2),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb2: Bl.Block(Out.xs(Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), i, Cd.Word32.k{arity}, r)), n, m2, pc2, kc2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hgv: Sigma<&2, &2, U32, gh => RefVal(Cd.Exp.ref(g, False{}, t), n, place, gh, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))>,
  hy2: RefHolds(Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  at2: Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapOut(c, most):
  (+gh, hgv0) = hgv
  (+yl, (+yh, (_, hyv0))) = hy2
  +u = Cd.Exp.next(g, False{}, t)
  +rxs = Out.xs(r)
  +ins1 : Cd.Instr = Cd.Instr{Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(i), Cd.Word32.k{arity}}
  +hb2a : Bl.Block(Con{ins1, rxs}, n, m2, pc2, kc2) = (%out.ins.xs(r, ins1) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3_02), hat)
  trap.out.chain(c, k1, most,
    trap.out.step(Md.Steps(k1, c, most), k2, most,
      goto_one.wrong.step(n, top, two, s, vs, cs, bank, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, place, gh, yl, yh, arity, f_arity, rxs, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, gs, xs, qs, most,
        htop, hsp, hfi, exp.ref.noncell(g, t), exp.ref.noncell(y, u), hi2, hgv0, hyv0, hat2, ne, hb2a, at2)))

def goto.wrong.one.y(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +y: Nt.Exp, +place: U32, +arity: U32, +f_arity: U32, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +s3_1: Bl.Same3(m, m1),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hn2: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m1, m2),
      K.P2(Bl.Block(Out.xs(Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r)), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
          K.P2(St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(RefHolds(Cd.Exp.ref(g, False{}, t), n, wg, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
              K.P2(Ref.below(Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), Cd.Exp.next(y, False{}, Cd.Exp.next(g, False{}, t))),
                K.P2(RefHolds(Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  TrapOut(c, most):
  (+k2, (+m2, (+pc2, (+kc2, (s3_2, (hb2, (hi2, (_, (hg2, (_, (hy2, at2))))))))))) = hn2
  goto.wrong.one.of(n, top, two, s, vs, cs, bank, g, y, List.length(&2, Nt.Wd, acc_vs), place, arity, f_arity, wy, t, r, c, k1, k2, m, m1, m2, pc2, kc2, acc, gs, xs, qs, most, htop, hsp, hfi, s3_1, s3_2, hat, ne, hb2, hi2,
    ref.holds.place(Cd.Exp.ref(g, False{}, t), n, wg, place, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), hg2, hlo), hy2, at2)

def goto.wrong.one(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +y: Nt.Exp, +place: U32, +arity: U32, +f_arity: U32, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hny: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, y, wy),
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Exp.need(y, False{}, Cd.Exp.next(g, False{}, t), Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r))), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(g, False{}, t), Cd.Exp.next(g, False{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(g, False{}, t), n, wg, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))))>>>>) ->
  TrapOut(c, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (hbel1, (hg1, at1))))))))))) = hn1
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  goto.wrong.one.y(n, top, two, s, vs, acc_vs, cs, bank, g, wg, y, place, arity, f_arity, wy, t, r, c, k1, m, m1, acc, gs, xs, qs, most, htop, hsp, hfi, s3_1, hat, ne, hlo,
    hny(False{})(u)(Cd.Last(Ma.Op.goto_one{}, rg, Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r))(acc_vs)(Keep.ref{rg, wg})(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(exp.next.ge(g, False{}, t))(exp.next.le(g, False{}, t))(hbel1)(hb1)(hi1)(hwords1)(hg1)(at1))

def goto.wrong.next(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +f_arity: U32, +r2: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hat: F.At(m, 3, place, f_arity),
  h1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(r2), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs2, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
            Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>>,
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    F.At(m1, 3, place, f_arity) ->
    Bl.Block(Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    St.Words(acc_vs2, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    TrapOut(c1, most)) ->
  TrapOut(c, most):
  (+k1, (+m1, (+pc1, (+kc1, (+s3_1, (hb1, (hi1, (hwords1, at1)))))))) = h1
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  trap.out.chain(c, k1, most, rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hat1)(hb1)(hi1)(hwords1)(at1))

# LAW: Cd.Goto.put(es, g, Word32.k{arity}, len(acc_vs), t, r) traps with Outcome.no_result when code[place] != arity
def goto.put.wrong(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hft: {N.fits(20n, top) == True{} : Bool},
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hlo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hng: NeedOne(n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most, g, wg),
  hneeds: Needs(es, ws, n, top, two, s, vs, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), t, acc, gs, xs, qs, most),
  hb: Bl.Block(Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapOut(c, most):
  match es ws hlen hneeds hb:
    case Nil{} Nil{} _ _ hb0:
      +r1 = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
      goto.wrong.nil(n, top, two, s, vs, acc_vs, cs, bank, g, wg, place, arity, f_arity, t, r, c, m, acc, gs, xs, qs, most, htop, hsp, hat, ne, hlo,
        hng(False{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb0)(hi)(hwords)(Unit{})(at))
    case Con{+y, Nil{}} Con{+wy, Nil{}} hle Tuple{hny, _} hb0:
      +hacc : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top) =
        (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, top); hle)
      +hfi = N.fits.le(20n, List.length(&2, Nt.Wd, acc_vs), top, Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==}), hft)
      +u = Cd.Exp.next(g, False{}, t)
      +r1 = Cd.Exp.need(y, False{}, u, Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r))
      goto.wrong.one(n, top, two, s, vs, acc_vs, cs, bank, g, wg, y, place, arity, f_arity, wy, t, r, c, m, acc, gs, xs, qs, most, htop, hsp, hfi, hat, ne, hlo, hny,
        hng(False{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb0)(hi)(hwords)(Unit{})(at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hle Tuple{hnx, Tuple{hny, _}} hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hacc : Li.Le(1n+i, top) =
        Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle, Unit{}), {==})
      +acc1 = Nt.Wds.snoc(acc_vs, wx)
      +elen1 : {List.length(&2, Nt.Wd, acc1) == 1n+i : Nat} = snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc1), 1n), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.v{1n}, (hle, Unit{}), {==}))
      +r2 = Cd.Goto.put(Con{y, Nil{}}, g, Cd.Word32.k{arity}, 1n+i, t, r)
      goto.wrong.next(n, top, two, s, vs, acc1, cs, bank, place, f_arity, r2, c, m, acc, gs, xs, qs, most, hat,
        args_one.alt(n, top, two, s, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hnx, hb0, hi, hwords, at),
        +c1 => +m1 => +pc1 => +kc1 => hat1 => hb1 => hi1 => hwords1 => at1 =>
          goto.put.wrong(Con{y, Nil{}}, Con{wy, Nil{}}, n, top, two, s, vs, acc1, cs, bank, g, wg, place, arity, f_arity, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hlen1, hft, hat1, ne, hlo, hng, (hny, Unit{}),
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Bl.Block(Out.xs(Cd.Goto.put(Con{y, Nil{}}, g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), hi1, hwords1, at1))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hle Tuple{hnx, Tuple{hny, hnr}} hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hacc : Li.Le(2n+i, top) =
        Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {List.length(&2, Nt.Wd, acc2) == 2n+i : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}],
           Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +r2 = Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, 2n+i, t, r)
      goto.wrong.next(n, top, two, s, vs, acc2, cs, bank, place, f_arity, r2, c, m, acc, gs, xs, qs, most, hat,
        args_two.alt(n, top, two, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hnx, hny, hb0, hi, hwords, at),
        +c1 => +m1 => +pc1 => +kc1 => hat1 => hb1 => hi1 => hwords1 => at1 =>
          goto.put.wrong(Con{z, erest}, Con{wz, wrest}, n, top, two, s, vs, acc2, cs, bank, g, wg, place, arity, f_arity, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hlen2, hft, hat1, ne, hlo, hng, hnr,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Bl.Block(Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), hi1, hwords1, at1))
    case Nil{} Con{_, _} _ h0 _:
      Empty.absurd(TrapOut(c, most), h0)
    case Con{_, _} Nil{} _ h0 _:
      Empty.absurd(TrapOut(c, most), h0)
    case Con{_, Nil{}} Con{_, Con{_, _}} _ Tuple{_, h0} _:
      Empty.absurd(TrapOut(c, most), h0)
    case Con{_, Con{_, _}} Con{_, Nil{}} _ Tuple{_, h0} _:
      Empty.absurd(TrapOut(c, most), h0)
    case Con{_, Con{_, Nil{}}} Con{_, Con{_, Con{_, _}}} _ Tuple{_, Tuple{_, h0}} _:
      Empty.absurd(TrapOut(c, most), h0)
    case Con{_, Con{_, Con{_, _}}} Con{_, Con{_, Nil{}}} _ Tuple{_, Tuple{_, h0}} _:
      Empty.absurd(TrapOut(c, most), h0)


# Section 6: Calls (`call_arg`, `call_arg_two`, `call`, `call_one`, `Cd.Call.put`)
# --------------------------------------------------------------------------------

# Helpers for next call frame Base(1 + sp, top)
def next.fits(+m: Mm.Buffers, +sp: Nat, +top: Nat, +acc_vs: List<&2, Nt.Wd>,
  hr: Fr.Room(m, top), hsp2: Li.Le(2n+sp, 16n), hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top)) ->
  {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), Fr.Base(1n+sp, top))) == True{} : Bool}:
  +hend = Li.le([List.length(&2, Nt.Wd, acc_vs), top, Fr.Base(1n+sp, top), Nat.mul(2n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}},
    (hacc, (Fr.fp.end(1n+sp, top, False{}), (Fr.mul.le.l(2n+sp, 16n, Nat.double(top), hsp2), Unit{}))), {==})
  N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), Fr.Base(1n+sp, top)), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))

def next.ge6(+sp: Nat, +top: Nat) -> Li.Le(6n, Fr.Base(1n+sp, top)):
  Li.le([Fr.Base(1n+sp, top)], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(1n+sp, top, False{}), Unit{}), {==})

def save.lt.end(+sp: Nat, +top: Nat, hsp: Li.Le(1n+sp, 16n)) -> Li.Le(1n+Nat.add(32n, sp), Fr.Frame.end(top)):
  Li.le([sp, Nat.mul(16n, Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (hsp, Unit{}), {==})

def sp.succ.fits32(+sp: Nat, hsp2: Li.Le(2n+sp, 16n)) -> {N.fits(32n, 1n+sp) == True{} : Bool}:
  N.fits.le(32n, 1n+sp, 16n, Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp2, Unit{}), {==}), {==})

def CallArgStep(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs2: List<&2, Nt.Wd>, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
          K.P2(St.Words(acc_vs2, n, m3, 0, Fr.Base(1n+sp, top)),
            Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)))))>>

# Ma.Op.call_arg (53)
def call_arg.put(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 53, ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +ebase = call.base.eq(sp, top, hsp1)
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.from_nat(nb), ebase) :
      {T.Puts(m2, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
     %St.at.place(nb, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, nb)), xl, xh, m3) = (%K.add.comm(nb, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(31n, Nat.add(i, nb)) == True{} : Bool} =
    (%K.add.comm(nb, i) : {N.fits(31n, _) == True{} : Bool}; Fr.room.fits(m2, top, Nat.add(nb, i), hr2, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc)))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(53, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), m2, m3,
      ins, Ch.call_arg(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(nb, i)), xl, xh, m3, hp, {==}), s3),
     (Wr.inv.put.next(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2),
      (St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, nb, hp_snoc, hf_k, rwx, hwords2),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
       at3))))))

def call_arg.exec(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx2: RefHolds(x, n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs})) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, +hxv))) = hx2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +at = U32.sub(kc, pc)
  +ee_eq = u32.zero.or(De.Mode.e(Cd.Ref.mode(x, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; cell.fits20(x, at, n, xl, xh, m2, fp, hxv))
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hins0 = block.ins.x(Ma.Op.call_arg{}, x, 0, Cd.Word32.k{U32.from_nat(i)}, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), x, Cd.Ref.cell{j, k0}, eq)),
    hxv, hb2)
  +en = number.k(n, U32.from_nat(i))
  +hins = {(%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 53, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), _, xl, xh, yl, yh)>>; hins0) :
    Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 53, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), xl, xh, yl, yh)>>}
  call_arg.put(n, top, s, vs, cs, bank, acc_vs, wx, xl, xh, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(nb, i), xl, xh, hr2, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc)))

def call_arg.woke(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most)) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, next.ge6(sp, top), next.fits(m, sp, top, acc_vs, hr, hsp, hacc_le), hwords)
  +hx2 = ref.holds.low(x, ws, n, wx, m, m2, fp, lw, hx)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.call_arg{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, m2, pc, kc, s3, hb)
  call_arg.exec(n, top, s, vs, cs, bank, acc_vs, x, wx, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, hx2, hb2, up)

# LAW: Ma.Op.call_arg writes 1 argument word to next call frame Base(1 + sp, top) at len(acc_vs) in <= 2 steps
def call_arg.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  call_arg.woke(n, top, s, vs, cs, bank, acc_vs, x, wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hi, hwords, hx, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.call_arg_two (54)
def call_arg_two.put2(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Bl.Same3(m, m3),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi3: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m3),
  hwords3: St.Words(Nt.Wds.snoc(acc_vs, wx), n, m3, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 54, ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh),
  +hp1_pl: {T.Puts(m2, 0, S.Place(U32.add(64, U32.mul(U32.add(U32.from_nat(List.length(&2, Fr.Saved, cs)), 1), U32.from_nat(Nat.double(top)))), U32.from_nat(List.length(&2, Nt.Wd, acc_vs))), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), 1n+List.length(&2, Nt.Wd, acc_vs))), yl, yh)) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+m4, +hp2) = can2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +to_u32 = U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two))
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr3 = inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +ebase = call.base.eq(sp, top, hsp1)
  +eaddr2 : {U32.add(S.Place(to_u32, U32.from_nat(i)), 2) == St.At(Nat.add(nb, 1n+i)) : U32} =
    (%Equal.sym(U32, to_u32, U32.from_nat(nb), ebase) : {U32.add(S.Place(_, U32.from_nat(i)), 2) == St.At(Nat.add(nb, 1n+i)) : U32};
     %St.at.place(nb, i) : {U32.add(_, 2) == St.At(Nat.add(nb, 1n+i)) : U32};
     %Equal.sym(Nat, Nat.add(nb, 1n+i), 1n+Nat.add(nb, i), K.add.succ(nb, i)) : {U32.add(St.At(Nat.add(nb, i)), 2) == St.At(_) : U32};
     at.add2(Nat.add(nb, i)))
  +hp2_pl : {T.Puts(m3, 0, U32.add(S.Place(to_u32, U32.from_nat(i)), 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(S.Place(to_u32, U32.from_nat(i)), 2), St.At(Nat.add(nb, 1n+i)), eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +elen1 : {Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), nb) == Nat.add(nb, 1n+i) : Nat} =
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, snoc.len(acc_vs, wx)) : {Nat.add(_, nb) == Nat.add(nb, 1n+i) : Nat}; K.add.comm(1n+i, nb))
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), nb)), yl, yh, m4) =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), nb), Nat.add(nb, 1n+i), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2)
  +hf_k2 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), nb)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), nb), Nat.add(nb, 1n+i), elen1) : {N.fits(31n, _) == True{} : Bool};
     Fr.room.fits(m3, top, Nat.add(nb, 1n+i), hr3, Fr.local.lt.end(1n+sp, top, False{}, 1n+i, hsp, hacc)))
  +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m4, b, ts, gs, xs, qs, most, up,
    D.both(54, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, to_u32, m2, m3, m4,
      ins, Ch.call_arg_two(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2), ({==}, {==}), hp1_pl, hp2_pl, add2.add1(S.Place(to_u32, U32.from_nat(i)))))
  (1n+k, (m4, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m3, 0, St.At(Nat.add(nb, 1n+i)), yl, yh, m4, hp2, {==}), s3_2),
     (Wr.inv.put.next(n, top, two, s, vs, cs, bank, m3, m4, 1n+i, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3),
      (St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, nb, hp2_snoc, hf_k2, rwy, hwords3),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m4, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
       at4))))))

def call_arg_two.put1(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 54, ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh)>,
  can1: W.Can.two(m2, 0, St.At(Nat.add(Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+ee, ins) = hins
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +ebase = call.base.eq(sp, top, hsp1)
  +hp1_pl : {T.Puts(m2, 0, S.Place(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.from_nat(nb), ebase) :
      {T.Puts(m2, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
     %St.at.place(nb, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, nb)), xl, xh, m3) = (%K.add.comm(nb, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : {N.fits(31n, Nat.add(i, nb)) == True{} : Bool} =
    (%K.add.comm(nb, i) : {N.fits(31n, _) == True{} : Bool}; Fr.room.fits(m2, top, Nat.add(nb, i), hr2, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc1)))
  +hi3 = Wr.inv.put.next(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, nb, hp1_snoc, hf_k1, rwx, hwords2)
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(nb, i)), xl, xh, m3, hp1, {==}), s3)
  +hr3 = inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  call_arg_two.put2(n, top, s, vs, cs, bank, acc_vs, wx, wy, xl, xh, yl, yh, ee, c, k, m, m2, m3, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3_2, hgs, hvs, hsp, hacc, hi3, hwords3, rwy, up, ins, hp1_pl,
    Fr.room.can(m3, top, Nat.add(nb, 1n+i), yl, yh, hr3, Fr.local.lt.end(1n+sp, top, False{}, 1n+i, hsp, hacc)))

def call_arg_two.exec(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx2: RefHolds(x, n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy2: RefHolds(y, n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg_two{}, x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs})) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv))) = hx2
  (+yl, (+yh, (rwy, hyv))) = hy2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hins0 = block.ins.xy.e0(Ma.Op.call_arg_two{}, x, y, Cd.Word32.k{U32.from_nat(i)}, rest, n, m2, pc, kc, fp, xl, xh, yl, yh, hy_if, hxv, hyv, hb2)
  +en = number.k(n, U32.from_nat(i))
  +hins = {(%en : Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(fp), 54, ee, _, xl, xh, yl, yh)>; hins0) :
    Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(fp), 54, ee, U32.from_nat(i), xl, xh, yl, yh)>}
  call_arg_two.put1(n, top, s, vs, cs, bank, acc_vs, wx, wy, xl, xh, yl, yh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, rwy, up, hins,
    Fr.room.can(m2, top, Nat.add(nb, i), xl, xh, hr2, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc1)))

def call_arg_two.woke(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg_two{}, x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most)) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, next.ge6(sp, top), next.fits(m, sp, top, acc_vs, hr, hsp, hacc_le), hwords)
  +hx2 = ref.holds.low(x, ws, n, wx, m, m2, fp, lw, hx)
  +hy2 = ref.holds.low(y, ws, n, wy, m, m2, fp, lw, hy)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.call_arg_two{}, x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, m2, pc, kc, s3, hb)
  call_arg_two.exec(n, top, s, vs, cs, bank, acc_vs, x, y, wx, wy, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hsp, hacc, hy_if, hi2, hwords2, hx2, hy2, hb2, up)

# LAW: Ma.Op.call_arg_two writes 2 argument words to next call frame Base(1 + sp, top) in <= 2 steps
def call_arg_two.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg_two{}, x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  call_arg_two.woke(n, top, s, vs, cs, bank, acc_vs, x, y, wx, wy, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hy_if, hi, hwords, hx, hy, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, nz, at))

# Result of a single call / call_one step: pushes Saved{pc, bank, vs} onto Calls and enters place + 1 at depth 1 + sp
def CallStep(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +callee_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m2),
        K.P2(F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
          K.P2(Sp.Inv(n, top, two, s, callee_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2),
            Aw.At(Md.Steps(k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs)))))>>

def inv.enter.call.of(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), m2),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hr: Fr.Room(m, top),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hpush: K.P2(Aw.Calm(m2, U32.from_nat(Nat.double(top))),
    K.P2(Fr.Room(m2, top),
      K.P2(St.Is(n, s, m2),
        Fr.Calls(Con{Fr.Saved{pc, bank, vs}, cs}, n, top, m2))))) ->
  Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2):
  (calm2, (room2, (is2, calls2))) = hpush
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hk = N.fits.le(31n, Nat.add(32n, sp), 48n, Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{32n}, Li.E.v{0n}}, Li.E.k{48n}, (hsp1, Unit{}), {==}), {==})
  +hlt = Li.le([sp, nb], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}}, Li.E.v{1n}, (hsp1, (Fr.fp.ge64(1n+sp, top, False{}), Unit{})), {==})
  (calm2, (room2, (is2,
    (Rf.words.put.below(acc_vs, m, 0, Nat.add(32n, sp), pc, U32.from_nat(fp), m2, n, nb, p, hk, next.fits(m, sp, top, acc_vs, hr, hsp, hacc), hlt, hwords),
     calls2))))

def inv.enter.call(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), m2),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top))) ->
  Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2):
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  inv.enter.call.of(n, top, s, vs, acc_vs, cs, bank, pc, m, m2, p, hsp, hacc, hr, hwords,
    Wr.inv.call.push(n, top, two, s, vs, cs, bank, pc, m, m2, p, hsp1, hgs, hvs, hi))

# Ma.Op.call (67)
def call.exec(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +fh: U32, +d: Nat, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hdat2: F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 67, ee, U32.from_nat(d), xl, xh, place, fh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  CallStep(n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +htopf = room.fits.top(m2, top, hr2)
  +ebase = call.base.eq(sp, top, hsp1)
  +ealt = call.alt.eq(sp, top, hsp1, htopf)
  +esp = u32.add1.succ(sp)
  +hp_save : {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(sp), 1n), 64), pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Left(U32.from_nat(sp), 1n), 64), St.At(Nat.add(32n, sp)), call.save.addr(sp)) :
      {T.Puts(m2, 0, _, pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +s3_23 = Bl.same3.put(m2, 0, St.At(Nat.add(32n, sp)), pc, U32.from_nat(fp), m3, hp, {==})
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, m3, b, ts, gs, xs, qs, most, up,
    D.none(67, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(d), xl, xh, place, fh, m2, False{},
      U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, ee, xl, xh, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), m3,
      ins, Ch.call(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(d), xl, xh, place, fh, m2, m3, hp_save), ({==}, {==})))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_23, s3),
     (Equal.trans(Maybe<&2, U32>, Me.Read(m3, 3, U32.add(pc, 3)), Me.Read(m2, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m2, m3, U32.add(pc, 3), s3_23), hdat2),
      (inv.enter.call(n, top, s, vs, acc_vs, cs, bank, pc, m2, m3, hp, hsp, hgs, hvs, hacc, hi2, hwords2),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
       %ebase : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), _, U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
       %ealt : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), _, U32.from_nat(1n+sp), two, acc, gs, xs, qs);
       %esp : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), _, two, acc, gs, xs, qs);
       at3))))))

def call.woke(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hf_nc: NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hf: RefVal(f, n, place, fh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most)) ->
  CallStep(n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, next.ge6(sp, top), next.fits(m, sp, top, acc_vs, hr, hsp, hacc), hwords)
  +hf2 = ref.val.low(f, ws, n, place, fh, m, m2, fp, lw, hf)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +en = number.k(n, U32.from_nat(d))
  +hdat2 : F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)) =
    (%en : F.At(m2, 3, U32.add(pc, 3), _); block.d.at(Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, hb2))
  +hins0 = block.ins.y(Ma.Op.call{}, f, 0, Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, fp, place, fh, hf_nc, {==}, hf2, hb2)
  +hins = {(%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => S.Ins(m2, pc, U32.from_nat(fp), 67, 0, _, xl, xh, place, fh)>>; hins0) :
    Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => S.Ins(m2, pc, U32.from_nat(fp), 67, 0, U32.from_nat(d), xl, xh, place, fh)>>}
  call.exec(n, top, s, vs, acc_vs, cs, bank, place, fh, d, 0, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hacc, hsp, hi2, hwords2, hdat2, up, hins,
    Fr.room.can(m2, top, Nat.add(32n, sp), pc, U32.from_nat(fp), hr2, save.lt.end(sp, top, hsp1)))

# LAW: Ma.Op.call saves (pc, fp) at slot 32 + sp and enters callee at place + 1 with depth 1 + sp
def call.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hf_nc: NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hf: RefVal(f, n, place, fh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallStep(n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  call.woke(n, top, s, vs, acc_vs, cs, bank, f, place, fh, d, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hf_nc, hi, hwords, hf, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.call_one (68)
def call_one.put2(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Bl.Same3(m, m3),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hi3: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3),
  hdat3: F.At(m3, 3, U32.add(pc, 3), U32.from_nat(d)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 68, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), U32.from_nat(d), xl, xh, place, fh),
  +hp_save: {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(List.length(&2, Fr.Saved, cs)), 1n), 64), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  CallStep(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+m4, +hp2) = can2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr3 = inv.room(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3, hi3)
  +htopf = room.fits.top(m3, top, hr3)
  +ebase = call.base.eq(sp, top, hsp1)
  +ealt = call.alt.eq(sp, top, hsp1, htopf)
  +esp = u32.add1.succ(sp)
  +to_u32 = U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two))
  +hp2_pl : {T.Puts(m3, 0, S.Place(to_u32, U32.from_nat(i)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, to_u32, U32.from_nat(nb), ebase) : {T.Puts(m3, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>};
     %St.at.place(nb, i) : {T.Puts(m3, 0, _, xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(i, nb)), xl, xh, m4) = (%K.add.comm(nb, i) : W.Put(m3, 0, St.At(_), xl, xh, m4); hp2)
  +s3_34 = Bl.same3.put(m3, 0, St.At(Nat.add(nb, i)), xl, xh, m4, hp2, {==})
  +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, m4, b, ts, gs, xs, qs, most, up,
    D.one(68, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh, m2, False{},
      U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, U32.from_nat(i), xl, xh, to_u32, m3, m4,
      ins, Ch.call_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh, m2, m3, hp_save), ({==}, {==}), hp2_pl))
  (1n+k, (m4, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_34, s3_2),
     (Equal.trans(Maybe<&2, U32>, Me.Read(m4, 3, U32.add(pc, 3)), Me.Read(m3, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m3, m4, U32.add(pc, 3), s3_34), hdat3),
      (Sp.inv.put.snoc(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, wx, xl, xh, m3, m4, hgs, hacc, hsp, hp2_snoc, rwx, hi3),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m4, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
       %ebase : Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), _, U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
       %ealt : Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), to_u32, _, U32.from_nat(1n+sp), two, acc, gs, xs, qs);
       %esp : Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), _, two, acc, gs, xs, qs);
       at4))))))

def call_one.put1(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hdat2: F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 68, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), U32.from_nat(d), xl, xh, place, fh),
  can1: W.Can.two(m2, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  CallStep(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hi3 = inv.enter.call(n, top, s, vs, acc_vs, cs, bank, pc, m2, m3, hp1, hsp, hgs, hvs, hacc_le, hi2, hwords2)
  +hr3 = inv.room(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3, hi3)
  +s3_23 = Bl.same3.put(m2, 0, St.At(Nat.add(32n, sp)), pc, U32.from_nat(fp), m3, hp1, {==})
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_23, s3)
  +hdat3 = Equal.trans(Maybe<&2, U32>, Me.Read(m3, 3, U32.add(pc, 3)), Me.Read(m2, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m2, m3, U32.add(pc, 3), s3_23), hdat2)
  +hp_save : {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(sp), 1n), 64), pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Left(U32.from_nat(sp), 1n), 64), St.At(Nat.add(32n, sp)), call.save.addr(sp)) :
      {T.Puts(m2, 0, _, pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  call_one.put2(n, top, s, vs, acc_vs, cs, bank, place, fh, d, wx, xl, xh, c, k, m, m2, m3, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3_2, hgs, hacc, hsp, hi3, hdat3, rwx, up, ins, hp_save,
    Fr.room.can(m3, top, Nat.add(nb, i), xl, xh, hr3, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc)))

def call_one.exec(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x), +hf_nc: NonCell(f),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx2: RefHolds(x, n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hf2: RefVal(f, n, place, fh, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  +hb2: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs})) ->
  CallStep(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv))) = hx2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +en = number.k(n, U32.from_nat(d))
  +hdat2 : F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)) =
    (%en : F.At(m2, 3, U32.add(pc, 3), _); block.d.at(Ma.Op.call_one{}, x, f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, hb2))
  +ins0 = block.ins.xy.nc(Ma.Op.call_one{}, x, f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, fp, xl, xh, place, fh, hx_nc, hf_nc, fits20.from_nat(i, hfi), hxv, hf2, hb2)
  +ins = {(%en : S.Ins(m2, pc, U32.from_nat(fp), 68, U32.from_nat(i), _, xl, xh, place, fh); ins0) :
    S.Ins(m2, pc, U32.from_nat(fp), 68, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh)}
  call_one.put1(n, top, s, vs, acc_vs, cs, bank, place, fh, d, wx, xl, xh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hacc, hsp, hi2, hwords2, hdat2, rwx, up, ins,
    Fr.room.can(m2, top, Nat.add(32n, sp), pc, U32.from_nat(fp), hr2, save.lt.end(sp, top, hsp1)))

def call_one.woke(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x), +hf_nc: NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hf: RefVal(f, n, place, fh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most)) ->
  CallStep(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, next.ge6(sp, top), next.fits(m, sp, top, acc_vs, hr, hsp, hacc_le), hwords)
  +hx2 = ref.holds.low(x, ws, n, wx, m, m2, fp, lw, hx)
  +hf2 = ref.val.low(f, ws, n, place, fh, m, m2, fp, lw, hf)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, m2, pc, kc, s3, hb)
  call_one.exec(n, top, s, vs, acc_vs, cs, bank, x, f, place, fh, d, wx, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hvs, hacc, hsp, hfi, hx_nc, hf_nc, hi2, hwords2, hx2, hf2, hb2, up)

# LAW: Ma.Op.call_one saves (pc, fp), writes last arg at Base(1 + sp, top) + i, and enters callee at place + 1
def call_one.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: NonCell(x), +hf_nc: NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx: RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hf: RefVal(f, n, place, fh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallStep(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  call_one.woke(n, top, s, vs, acc_vs, cs, bank, x, f, place, fh, d, wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hfi, hx_nc, hf_nc, hi, hwords, hx, hf, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, nz, at))

# Args.one and Args.two writing to next call frame Base(1 + sp, top)
def call_args.pack(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc3, kc3),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m3),
          K.P2(St.Words(acc_vs2, n, m3, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m3, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, pc0 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc0, kc3),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m3),
          K.P2(St.Words(acc_vs2, n, m3, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m3, pc0, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>>:
  (+k, (+m3, (+kc3, hrest))) = h
  (k, (m3, (pc3, (kc3, hrest))))

def args_one.next.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1),
  hb1: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, Out.xs(r)}, n, m1, pc1, kc1),
  harg: CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m, m2),
      K.P2(Bl.Block(Out.xs(r), n, m2, U32.add(pc1, 4), kc2),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
          K.P2(St.Words(Nt.Wds.snoc(acc_vs, wx), n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m2, U32.add(pc1, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>:
  (_, (_, hbr)) = hb1
  (+k2, (+m2, (_, (+s3_2, (hi2, (hwords2, at2)))))) = harg
  +rx = Cd.Exp.ref(x, True{}, t)
  +at1 = U32.sub(kc1, pc1)
  +mx = Cd.Ref.mode(rx, at1)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at1, Cd.Mode.size(mx)))
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  (Nat.add(k1, k2), (m2, (U32.add(kc1, Bl.Mode.consts(mx, my)),
    (s3_all, (Bl.block.same3(Out.xs(r), n, m1, m2, U32.add(pc1, 4), U32.add(kc1, Bl.Mode.consts(mx, my)), s3_2, hbr),
      (hi2, (hwords2,
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, U32.add(pc1, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
        at2)))))))

def args_one.next.x(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Put(Ma.Op.call_arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), r)), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(x, True{}, t), n, wx, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))))>>>>) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m, m2),
      K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
          K.P2(St.Words(Nt.Wds.snoc(acc_vs, wx), n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>>:
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (_, (hx1, at1))))))))))) = hn1
  +rx = Cd.Exp.ref(x, True{}, t)
  +rxs = Out.xs(r)
  +ins1 : Cd.Instr = Cd.Instr{Ma.Op.call_arg{}, rx, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}
  +hb1a : Bl.Block(Con{ins1, rxs}, n, m1, pc1, kc1) = (%out.ins.xs(r, ins1) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +res = args_one.next.step(n, top, s, vs, acc_vs, cs, bank, x, wx, t, r, c, k1, m, m1, pc1, kc1, acc, gs, xs, qs, most, s3_1, hb1a,
    call_arg.step(n, top, s, vs, cs, bank, acc_vs, rx, wx, rxs, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      hgs, hvs, hsp, hacc, hi1, hwords1, hx1, hb1a, at1))
  call_args.pack(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, r, c, m, U32.add(pc1, 4), acc, gs, xs, qs, most, res)

def args_one.next(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  hnx: NeedOne(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), t, acc, gs, xs, qs, most, x, wx),
  hb: Bl.Block(Out.xs(Cd.Args.one(Ma.Op.call_arg{}, x, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m, m2),
      K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
          K.P2(St.Words(Nt.Wds.snoc(acc_vs, wx), n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>>:
  +r1 = Cd.Put(Ma.Op.call_arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), r)
  args_one.next.x(n, top, s, vs, acc_vs, cs, bank, x, wx, t, r, c, m, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc,
    hnx(True{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb)(hi)(hwords)(Unit{})(at))

def args_two.next.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1), s3_2: Bl.Same3(m1, m2),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, Out.xs(r)}, n, m2, pc2, kc2),
  harg: CallArgStep(n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, acc, gs, xs, qs, most)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, U32.add(pc2, 4), kc3),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m3),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m3, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>:
  (_, (_, hbr)) = hb2
  (+k3, (+m3, (_, (+s3_3, (hi3, (hwords3, at3)))))) = harg
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))
  +at2 = U32.sub(kc2, pc2)
  +mx = Cd.Ref.mode(rx, at2)
  +my = Cd.Ref.mode(ry, U32.add(at2, Cd.Mode.size(mx)))
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3,
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1))
  +ec1 = Equal.trans(Md.Cfg, Md.Steps(Nat.add(Nat.add(k1, k2), k3), c, most), Md.Steps(k3, Md.Steps(Nat.add(k1, k2), c, most), most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most),
    Hs.steps.add(Nat.add(k1, k2), k3, c, most), Equal.cong(Md.Cfg, Md.Cfg, z => Md.Steps(k3, z, most), Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)))
  (Nat.add(Nat.add(k1, k2), k3), (m3, (U32.add(kc2, Bl.Mode.consts(mx, my)),
    (s3_all, (Bl.block.same3(Out.xs(r), n, m2, m3, U32.add(pc2, 4), U32.add(kc2, Bl.Mode.consts(mx, my)), s3_3, hbr),
      (hi3, (hwords3,
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(Nat.add(k1, k2), k3), c, most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), ec1) :
          Aw.At(_, m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
        at3)))))))

def args_two.next.y(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  s3_1: Bl.Same3(m, m1),
  hn2: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(Bl.Same3(m1, m2),
      K.P2(Bl.Block(Out.xs(Cd.Put(Ma.Op.call_arg_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), List.length(&2, Nt.Wd, acc_vs), r)), n, m2, pc2, kc2),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
          K.P2(St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            K.P2(RefHolds(Cd.Exp.ref(x, True{}, t), n, wx, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
              K.P2(Ref.below(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), Cd.Exp.next(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))),
                K.P2(RefHolds(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), n, wy, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))))>>>>) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, pc3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc3, kc3),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m3),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m3, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m3, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>>:
  (+k2, (+m2, (+pc2, (+kc2, (s3_2, (hb2, (hi2, (hwords2, (hx2, (_, (hy2, at2))))))))))) = hn2
  +rx = Cd.Exp.ref(x, True{}, t)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +rxs = Out.xs(r)
  +ins2 : Cd.Instr = Cd.Instr{Ma.Op.call_arg_two{}, rx, ry, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}
  +hb2a : Bl.Block(Con{ins2, rxs}, n, m2, pc2, kc2) = (%out.ins.xs(r, ins2) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +res = args_two.next.step(n, top, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r, c, k1, k2, m, m1, m2, pc2, kc2, acc, gs, xs, qs, most, s3_1, s3_2, hb2a,
    call_arg_two.step(n, top, s, vs, cs, bank, acc_vs, rx, ry, wx, wy, rxs, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, gs, xs, qs, most,
      hgs, hvs, hsp, hacc, h => leaves.noncell(rx, y, u, h), hi2, hwords2, hx2, hy2, hb2a, at2))
  call_args.pack(n, top, s, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, r, c, m, U32.add(pc2, 4), acc, gs, xs, qs, most, res)

def args_two.next.x(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hny: NeedOne(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), t, acc, gs, xs, qs, most, y, wy),
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Put(Ma.Op.call_arg_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), List.length(&2, Nt.Wd, acc_vs), r))), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(x, True{}, t), n, wx, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))))>>>>) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, pc3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc3, kc3),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m3),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m3, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m3, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>>:
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (hbel1, (hx1, at1))))))))))) = hn1
  +rx = Cd.Exp.ref(x, True{}, t)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  args_two.next.y(n, top, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r, c, k1, m, m1, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, s3_1,
    hny(ok2)(u)(Cd.Put(Ma.Op.call_arg_two{}, rx, Cd.Exp.ref(y, ok2, u), List.length(&2, Nt.Wd, acc_vs), r))(acc_vs)(Keep.ref{rx, wx})(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(exp.next.ge(x, True{}, t))(exp.next.le(x, True{}, t))(hbel1)(hb1)(hi1)(hwords1)(hx1)(at1))

def args_two.next(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hnx: NeedOne(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), t, acc, gs, xs, qs, most, x, wx),
  hny: NeedOne(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), t, acc, gs, xs, qs, most, y, wy),
  hb: Bl.Block(Out.xs(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, U32, pc3 => Sigma<&2, &2, U32, kc3 =>
    K.P2(Bl.Same3(m, m3),
      K.P2(Bl.Block(Out.xs(r), n, m3, pc3, kc3),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m3),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m3, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k, c, most), m3, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>>:
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +r1 = Cd.Exp.need(y, ok2, u, Cd.Put(Ma.Op.call_arg_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), List.length(&2, Nt.Wd, acc_vs), r))
  args_two.next.x(n, top, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r, c, m, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hny,
    hnx(True{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb)(hi)(hwords)(Unit{})(at))

# End-to-end Cd.Call.put
def CallOut(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +callee_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +r: Cd.Out, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, call_pc => Sigma<&2, &2, U32, kc_ret =>
    K.P2(Bl.Same3(m, m2),
      K.P2(F.At(m2, 3, U32.add(call_pc, 3), U32.from_nat(d)),
        K.P2(Bl.Block(Out.xs(r), n, m2, U32.add(call_pc, 4), kc_ret),
          K.P2(Sp.Inv(n, top, two, s, callee_vs, Con{Fr.Saved{call_pc, bank, vs}, cs}, False{}, m2),
            Aw.At(Md.Steps(k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs)))))>>>>

def call.out.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +callee_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +call_pc: U32, +kc_ret: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1),
  hbr1: Bl.Block(Out.xs(r), n, m1, U32.add(call_pc, 4), kc_ret),
  h2: CallStep(n, top, s, vs, callee_vs, cs, bank, place, d, Md.Steps(k1, c, most), m1, call_pc, acc, gs, xs, qs, most)) ->
  CallOut(n, top, s, vs, callee_vs, cs, bank, place, d, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (_, (+s3_2, (hdat2, (hi2, at2)))))) = h2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (call_pc, (kc_ret,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
     (hdat2, (Bl.block.same3(Out.xs(r), n, m1, m2, U32.add(call_pc, 4), kc_ret, s3_2, hbr1),
       (hi2,
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        at2))))))))

def call.out.chain(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +callee_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1),
  h2: CallOut(n, top, s, vs, callee_vs, cs, bank, place, d, r, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  CallOut(n, top, s, vs, callee_vs, cs, bank, place, d, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+call_pc, (+kc_ret, (s3_2, (hdat2, (hbr2, (hi2, at2)))))))) = h2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (call_pc, (kc_ret,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
     (hdat2, (hbr2, (hi2,
       %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
         Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
       at2))))))))

def call.put.nil(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hb: Bl.Block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, Cd.Ref.const{wl, wh}, 0, Cd.Word32.k{U32.from_nat(d)}}, Out.xs(r)}, n, m, pc, kc),
  hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallOut(n, top, s, vs, acc_vs, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most):
  (_, (_, hbr)) = hb
  +f : Cd.Ref = Cd.Ref.const{wl, wh}
  +at0 = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at0)
  +my = Cd.Ref.mode(f, U32.add(at0, Cd.Mode.size(mx)))
  call.out.step(n, top, s, vs, acc_vs, cs, bank, Re.Number(n, wl), d, r, c, 0n, m, m, pc, U32.add(kc, Bl.Mode.consts(mx, my)), acc, gs, xs, qs, most, {==}, hbr,
    call.step(n, top, s, vs, acc_vs, cs, bank, f, Re.Number(n, wl), Re.Number(n, wh), d, Out.xs(r), c, m, pc, kc, acc, gs, xs, qs, most,
      htop, hgs, hvs, hacc, hsp, Unit{}, hi, hwords, ({==}, {==}), hb, at))

def call.put.one.go(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  s3_1: Bl.Same3(m, m1),
  +hb1: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, Out.xs(r)}, n, m1, pc1, kc1),
  hi1: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m1),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx1: RefHolds(Cd.Exp.ref(x, False{}, t), n, wx, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  at1: Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, [wx]), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most):
  (_, (_, hbr1)) = hb1
  +rx = Cd.Exp.ref(x, False{}, t)
  +f : Cd.Ref = Cd.Ref.const{wl, wh}
  +at1_off = U32.sub(kc1, pc1)
  +mx = Cd.Ref.mode(rx, at1_off)
  +my = Cd.Ref.mode(f, U32.add(at1_off, Cd.Mode.size(mx)))
  %snoc.app(acc_vs, wx) : CallOut(n, top, s, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most)
  call.out.step(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, wl), d, r, c, k1, m, m1, pc1, U32.add(kc1, Bl.Mode.consts(mx, my)), acc, gs, xs, qs, most, s3_1, hbr1,
    call_one.step(n, top, s, vs, acc_vs, cs, bank, rx, f, Re.Number(n, wl), Re.Number(n, wh), d, wx, Out.xs(r), Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      hgs, hvs, hacc, hsp, hfi, exp.ref.noncell(x, t), Unit{}, hi1, hwords1, hx1, ({==}, {==}), hb1, at1))

def call.put.one(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d)), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m1),
          K.P2(St.Words(acc_vs, n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(x, False{}, t), n, wx, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))))>>>>) ->
  CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, [wx]), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, (_, (_, (hx1, at1))))))))))) = hn1
  +ins1 : Cd.Instr = Cd.Instr{Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}
  +e1 = Equal.trans(List<&2, Cd.Instr>,
    Out.xs(Cd.Out.uses(Cd.Out.ins(r, ins1), d)), Out.xs(Cd.Out.ins(r, ins1)), Con{ins1, Out.xs(r)},
    out.uses.xs(Cd.Out.ins(r, ins1), d), out.ins.xs(r, ins1))
  +hb1a : Bl.Block(Con{ins1, Out.xs(r)}, n, m1, pc1, kc1) = (%e1 : Bl.Block(_, n, m1, pc1, kc1); hb1)
  call.put.one.go(n, top, s, vs, acc_vs, cs, bank, wl, wh, d, x, wx, t, r, c, k1, m, m1, pc1, kc1, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hfi, s3_1, hb1a, hi1, hwords1, hx1, at1)

def call.put.two.of(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +r2: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(r2), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m1),
          K.P2(St.Words(Nt.Wds.snoc(acc_vs, wx), n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>>,
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Block(Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m1) ->
    St.Words(Nt.Wds.snoc(acc_vs, wx), n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs) ->
    CallOut(n, top, s, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), cs, bank, place, d, r, c1, m1, acc, gs, xs, qs, most)) ->
  CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), cs, bank, place, d, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, at1)))))))) = h1
  %app.snoc.cons(acc_vs, wx, [wy]) : CallOut(n, top, s, vs, _, cs, bank, place, d, r, c, m, acc, gs, xs, qs, most)
  call.out.chain(n, top, s, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), cs, bank, place, d, r, c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hb1)(hi1)(hwords1)(at1))

def call.put.cons(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +wx: Nt.Wd, +wy: Nt.Wd, +wz: Nt.Wd, +wrest: List<&2, Nt.Wd>, +r: Cd.Out, +r2: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(r2), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m1),
          K.P2(St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
            Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>>>,
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Block(Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m1) ->
    St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs) ->
    CallOut(n, top, s, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, d, r, c1, m1, acc, gs, xs, qs, most)) ->
  CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}), cs, bank, place, d, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (s3_1, (hb1, (hi1, (hwords1, at1)))))))) = h1
  +evs : {List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
    Equal.trans(List<&2, Nt.Wd>,
      List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}),
      List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
      List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
      app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
      app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
  %evs : CallOut(n, top, s, vs, _, cs, bank, place, d, r, c, m, acc, gs, xs, qs, most)
  call.out.chain(n, top, s, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, d, r, c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hb1)(hi1)(hwords1)(at1))

# LAW: Cd.Call.put(es, Ref.const{wl, wh}, d, len(acc_vs), t, r) writes all arguments to Base(1 + sp, top), saves caller frame, and enters Re.Number(n, wl) + 1 at depth 1 + sp
def call.put(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hft: {N.fits(20n, top) == True{} : Bool},
  hneeds: Needs(es, ws, n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), t, acc, gs, xs, qs, most),
  hb: Bl.Block(Out.xs(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most):
  match es ws hlen hneeds hb:
    case Nil{} Nil{} hle _ hb0:
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, Cd.Ref.const{wl, wh}, 0, Cd.Word32.k{U32.from_nat(d)}}
      +e0 = Equal.trans(List<&2, Cd.Instr>,
        Out.xs(Cd.Out.uses(Cd.Out.ins(r, ins0), d)), Out.xs(Cd.Out.ins(r, ins0)), Con{ins0, Out.xs(r)},
        out.uses.xs(Cd.Out.ins(r, ins0), d), out.ins.xs(r, ins0))
      +hb0a : Bl.Block(Con{ins0, Out.xs(r)}, n, m, pc, kc) = (%e0 : Bl.Block(_, n, m, pc, kc); hb0)
      +hacc : Li.Le(List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.zero(List.length(&2, Nt.Wd, acc_vs)) : Li.Le(_, top); hle)
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        CallOut(n, top, s, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most)
      call.put.nil(n, top, s, vs, acc_vs, cs, bank, wl, wh, d, r, c, m, pc, kc, acc, gs, xs, qs, most, htop, hgs, hvs, hacc, hsp, hb0a, hi, hwords, at)
    case Con{+x, Nil{}} Con{+wx, Nil{}} hle Tuple{hnx, _} hb0:
      +hacc : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top) =
        (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, top); hle)
      +hfi = N.fits.le(20n, List.length(&2, Nt.Wd, acc_vs), top, Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==}), hft)
      +r1 = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d)
      call.put.one(n, top, s, vs, acc_vs, cs, bank, wl, wh, d, x, wx, t, r, c, m, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hfi,
        hnx(False{})(t)(r1)(acc_vs)(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb0)(hi)(hwords)(Unit{})(at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hle Tuple{hnx, Tuple{hny, _}} hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hacc : Li.Le(1n+i, top) =
        Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle, Unit{}), {==})
      +acc1 = Nt.Wds.snoc(acc_vs, wx)
      +elen1 : {List.length(&2, Nt.Wd, acc1) == 1n+i : Nat} = snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc1), 1n), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.v{1n}, (hle, Unit{}), {==}))
      +r2 = Cd.Call.put(Con{y, Nil{}}, Cd.Ref.const{wl, wh}, d, 1n+i, t, r)
      call.put.two.of(n, top, s, vs, acc_vs, cs, bank, Re.Number(n, wl), d, wx, wy, r, r2, c, m, acc, gs, xs, qs, most,
        args_one.next(n, top, s, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hnx, hb0, hi, hwords, at),
        +c1 => +m1 => +pc1 => +kc1 => hb1 => hi1 => hwords1 => at1 =>
          call.put(Con{y, Nil{}}, Con{wy, Nil{}}, n, top, s, vs, acc1, cs, bank, wl, wh, d, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hlen1, hft, (hny, Unit{}),
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Bl.Block(Out.xs(Cd.Call.put(Con{y, Nil{}}, Cd.Ref.const{wl, wh}, d, _, t, r)), n, m1, pc1, kc1); hb1), hi1, hwords1, at1))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hle Tuple{hnx, Tuple{hny, hnr}} hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hacc : Li.Le(2n+i, top) =
        Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {List.length(&2, Nt.Wd, acc2) == 2n+i : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}],
           Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +r2 = Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, 2n+i, t, r)
      call.put.cons(n, top, s, vs, acc_vs, cs, bank, Re.Number(n, wl), d, wx, wy, wz, wrest, r, r2, c, m, acc, gs, xs, qs, most,
        args_two.next(n, top, s, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hnx, hny, hb0, hi, hwords, at),
        +c1 => +m1 => +pc1 => +kc1 => hb1 => hi1 => hwords1 => at1 =>
          call.put(Con{z, erest}, Con{wz, wrest}, n, top, s, vs, acc2, cs, bank, wl, wh, d, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hlen2, hft, hnr,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Bl.Block(Out.xs(Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, _, t, r)), n, m1, pc1, kc1); hb1), hi1, hwords1, at1))
    case Nil{} Con{wa, wb} _ h0 _:
      Empty.absurd(CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, _} Nil{} _ h0 _:
      Empty.absurd(CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Nil{}} Con{wa, Con{wb, wc}} _ Tuple{_, h0} _:
      Empty.absurd(CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, _}} Con{wa, Nil{}} _ Tuple{_, h0} _:
      Empty.absurd(CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ Tuple{_, Tuple{_, h0}} _:
      Empty.absurd(CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Con{_, _}}} Con{wa, Con{wb, Nil{}}} _ Tuple{_, Tuple{_, h0}} _:
      Empty.absurd(CallOut(n, top, s, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)

# Section 7: Return (`Ma.Op.return`, `Nt.Ins.ret`)
# ------------------------------------------------

def u32.sub1.succ(+k: Nat) -> {U32.sub(U32.from_nat(1n+k), 1) == U32.from_nat(k) : U32}:
  %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.sub(_, 1) == U32.from_nat(k) : U32}
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.sub(Gr.U(1n+k), 1) == _ : U32}
  Gr.eq([k], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.v{0n}}, {==})

# General Inv update for overwriting/setting any local d < top in the current frame
def inv.put.set.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +w: Nt.Wd, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +q: Nat, +hsz: {W.Size(m, 0) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool}, +hle_end: Li.Le(Fr.Frame.end(top), Q.times2(13n, q)),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2),
  rw: Re.Is(n, w, rl, rh),
  hcalm: Aw.Calm(m, two), his: St.Is(n, s, m),
  hloc: St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls: Fr.Calls(cs, n, top, m)) ->
  Sp.Inv(n, top, two, s, Nt.Wds.set(vs, d, w), cs, bank, m2):
  +hr = Wr.room.mk(m, top, q, hsz, fq, hle_end)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(d, fp)
  +hlt_end : Li.Le(1n+k, Fr.Frame.end(top)) = (%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd))
  +hk = Fr.room.fits(m, top, k, hr, hlt_end)
  +hki_q = K.le.trans(1n+k, Fr.Frame.end(top), Q.times2(13n, q), hlt_end, hle_end)
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m, 0), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(k), rl, rh, m2, 0, p), hsz)
  +hend_vs = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hvs_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend_vs, Fr.room.fits.end(m, top, hr))
  +hge64 = Li.le([d, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([List.length(&2, Nt.Wd, St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (hgs, (hge64, Unit{})), {==})
  +hge_base = Li.le([Fr.Base(sp, top), fp, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (Fr.fp.ge.base(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  (St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, hcalm),
   (Fr.room.put(m, 0, St.At(k), rl, rh, m2, top, p, hr),
    (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
     (Rf.words.put.set(vs, d, m, 0, q, rl, rh, m2, n, w, fp, p, hsz2, fq, hki_q, hvs_fit, rw, hloc),
      Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls)))))

# LAW: writing a local at any d < top updates Inv with Nt.Wds.set(vs, d, w)
def inv.put.set(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +w: Nt.Wd, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2),
  rw: Re.Is(n, w, rl, rh), hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, s, Nt.Wds.set(vs, d, w), cs, bank, m2):
  (hcalm, ((+q, (hsz, (fq, hle_end))), (his, (hloc, hcalls)))) = hi
  inv.put.set.of(n, top, two, s, vs, cs, bank, d, w, rl, rh, m, m2, q, hsz, fq, hle_end, hgs, hvs, hd, hsp, p, rw, hcalm, his, hloc, hcalls)

def RetStep(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs2_out: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank2: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Sp.Inv(n, top, two, s, vs2_out, rest_cs, bank2, m3),
          Aw.At(Md.Steps(k, c, most), m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, gs, xs, qs))))>>

# Core return step (writes return value to caller's local d2 via Nt.Wds.set)
def return.set.put(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +d2: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32, +d0: Cd.Word32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2),
  hdat2: F.At(m2, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), 69, ee, Re.Number(n, d0), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Fp(List.length(&2, Fr.Saved, rest_cs), top, bank2), d2)), xl, xh)) ->
  RetStep(n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (calm2, (+hr2, (his2, (_, ((+hvs2_le, (+hh_save, hwords_vs2)), hcalls_rest))))) = hi2
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +fp2 = Fr.Fp(sp_prev, top, bank2)
  +alt2 = Fr.Alt(sp_prev, top, bank2)
  +hg_at = K.p2.fst({Me.Read(m2, 0, St.At(Nat.add(32n, sp_prev))) == Some{pc2} : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(Nat.add(32n, sp_prev)), 1)) == Some{U32.from_nat(fp2)} : Maybe<&2, U32>}, hh_save)
  +hq_at = K.p2.snd({Me.Read(m2, 0, St.At(Nat.add(32n, sp_prev))) == Some{pc2} : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(Nat.add(32n, sp_prev)), 1)) == Some{U32.from_nat(fp2)} : Maybe<&2, U32>}, hh_save)
  +hsp1 = Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hspf = N.fits.le(32n, sp_prev, 16n, Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==}), {==})
  +htopf = room.fits.top(m2, top, hr2)
  +esub = u32.sub1.succ(sp_prev)
  +eaddr : {U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64) == St.At(Nat.add(32n, sp_prev)) : U32} =
    (%Equal.sym(U32, U32.sub(U32.from_nat(sp), 1), U32.from_nat(sp_prev), esub) : {U32.add(O.Left(_, 1n), 64) == St.At(Nat.add(32n, sp_prev)) : U32}; call.save.addr(sp_prev))
  +hg_ret : F.At(m2, 0, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), pc2) =
    (%Equal.sym(U32, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), St.At(Nat.add(32n, sp_prev)), eaddr) : F.At(m2, 0, _, pc2); hg_at)
  +hq_ret : F.At(m2, 0, U32.add(U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), 1), U32.from_nat(fp2)) =
    (%Equal.sym(U32, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), St.At(Nat.add(32n, sp_prev)), eaddr) : F.At(m2, 0, U32.add(_, 1), U32.from_nat(fp2)); hq_at)
  +ealt2 : {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)) == U32.from_nat(alt2) : U32} =
    (%Equal.sym(U32, U32.sub(U32.from_nat(sp), 1), U32.from_nat(sp_prev), esub) :
      {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(_, two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)) == U32.from_nat(alt2) : U32};
     Wr.return.alt(sp_prev, top, bank2, hspf, htopf))
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(fp2), U32.from_nat(d2)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(fp2, d2) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_comm : W.Put(m2, 0, St.At(Nat.add(d2, fp2)), xl, xh, m3) = (%K.add.comm(fp2, d2) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hi_caller : Sp.Inv(n, top, two, s, vs2, rest_cs, bank2, m2) = (calm2, (hr2, (his2, (hwords_vs2, hcalls_rest))))
  +hi3 = inv.put.set(n, top, two, s, vs2, rest_cs, bank2, d2, wx, xl, xh, m2, m3, hgs, hvs2_le, hd2, hsp1, hp_comm, rwx, hi_caller)
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), U32.sub(U32.from_nat(sp), 1), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(69, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, Re.Number(n, d0), xl, xh, yl, yh, m2, False{},
      U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), U32.sub(U32.from_nat(sp), 1), acc, U32.from_nat(d2), xl, xh, U32.from_nat(fp2), m2, m3,
      ins, Ch.returns(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, Re.Number(n, d0), xl, xh, yl, yh, m2, pc2, U32.from_nat(fp2), U32.from_nat(d2), hg_ret, hq_ret, hdat2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(fp2, d2)), xl, xh, m3, hp, {==}), s3),
     (hi3,
      %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
        Aw.At(_, m3, U32.add(pc2, 4), U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp_prev), two, acc, gs, xs, qs);
      %ealt2 : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(pc2, 4), U32.from_nat(fp2), _, U32.from_nat(sp_prev), two, acc, gs, xs, qs);
      %esub : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), _, two, acc, gs, xs, qs);
      at3)))))

def return.set.exec(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +d2: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2),
  hx2: RefHolds(x, n, wx, m2, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
  hdat2: F.At(m2, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  hb2: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m2, pc, kc),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs})) ->
  RetStep(n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, +hxv))) = hx2
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +fp2 = Fr.Fp(sp_prev, top, bank2)
  +hsp1 = Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr2 = inv.room(n, top, two, s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2, hi2)
  +at = U32.sub(kc, pc)
  +ee_eq = u32.zero.or(De.Mode.e(Cd.Ref.mode(x, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; cell.fits20(x, at, n, xl, xh, m2, fp, hxv))
  +hins = block.ins.x(Ma.Op.return{}, x, 0, d0, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), x, Cd.Ref.cell{j, k0}, eq)),
    hxv, hb2)
  return.set.put(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, d2, wx, xl, xh, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), d0, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hd2, hsp, hi2, hdat2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(fp2, d2), xl, xh, hr2, Fr.local.lt.end(sp_prev, top, bank2, d2, hsp1, hd2)))

def return.set.woke(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +d2: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m),
  hx: RefHolds(x, n, wx, m, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most)) ->
  RetStep(n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, up))))))))) = wk
  +sp : Nat = 1n+List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hi2 = Sp.inv.low(n, top, two, s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hx2 = ref.holds.low(x, ws, n, wx, m, m2, fp, lw, hx)
  +hdat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{U32.from_nat(d2)}, Bl.same3.read(m, m2, U32.add(pc2, 3), s3), hdat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, m2, pc, kc, s3, hb)
  return.set.exec(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, x, d0, d2, wx, rest, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3, hgs, hd2, hsp, hi2, hx2, hdat2, hb2, up)

# LAW: Ma.Op.return pops the caller frame, writes return value into caller's local d2 (via Nt.Wds.set), and resumes at pc2 + 4
def return.set(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +d2: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m),
  hx: RefHolds(x, n, wx, m, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetStep(n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp : Nat = 1n+List.length(&2, Fr.Saved, rest_cs)
  +htop = Li.le([d2, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd2, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  return.set.woke(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, x, d0, d2, wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hd2, hsp, hi, hx, hdat, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, nz, at))

def wds.set.len(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nt.Wds.set(ws, List.length(&2, Nt.Wd, ws), w) == Nt.Wds.snoc(ws, w) : List<&2, Nt.Wd>}:
  match ws:
    case Nil{}:
      {==}
    case Con{v, rest}:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, r => Con{v, r}, Nt.Wds.set(rest, List.length(&2, Nt.Wd, rest), w), Nt.Wds.snoc(rest, w), wds.set.len(rest, w))

# LAW: Ma.Op.return appends the return value to caller's locals when d2 == len(vs2)
def return.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m),
  hx: RefHolds(x, n, wx, m, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(List.length(&2, Nt.Wd, vs2))),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetStep(n, top, s, Nt.Wds.snoc(vs2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  %wds.set.len(vs2, wx) : RetStep(n, top, s, _, rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most)
  return.set(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, x, d0, List.length(&2, Nt.Wd, vs2), wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hvs2, hsp, hi, hx, hdat, hb, at)

# End-to-end Cd.Ins.code(Nt.Ins.ret{e}, t, r)
def RetOut(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs2_out: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank2: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(Bl.Same3(m, m2),
      K.P2(Sp.Inv(n, top, two, s, vs2_out, rest_cs, bank2, m2),
        Aw.At(Md.Steps(k, c, most), m2, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, gs, xs, qs)))>>

def ret.out.step(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs2_out: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank2: Bool,
  +pc2: U32, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  s3_1: Bl.Same3(m, m1),
  h2: RetStep(n, top, s, vs2_out, rest_cs, bank2, pc2, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  RetOut(n, top, s, vs2_out, rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (_, (s3_2, (hi2, at2))))) = h2
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
     (hi2,
      %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
        Aw.At(_, m2, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, gs, xs, qs);
      at2))))

def ret.code.of(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +we: Nt.Wd, +d2: Nat, +t: Nat, +r: Cd.Out, +dest: Nat, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  hn1: Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, kc1 =>
    K.P2(Bl.Same3(m, m1),
      K.P2(Bl.Block(Out.xs(Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r)), n, m1, pc1, kc1),
        K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1),
          K.P2(St.Words(Nil{}, n, m1, 0, dest),
            K.P2(Unit,
              K.P2(Ref.below(Cd.Exp.ref(e, True{}, t), Cd.Exp.next(e, True{}, t)),
                K.P2(RefHolds(Cd.Exp.ref(e, True{}, t), n, we, m1, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
                  Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))))>>>>) ->
  RetOut(n, top, s, Nt.Wds.set(vs2, d2, we), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+s3_1, (hb1, (hi1, (_, (_, (_, (he1, at1))))))))))) = hn1
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hb1a : Bl.Block(Con{ins0, Out.xs(r)}, n, m1, pc1, kc1) = (%out.ins.xs(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hdat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{U32.from_nat(d2)}, Bl.same3.read(m, m1, U32.add(pc2, 3), s3_1), hdat)
  ret.out.step(n, top, s, Nt.Wds.set(vs2, d2, we), rest_cs, bank2, pc2, c, k1, m, m1, acc, gs, xs, qs, most, s3_1,
    return.set(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, Cd.Exp.ref(e, True{}, t), Cd.Word32.k{0}, d2, we, Out.xs(r), Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      hgs, hvs, hd2, hsp, hi1, he1, hdat1, hb1a, at1))

# LAW: Cd.Ins.code(Nt.Ins.ret{e}, t, r) evaluates e, pops the caller frame, writes the return word to caller's local d2, and resumes at pc2 + 4
def ret.code(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +we: Nt.Wd, +d2: Nat, +t: Nat, +r: Cd.Out, +dest: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  hne: NeedOne(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, dest, t, acc, gs, xs, qs, most, e, we),
  hb: Bl.Block(Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, t, r)), n, m, pc, kc),
  hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetOut(n, top, s, Nt.Wds.set(vs2, d2, we), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  +r1 = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r)
  ret.code.of(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, e, we, d2, t, r, dest, c, m, acc, gs, xs, qs, most, hgs, hvs, hd2, hsp, hdat,
    hne(True{})(t)(r1)(Nil{})(Keep.none{})(c)(m)(pc)(kc)(K.le.refl(t))(K.le.succ(t, t, K.le.refl(t)))(Unit{})(hb)(hi)(Unit{})(Unit{})(at))

# Section 8: Trap (`Nt.Ins.trap`, `Cd.Host.put(6, ...)`)
# ------------------------------------------------------

# Helper: decode Ma.Op.host with Ref.any operands and fixed (w0, w1) across any Bl.Same3 buffer
def trap.ins.fixed(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +fp: Nat, +w0: U32, +w1: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, 0), Cd.Ref.mode(Cd.Ref.any{}, 0), 70, 0, Cd.Word32.k{6}, Nil{}), n, Nil{}), m, pc),
  hw0: F.At(m, 3, pc, w0), hw1: F.At(m, 3, U32.add(pc, 1), w1)) ->
  S.Ins(m, pc, U32.from_nat(fp), 70, 0, 6, w0, w1, w0, w1):
  +en = number.k(n, 6)
  +arg0 : O.Arg(O.Mode.const{}, 0, 0, pc, U32.from_nat(fp), m, w0, w1) =
    (%Equal.sym(U32, U32.add(pc, 0), pc, Bl.u32.add.zero(pc)) : F.At(m, 3, _, w0); hw0,
     %Equal.sym(U32, U32.add(pc, 0), pc, Bl.u32.add.zero(pc)) : F.At(m, 3, U32.add(_, 1), w1); hw1)
  %en : S.Ins(m, pc, U32.from_nat(fp), 70, 0, _, w0, w1, w0, w1)
  De.instr(m, pc, U32.from_nat(fp), Ma.Op.host{}, Cd.Ref.mode(Cd.Ref.any{}, 0), Cd.Ref.mode(Cd.Ref.any{}, 0), 0, Cd.Word32.k{6}, Nil{}, n, O.Mode.const{}, O.Mode.const{}, w0, w1, w0, w1, {==}, {==}, {==}, hc, arg0, arg0)

def trap.hc.w01(n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, 0), Cd.Ref.mode(Cd.Ref.any{}, 0), 70, 0, Cd.Word32.k{6}, Nil{}), n, Nil{}), m, pc)) ->
  Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => K.P2(F.At(m, 3, pc, w0), F.At(m, 3, U32.add(pc, 1), w1))>>:
  match n hc:
    case Re.Nums{_, _} Tuple{h0, Tuple{h1, _}}:
      (U32.or(U32.or(70, U32.shln(1, 8n)), U32.or(U32.shln(1, 10n), U32.shln(U32.or(0, U32.or(0, 0)), 12n))), (0, (h0, h1)))

def trap.serve.of(+n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +calm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(U32.from_nat(Fr.Fp(sp, top, bank)), 0)),
  +hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, 0), Cd.Ref.mode(Cd.Ref.any{}, 0), 70, 0, Cd.Word32.k{6}, Nil{}), n, Nil{}), m, pc),
  hw01: Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => K.P2(F.At(m, 3, pc, w0), F.At(m, 3, U32.add(pc, 1), w1))>>,
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (+w0, (+w1, (+hw0, +hw1))) = hw01
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  Hs.serve.none(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, w0, w0, gs, xs, qs, most,
    Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 6, w0, w1, w0, w1, gs, xs, qs, most, calm, r5, nz, at,
      +m1 => +ws1 => lw =>
        (+s3 = Bl.same3.low(ws1, m, m1, lw);
         trap.ins.fixed(n, m1, pc, fp, w0, w1,
           Bl.code.same3(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, 0), Cd.Ref.mode(Cd.Ref.any{}, 0), 70, 0, Cd.Word32.k{6}, Nil{}), n, Nil{}), m, m1, pc, s3, hc),
           Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, pc), Me.Read(m, 3, pc), Some{w0}, Bl.same3.read(m, m1, pc, s3), hw0),
           Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc, 1)), Me.Read(m, 3, U32.add(pc, 1)), Some{w1}, Bl.same3.read(m, m1, U32.add(pc, 1), s3), hw1)))))

def trap.serve.block(+n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +calm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(U32.from_nat(Fr.Fp(sp, top, bank)), 0)),
  hba: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (+hc, _) = hba
  trap.serve.of(n, top, two, sp, bank, c, m, pc, acc, gs, xs, qs, most, calm, r5, nz, hc, trap.hc.w01(n, m, pc, hc), at)

# LAW: Nt.Ins.trap / Cd.Host.put(6, Ref.any{}, Ref.any{}, r) reaches Outcome.no_result in <= 3 steps via Hs.host.serve + Hs.serve.none
def trap.serve.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  r5: Ov.Reads(m, 0, 5, 0),
  hb: Bl.Block(Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}
  +hba : Bl.Block(Con{ins0, Out.xs(r)}, n, m, pc, kc) = (%out.ins.xs(r, ins0) : Bl.Block(_, n, m, pc, kc); hb)
  trap.serve.block(n, top, two, sp, bank, Out.xs(r), c, m, pc, kc, acc, gs, xs, qs, most, calm, r5, Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop), hba, at)

# Standalone trap step requiring ONLY Sp.Inv (no control[5] == 0 hypothesis needed)
def trap.exec(+top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +g2: Lo.Big(m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), 70, 0, 6, xl, xh, yl, yh)>>>>) ->
  TrapStep(c, most):
  (+xl, (+xh, (+yl, (+yh, ins)))) = hins
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +m3 = Sv.Spirv.with_control(m2, 3, xl)
  +hw1 = Lo.wrote(m2, 3, xl, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 3, xl, m3, 0, hw1))
  +m4 = Sv.Spirv.with_control(m3, 4, yl)
  +hw2 = Lo.wrote(m3, 4, yl, g3, {==})
  +g4 = Lo.big.move(m3, m4, g3, W.size(m3, 0, 4, yl, m4, 0, hw2))
  +m5 = Sv.Spirv.with_control(m4, 0, 6)
  +hw3 = Lo.wrote(m4, 0, 6, g4, {==})
  +g5 = Lo.big.move(m4, m5, g4, W.size(m4, 0, 0, 6, m5, 0, hw3))
  +r0_5 = W.there(m4, 0, 0, 6, m5, hw3)
  +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m5, b, ts, gs, xs, qs, most, up,
    D.none(70, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl, xh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 6, xl, xh, U32.from_nat(fp), m5,
      ins, Ch.host(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl, xh, yl, yh, m2, m3, m4, m5, hw1, hw2, hw3), ({==}, {==})))
  stop6.none(c, k, m5, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g5, r0_5, hst)

def trap.woke(+n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most)) ->
  TrapStep(c, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, m2, pc, kc, s3, hb)
  +hins0 = block.ins.none(Ma.Op.host{}, 0, Cd.Word32.k{6}, rest, n, m2, pc, kc, fp, {==}, hb2)
  +en = number.k(n, 6)
  +hins = {(%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 70, 0, _, xl, xh, yl, yh)>>>>; hins0) :
    Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 70, 0, 6, xl, xh, yl, yh)>>>>}
  trap.exec(top, two, sp, bank, c, k, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, g2, up, hins)

# LAW: Nt.Ins.trap (Cd.Host.put(6, Ref.any{}, Ref.any{}, r)) reaches Outcome.no_result in <= 3 steps from Sp.Inv alone
def trap.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}
  +hba : Bl.Block(Con{ins0, Out.xs(r)}, n, m, pc, kc) = (%out.ins.xs(r, ins0) : Bl.Block(_, n, m, pc, kc); hb)
  trap.woke(n, top, two, sp, bank, Out.xs(r), c, m, pc, kc, acc, gs, xs, qs, most, hba,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop), at))
