import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_inside_phase.bend as Ip
import ./lanes_follow_far.bend as Ff
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_late.bend as Lt
import ./lanes_follow_bulk.bend as Bf
import ./lanes_follow_tail_turn.bend as Td
import ./lanes_follow_tail_cells.bend as Tc

# The first step behind the way
# =============================
#
# For Tail.law of ./lanes_follow_way.bend. The round of the first step has the pages that the lane looks for (Fb.Goal) and the flag gr. Choice says which step it is: one at a mark with the cells, or a plain turn. Mark is the number that the word 34 of the lane has
# behind it, when that is a number of pages: with it Inv of ./lanes_follow_late.bend holds from there on. LEMMA turn.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The choice of the lane and the one of the model
# -----------------------------------------------
def Choice(+gr: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Bool:
  Mk.At(v, F.Cpu.pc(d)) && (gr || Bool.not(Mk.Whole(v, two)))

def link.at(+two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +j: U32, +x: U32, ws: L.Words(two, a, waits, m, v), +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, f: Fp.Fits(Gr.U(Sl.Slice.size(two)), j), +h: {Me.Read(m, 0, j) == Some{x} : Mu()}) -> {Me.Read(v, 0, j) == Some{x} : Mu()}:
  (g, l) = f
  Equal.trans(Mu(), Me.Read(v, 0, j), Me.Read(m, 0, j), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, j), Me.Read(v, 0, j), L.word.is(two, a, waits, m, v, j, ws, e, Ip.in.read(m, j, x, h), Ff.far(j, a, waits, g))), h)

def link(+two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +c: U32, +p: Nat, +x: U32, +e: {U32.add(i, c) == 128 : U32}, +ec: {U32.to_nat(c) == 1n+p : Nat}, +le: Gc.Le(Nat.add(U32.to_nat(c), 64n), 128n), ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, b: Lo.Big(m), h: {Mk.Link(m, two, i) == Some{x} : Mu()}) ->
  {Mk.Link(v, two, i) == Some{x} : Mu()}:
  link.at(two, a, waits, m, v, Fp.At(two, i), x, ws, es, (%Equal.sym(U32, Fp.At(two, i), U32.sub(Gr.U(Sl.Slice.size(two)), c), Fp.at.is(two, i, c, e)) : Fp.Fits(Gr.U(Sl.Slice.size(two)), _); Fp.fits(Gr.U(Sl.Slice.size(two)), c, p, ec, le, Fp.big.size(m, Gr.U(Sl.Slice.size(two)), b, es))), h)

# LEMMA: no cell of the lane is half moved when none of the model is
def whole(+two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +b: Lo.Big(m), +h: Yes(Mk.Whole(m, two))) -> Yes(Mk.Whole(v, two)):
  %Equal.sym(Mu(), Mk.Link(v, two, 96), Some{0}, link(two, a, waits, m, v, 96, 32, 31n, 0, {==}, {==}, {==}, ws, es, b, Fp.nought(Mk.Link(m, two, 96), K.and.l(Mk.Nought(Mk.Link(m, two, 96)), Mk.Nought(Mk.Link(m, two, 97)), h)))) : Yes(Mk.Nought(_) && Mk.Nought(Mk.Link(v, two, 97)))
  %Equal.sym(Mu(), Mk.Link(v, two, 97), Some{0}, link(two, a, waits, m, v, 97, 31, 30n, 0, {==}, {==}, {==}, ws, es, b, Fp.nought(Mk.Link(m, two, 97), K.and.r(Mk.Nought(Mk.Link(m, two, 96)), Mk.Nought(Mk.Link(m, two, 97)), h)))) : Yes(Mk.Nought(Some{0}) && Mk.Nought(_))
  {==}

def or.true(a: Bool) -> Yes(a || True{}):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def half(w: Bool, +g: Bool, +two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +b: Lo.Big(m), +ew: {Mk.Whole(m, two) == w : Bool}, h: Yes(g || Bool.not(Mk.Whole(v, two)))) -> Yes(g || Bool.not(w)):
  match w:
    case False{}:
      or.true(g)
    case True{}:
      (%whole(two, a, waits, m, v, ws, es, b, ew) : Yes(g || Bool.not(_)); h)

def chosen(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +pc: U32, +h1: S.Vars.has(us, Ma.Run(), 1), +hp: S.Vars.has(us, Ma.Pc(), pc), +fl: Yes(Mk.Chosen(us, m, r)), +a: Yes(Mk.At(m, pc))) -> Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})):
  %Equal.sym(Mu(), Me.At(U32, us, 0, 0), Some{1}, h1) : Yes(Mk.Run.mark(_, Mk.Vars.mark(us, m) && Mk.Chosen(us, m, r)))
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Pc(), 0), Some{pc}, hp) : Yes(Mk.Run.mark(Some{1}, Mk.At.of(m, _) && Mk.Chosen(us, m, r)))
  %Equal.sym(Bool, Mk.At(m, pc), True{}, a) : Yes(Mk.Run.mark(Some{1}, _ && Mk.Chosen(us, m, r)))
  %Equal.sym(Bool, Mk.Chosen(us, m, r), True{}, fl) : Yes(Mk.Run.mark(Some{1}, True{} && _))
  {==}

def mark.to(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, e: Fw.Env(two, most, n), rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +h: Yes(Choice(Mk.Flag(r), two, d, v))) -> Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})):
  (+fi, _) = e
  (+f, rd1) = rd
  (+s, rd2) = rd1
  (rd3, _) = rd2
  (_, +h1) = rd3
  +fx = {Fe.fixed.of(Md.Has.host(most), two, n, waits, hs, m, v, s) : L.Fixed(two, n, m, v)}
  +tw = {Fp.two.is(two, us, fi, Fu.from.two(two, us, d, f)) : {Mk.Two.of(us) == two : Nat}}
  +hp = {Bf.pc.of(us, d, K.p2.fst(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two)), K.p2.snd(Gt.Full(us), K.P2(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two))), f))) : S.Vars.has(us, Ma.Pc(), F.Cpu.pc(d))}
  chosen(us, m, r, F.Cpu.pc(d), h1, hp, (%Equal.sym(Nat, Mk.Two.of(us), two, tw) : Yes(Mk.Flag(r) || Bool.not(Mk.Whole(m, _))); half(Mk.Whole(m, two), Mk.Flag(r), two, F.Asked(v), waits, m, v, Fu.words.of(Md.Has.host(most), two, n, waits, hs, m, v, s), Lr.fixed.size(two, n, m, v, fx), Lr.fixed.big(two, n, m, v, fx), {==}, K.and.r(Mk.At(v, F.Cpu.pc(d)), Mk.Flag(r) || Bool.not(Mk.Whole(v, two)), h))),
    Bf.at.same(m, v, F.Cpu.pc(d), Fu.code.of(two, n, m, v, fx), K.and.l(Mk.At(v, F.Cpu.pc(d)), Mk.Flag(r) || Bool.not(Mk.Whole(v, two)), h)))


# a mark of the model is chosen for the lane too
def choice.to(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, e: Fw.Env(two, most, n), rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +h: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r}))) -> Yes(Choice(Mk.Flag(r), two, d, v)):
  (+fi, _) = e
  (+f, rd1) = rd
  (+s, rd2) = rd1
  (rd3, _) = rd2
  (_, +h1) = rd3
  +k = {Tc.mark.of(us, m, r, h1, h) : Yes(Mk.Vars.mark(us, m) && Mk.Chosen(us, m, r))}
  +fx = {Fe.fixed.of(Md.Has.host(most), two, n, waits, hs, m, v, s) : L.Fixed(two, n, m, v)}
  +tw = {Fp.two.is(two, us, fi, Fu.from.two(two, us, d, f)) : {Mk.Two(us) == two : Nat}}
  K.and.i(Mk.At(v, F.Cpu.pc(d)), Mk.Flag(r) || Bool.not(Mk.Whole(v, two)),
    Tc.at.back(us, m, v, F.Cpu.pc(d), Bf.pc.of(us, d, K.p2.fst(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two)), K.p2.snd(Gt.Full(us), K.P2(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two))), f))), Fu.code.of(two, n, m, v, fx), K.and.l(Mk.Vars.mark(us, m), Mk.Chosen(us, m, r), k)),
    Tc.half.if(Mk.Whole(v, two), Mk.Flag(r), two, F.Asked(v), waits, m, v, Fu.words.of(Md.Has.host(most), two, n, waits, hs, m, v, s), Lr.fixed.size(two, n, m, v, fx), Lr.fixed.big(two, n, m, v, fx), {==}, (%tw : Yes(Mk.Flag(r) || Bool.not(Mk.Whole(m, _))); K.and.r(Mk.Vars.mark(us, m), Mk.Chosen(us, m, r), k))))

# a step that is not chosen is no mark in the model either
def mark.not(b: Bool, +c: Bool, +eb: {c == b : Bool}, h: @+e: Yes(c) -> Empty) -> Off(c):
  match b:
    case False{}:
      eb
    case True{}:
      Empty.absurd(Off(c), h(eb))

def off.yes(-c: Bool, +a: Off(c), +b: Yes(c)) -> Empty:
  K.ff(Empty, (%a : {_ == True{} : Bool}; b))

# LEMMA
def mark.off(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +e: Fw.Env(two, most, n), +rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +h: Off(Choice(Mk.Flag(r), two, d, v))) -> Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})):
  mark.not(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r}), Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r}), {==}, +k => off.yes(Choice(Mk.Flag(r), two, d, v), h, choice.to(two, most, n, waits, hs, d, v, us, m, r, e, rd, k)))

# The number behind the first step
# --------------------------------

def Vs(+two: Nat, +d: S.Cpu) -> Tr.Vs():
  S.Cpu.vars(d, Gr.U(two))

def Word.of(x: R.End()) -> U32:
  match x:
    case Some{Me.St{_, +u}}:
      Sv.Spirv.control(u, 34)
    case None{}:
      0

def Mark(b: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> U32:
  match b:
    case True{}:
      Sv.Spirv.control(v, 34)
    case False{}:
      Word.of(R.Run(Ma.Turn(), 0, 0, Vs(two, d), v))

def X(+gr: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> U32:
  Kp.Cap(Fb.Pv(v), Mark(Choice(gr, two, d, v), two, d, v))

def Hand(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Word(16n):
  Fh.Half(Fb.Goal(Vs(two, d), v))

def word.is(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, Vs(two, d), v), Me.St{ws, u})) -> {Word.of(R.Run(Ma.Turn(), 0, 0, Vs(two, d), v)) == Sv.Spirv.control(u, 34) : U32}:
  match h:
    case Tuple{+xs, Tuple{r, _}}:
      %Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, Vs(two, d), v), Some{Me.St{xs, u}}, r) : {Word.of(_) == Sv.Spirv.control(u, 34) : U32}
      {==}

# The first turn
# --------------

def size.u(+us: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +run: Fb.Turned(us, v, ws, u), h: F.Paged.at(True{}, v)) -> F.Pages(u, 1, Fb.Pv(v)):
  (h1, _) = h
  (+p, +a) = h1
  %Equal.sym(U32, Fb.Pv(v), p, Fb.pv(v, p, a)) : F.Pages(u, 1, _)
  Lr.pages.move(v, u, 1, p, a, Kp.run.size(us, v, ws, u, run, 1))

def inv(host: Bool, +gr: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +d: S.Cpu, +us: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +f: Tr.From(two, us, d), +nb: Off(Choice(gr, two, d, v)), +run: Fb.Turned(us, v, ws, u), pg: F.Paged.at(host, v), +s: L.Sim(host, two, n, False{}, hs, m2, u)) -> Lt.Inv(host, Fb.Pv(v), X(gr, two, d, v), False{}, m2, u):
  match host pg s:
    case False{} _ _:
      Unit{}
    case True{} pg +s:
      +e = {word.is(two, d, v, ws, u, Tr.turn.all(us, Vs(two, d), v, Me.St{ws, u}, Fb.agree(two, us, Vs(two, d), d, f, Tr.from.start(two, d)), Fb.full.of(two, us, d, f), Fb.full.of(two, Vs(two, d), d, Tr.from.start(two, d)), run)) : {Word.of(R.Run(Ma.Turn(), 0, 0, Vs(two, d), v)) == Sv.Spirv.control(u, 34) : U32}}
      %Equal.sym(Bool, Choice(gr, two, d, v), False{}, nb) : Kp.Keeps(Fb.Pv(v), Kp.Cap(Fb.Pv(v), Mark(_, two, d, v)), False{}, m2, u)
      %Equal.sym(U32, Word.of(R.Run(Ma.Turn(), 0, 0, Vs(two, d), v)), Sv.Spirv.control(u, 34), e) : Kp.Keeps(Fb.Pv(v), Kp.Cap(Fb.Pv(v), _), False{}, m2, u)
      Kp.first(Fb.Pv(v), m2, u, Lr.fixed.big(two, n, m2, u, Fe.fixed.of(True{}, two, n, False{}, hs, m2, u, s)), size.u(us, v, ws, u, run, pg), Lt.sim.pages(two, n, hs, m2, u, s))

def out(+host: Bool, +gr: Bool, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +d: S.Cpu, +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +f: Tr.From(two, us, d), +nb: Off(Choice(gr, two, d, v)), +pg: F.Paged.at(host, v), o: Fo.Out(host, two, most, n, hs, us, z, v, ws, m2)) -> Lt.Out(host, two, most, n, hs, us, z, v, ws, m2, Fb.Pv(v), X(gr, two, d, v)):
  (+z0, o1) = o
  (+u, o2) = o1
  (+run, o3) = o2
  (+t, o4) = o3
  (+s, +g) = o4
  (z0, (u, (run, (t, (s, (g, inv(host, gr, two, n, hs, d, us, v, ws, m2, u, f, nb, run, pg, s)))))))

def near(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +us: Tr.Vs(), +m: Mm.Buffers, +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +r: Md.Rest, +er: {Su.Turn.sees(us, m, Fo.Round(Vs(two, d), v, Nil{}, Nil{}, xs, x, qs), most) == Su.Turn.sees(us, m, r, most) : Mm.Buffers}, +pl: Off(Md.Plain(most)), +f: Tr.From(two, us, d), +v0: S.Control.is(v, 0, 0), +nb: Off(Choice(gr, two, d, v)), +pg: F.Paged.at(Md.Has.host(most), v),
  np: K.P2(Fn.Near(two, n, waits, hs, m, v), F.Pages.like(Md.Has.host(most), m, v)), +ws: Tr.Vs(), +m2: Mm.Buffers, +ru: Fo.Rule(two, most, waits, us, Su.Turn.sees(us, m, r, most), ws, m2), +fit: Yes(Su.Turn.told(us, m, Su.Turn.sees(us, m, r, most), most))) -> Lt.Out(Md.Has.host(most), two, most, n, hs, us, Su.Turn.sees(us, m, r, most), v, ws, m2, Fb.Pv(v), X(gr, two, d, v)):
  (+bn, +pk) = np
  out(Md.Has.host(most), gr, two, most, n, hs, d, us, Su.Turn.sees(us, m, r, most), v, ws, m2, f, nb, pg, Fo.host(two, most, n, waits, hs, Vs(two, d), us, d, Tr.from.start(two, d), f, m, Su.Turn.sees(us, m, r, most), v, ws, m2, Nil{}, Nil{}, xs, x, qs, pl, er, bn, v0, pk, ru, fit))
