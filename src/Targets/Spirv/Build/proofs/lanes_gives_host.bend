# What is said beside the tasks when another lane wrote its own words
# ===================================================================
#
# The rest of Open.far and of After.open of ./lanes_lane.bend after the turn of the lane 1 + k: what the host is asked, what it put there, the program, the sizes, and the words that the measure of ./lanes_went.bend reads. All of it follows from the
# zones that the lane keeps to. rs: the words of records that it wrote, ls: its links.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boots.bend as Bo
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_host.bend as Qh
import ./lanes_rest.bend as Re
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_view.bend as V
import ./lanes_rests_first.bend as F
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S
import ./lanes_still_loaded.bend as Ld

def Mu() -> Data:
  Maybe<&2, U32>

def Zn(+g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Sa.Keeps(Re.Zones(g, 1n+k, cs, rs, ls, Nil{}), u, w)

def Kp(+g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Re.Links.fine(ls), Zn(g, k, rs, ls, cs, u, w)))

# The words
# ---------

def raw(+p: Nat, +g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hp: Gc.Le(1n+p, 64n), h: Kp(g, k, rs, ls, cs, u, w)) -> {Me.Read(u, 0, Gr.U(p)) == Me.Read(w, 0, Gr.U(p)) : Mu()}:
  match h:
    case Tuple{+ro, Tuple{+lf, +z}}:
      Qu.word(g, 1n+k, rs, ls, Nil{}, cs, u, w, p, lf, ro, {==}, Qh.small(N.Prog.two(g), p, hp), z)

def lin(+i: Nat, +g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hi: Gc.Le(1n+i, 128n), h: Kp(g, k, rs, ls, cs, u, w)) -> Lo.Link.same(N.Prog.two(g), u, w, Gr.U(i)):
  match h:
    case Tuple{+ro, Tuple{+lf, +z}}:
      Qu.link(g, 1n+k, rs, ls, Nil{}, cs, u, w, i, lf, ro, {==}, hi, z)

def raw2(+p: Nat, +g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hp: Gc.Le(1n+p, 64n), h: Kp(g, k, rs, ls, cs, u, w)) -> Qh.Raw(u, w, Gr.U(p)):
  Equal.sym(Mu(), Me.Read(u, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), raw(p, g, k, rs, ls, cs, u, w, hp, h))

def lin2(+i: Nat, +g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hi: Gc.Le(1n+i, 128n), h: Kp(g, k, rs, ls, cs, u, w)) -> Qh.Lin(N.Prog.two(g), u, w, Gr.U(i)):
  Equal.sym(Mu(), S.Link(u, N.Prog.two(g), Gr.U(i)), S.Link(w, N.Prog.two(g), Gr.U(i)), lin(i, g, k, rs, ls, cs, u, w, hi, h))

def size(+b: U32, +g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +kn: {Sc.Buffer.is_known(b) == True{} : Bool}, h: Kp(g, k, rs, ls, cs, u, w)) -> {W.Size(u, b) == W.Size(w, b) : Mu()}:
  match h:
    case Tuple{_, Tuple{_, +z}}:
      Qu.sizes(Re.Zones(g, 1n+k, cs, rs, ls, Nil{}), u, w, b, z, kn)

def size2(+b: U32, +g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +kn: {Sc.Buffer.is_known(b) == True{} : Bool}, h: Kp(g, k, rs, ls, cs, u, w)) -> {W.Size(w, b) == W.Size(u, b) : Mu()}:
  Equal.sym(Mu(), W.Size(u, b), W.Size(w, b), size(b, g, k, rs, ls, cs, u, w, kn, h))

def code(+g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Kp(g, k, rs, ls, cs, u, w)) -> Sc.Buffer.same(w, u, 3):
  match h:
    case Tuple{_, Tuple{_, +z}}:
      V.program(g, 1n+k, rs, ls, Nil{}, cs, u, w, z)

# LEMMA
def sizes(+g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Kp(g, k, rs, ls, cs, u, w)) -> Bo.Sizes(u, w):
  (size2(0, g, k, rs, ls, cs, u, w, {==}, h), (size2(1, g, k, rs, ls, cs, u, w, {==}, h), (size2(2, g, k, rs, ls, cs, u, w, {==}, h), size2(3, g, k, rs, ls, cs, u, w, {==}, h))))

# LEMMA
def quiet(+g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Kp(g, k, rs, ls, cs, u, w)) -> Lo.Quiet(N.Prog.two(g), u, w):
  ((lin(49n, g, k, rs, ls, cs, u, w, {==}, h), (lin(U32.to_nat(G.At.class()), g, k, rs, ls, cs, u, w, {==}, h), (lin(U32.to_nat(G.At.less()), g, k, rs, ls, cs, u, w, {==}, h), (lin(U32.to_nat(G.At.last()), g, k, rs, ls, cs, u, w, {==}, h), (lin(U32.to_nat(G.At.short()), g, k, rs, ls, cs, u, w, {==}, h), lin(U32.to_nat(G.At.idle()), g, k, rs, ls, cs, u, w, {==}, h)))))),
    (raw(U32.to_nat(G.Pages.all()), g, k, rs, ls, cs, u, w, {==}, h), (size(1, g, k, rs, ls, cs, u, w, {==}, h), size(2, g, k, rs, ls, cs, u, w, {==}, h))))

# LEMMA
def ground(+g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Kp(g, k, rs, ls, cs, u, w)) -> Lo.Link.same(N.Prog.two(g), u, w, G.At.ground()):
  lin(U32.to_nat(G.At.ground()), g, k, rs, ls, cs, u, w, {==}, h)

# What the host is asked
# ----------------------

# LEMMA
def question(+g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Kp(g, k, rs, ls, cs, u, w), q: N.Question.now(u, N.Prog.two(g))) -> N.Question.now(w, N.Prog.two(g)):
  Qh.now(N.Prog.two(g), u, w, size2(1, g, k, rs, ls, cs, u, w, {==}, h), ((raw2(0n, g, k, rs, ls, cs, u, w, {==}, h), (raw2(3n, g, k, rs, ls, cs, u, w, {==}, h), raw2(34n, g, k, rs, ls, cs, u, w, {==}, h))),
    (lin2(U32.to_nat(G.At.asks()), g, k, rs, ls, cs, u, w, {==}, h), (lin2(U32.to_nat(G.At.short()), g, k, rs, ls, cs, u, w, {==}, h), lin2(U32.to_nat(G.At.mode()), g, k, rs, ls, cs, u, w, {==}, h)))), raw2(5n, g, k, rs, ls, cs, u, w, {==}, h), lin2(20n, g, k, rs, ls, cs, u, w, {==}, h), q)

# LEMMA
def asks(-p: Data, +a: S.All, +g: N.Prog, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Kp(g, k, rs, ls, cs, u, w), q: N.Asks.fit(p, N.Prog.two(g), a, u)) -> N.Asks.fit(p, N.Prog.two(g), a, w):
  match q:
    case Inl{x}:
      Inl{Qh.goes(p, u, w, raw2(0n, g, k, rs, ls, cs, u, w, {==}, h), x)}
    case Inr{Tuple{+x, Tuple{+m, Tuple{+lm, +y}}}}:
      Inr{(x, (m, (Equal.trans(Mu(), S.Link(w, N.Prog.two(g), G.At.mode()), S.Link(u, N.Prog.two(g), G.At.mode()), Some{m}, lin2(U32.to_nat(G.At.mode()), g, k, rs, ls, cs, u, w, {==}, h), lm), y)))}

# LEMMA
def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Kp(g, k, rs, ls, cs, u, w), x: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> N.Loaded(N.Turn{g, q, s, r, e, wd}, w):
  match g h x:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +h Tuple{a, Tuple{c, Tuple{d, Tuple{t, o}}}}:
      +g1 = {N.Prog{bs, n, y, top, two, ms} : N.Prog}
      +e3 = {code(g1, k, rs, ls, cs, u, w, h) : Sc.Buffer.same(w, u, 3)}
      (a, (Ld.program(q, bs, n, y, top, two, ms, u, w, e3, c), (Qh.counted(u, w, raw2(34n, g1, k, rs, ls, cs, u, w, {==}, h), size2(1, g1, k, rs, ls, cs, u, w, {==}, h), d), (Ld.table(n, u, w, e3, t), o))))

# What the host gives
# -------------------

def whole(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {W.Size(w, b) == W.Size(u, b) : Mu()}, h: M.Whole(u, b)) -> M.Whole(w, b):
  match h:
    case Tuple{+n, Tuple{+a, +p}}:
      (n, (Equal.trans(Mu(), W.Size(w, b), W.Size(u, b), Some{n}, e, a), p))

def turns(+two: Nat, +kk: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +m: Qh.Raw(u, w, 2), h: Hp.Ex(U32, t => Gc.And(S.Control.is(u, 2, t), Gc.Le(M.Passes(t, two), kk)))) -> Hp.Ex(U32, t => Gc.And(S.Control.is(w, 2, t), Gc.Le(M.Passes(t, two), kk))):
  match h:
    case Tuple{+t, Tuple{+a, +b}}:
      (t, (Qh.raw(u, w, 2, t, m, a), b))

# LEMMA
def fits(d: M.Disp, +g: N.Prog, +wd: Nat, +k: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +z: Kp(g, k, rs, ls, cs, u, w), h: M.Fits(d, N.Prog.two(g), wd, u)) -> M.Fits(d, N.Prog.two(g), wd, w):
  match d h:
    case M.Disp{+n, +sz, +kk} Tuple{+a, Tuple{+b, Tuple{Tuple{+c, +c2}, Tuple{+f, Tuple{+r, Tuple{+t, Tuple{+w1, +w2}}}}}}}:
      +two = N.Prog.two(g)
      (a, (b, ((Equal.trans(Mu(), W.Size(w, 0), W.Size(u, 0), Some{sz}, size2(0, g, k, rs, ls, cs, u, w, {==}, z), c), c2), (f, (Equal.trans(Mu(), Me.Read(w, 3, 4), Me.Read(u, 3, 4), Some{Gr.U(two)}, F.read(u, w, 3, 4, code(g, k, rs, ls, cs, u, w, z)), r),
        (turns(two, kk, u, w, raw2(2n, g, k, rs, ls, cs, u, w, {==}, z), t), (whole(u, w, 1, size2(1, g, k, rs, ls, cs, u, w, {==}, z), w1), whole(u, w, 2, size2(2, g, k, rs, ls, cs, u, w, {==}, z), w2))))))))
