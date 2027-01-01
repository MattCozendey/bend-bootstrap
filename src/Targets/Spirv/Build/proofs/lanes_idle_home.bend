import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ./lanes_idle_save.bend as Iv
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as La
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rests_first.bend as F
import ./lanes_state.bend as S
import ./lanes_rest.bend as Re
import ./lanes_joins_keeps.bend as Jk

# What an idle lane knows stays when it writes its six words
# ==========================================================
#
# bs, us: the memory before and after Kept.code. What the host put there is the same (LEMMA fits), and so is a word of the lane that is none of the six (LEMMAs link, echoed).

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def keep(+g: N.Prog, +k: Nat, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +h: Kb.Saves(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, us)) -> F.Keep(g, k, cl, bs, us):
  (bs, (bs, ((Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Inl{{==}}))), ((Nil{}, ({==}, Unit{})), Iv.kept(1n+k, N.Prog.two(g), Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), vs, bs, v, ws, us, hl, ro, Jk.step(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), h)))))

# LEMMA
def fits(+d: M.Disp, +wd: Nat, +g: N.Prog, +k: Nat, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +h: Kb.Saves(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, us), f: M.Fits(d, N.Prog.two(g), wd, bs)) -> M.Fits(d, N.Prog.two(g), wd, us):
  +kp = {keep(g, k, cl, vs, bs, v, ws, us, hl, ro, h) : F.Keep(g, k, cl, bs, us)}
  +sh = {Kb.shared(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, us, h) : Sc.Shared.same(us, bs)}
  F.fits(d, N.Prog.two(g), wd, bs, us, F.sim(g, k, cl, bs, us, ro, sh, kp), F.size(g, k, cl, bs, us, ro, kp), sh, f)

def same.view(+two: Nat, +l: Nat, +bs: Mm.Buffers, +a: Mm.Buffers, +b: Mm.Buffers, +i: Nat, +x: U32, +sm: Sw.Small(two), +hi: Gc.Le(1n+i, 128n), +va: S.View.of(bs, l, two, a), +vb: S.View.of(bs, l, two, b), h: S.Link.is(a, two, Gr.U(i), x)) -> S.Link.is(b, two, Gr.U(i), x):
  +f = Ln.fits(two, sm)
  Sw.slot.link(bs, l, two, b, i, x, f, hi, vb, Sw.link.slot(bs, l, two, a, i, x, f, va, h))

# LEMMA. i: none of the six
def link(+two: Nat, +k: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +i: Nat, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +h: Kb.Saves(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, us), +hi: Gc.Le(1n+i, 128n), +fr: Kb.Free(Gr.U(i)), l: N.Lane.link(bs, two, 1n+k, Gr.U(i), x)) -> N.Lane.link(us, two, 1n+k, Gr.U(i), x):
  match l:
    case Tuple{+a, Tuple{+va, +e}}:
      +j = Kb.At(two, Gr.U(i))
      (Iv.Us(two, vs, v), (K.p2.fst(S.View.of(us, 1n+k, two, Iv.Us(two, vs, v)), Sc.Kept(Ln.Start(1n+k, two), Sl.Slice.size(two), bs, us, 0), Kb.end(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, us, 0, h)),
        Equal.trans(Mu(), Me.Read(Iv.Us(two, vs, v), 0, j), Me.Read(v, 0, j), Some{x}, St.kept(Kb.Six(two, vs), v, 0, j, Kb.there(two, vs, v, Kb.room(bs, two, 1n+k, v, sm, vw)), Kb.free.not(two, vs, Gr.U(i), fr)), same.view(two, 1n+k, bs, a, v, i, x, sm, hi, va, vw, e))))

def Free104() -> Kb.Free(104):
  ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

# LEMMA. The state before the pass is St{vs, bs}
def echoed(+h: La.Here, +k: Nat, +two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +sa: Kb.Saves(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, us), e: Gc.Alt(N.Lane.link(bs, two, 1n+k, 104, 0), Hp.Ex(Nat, id => N.Lane.link(bs, two, 1n+k, 104, U32.add(S.Bytes(id), U32.shln(U32.add(2, N.Other(La.Turn.r(La.Here.t(h)))), 2n)))))) -> Gc.Alt(N.Lane.link(us, two, 1n+k, 104, 0), Hp.Ex(Nat, id => N.Lane.link(us, two, 1n+k, 104, U32.add(S.Bytes(id), U32.shln(U32.add(2, N.Other(La.Turn.r(La.Here.t(h)))), 2n))))):
  match e:
    case Inl{+a}:
      Inl{link(two, k, vs, bs, v, ws, us, 104n, 0, sm, vw, sa, {==}, Free104(), a)}
    case Inr{Tuple{+id, +a}}:
      Inr{(id, link(two, k, vs, bs, v, ws, us, 104n, U32.add(S.Bytes(id), U32.shln(U32.add(2, N.Other(La.Turn.r(La.Here.t(h)))), 2n)), sm, vw, sa, {==}, Free104(), a))}
