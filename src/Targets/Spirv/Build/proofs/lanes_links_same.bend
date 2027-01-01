# What stays when a lane writes base or many
# ==========================================
#
# Between the memories u and w the lane l wrote the link base or many, and its slice is else the same (Write of ./lanes_links_open.bend).
#
#   sizes, fits    LEMMAS: no buffer is longer or shorter, and the dispatch fits
#   same           LEMMA: what counts of the first lane, but short
#   asks           LEMMA: short stays, or the first lane wrote 1 in place of 0
#   grown          LEMMA: Grown of ./lanes_grown.bend goes from u to w

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_boots.bend as Bo
import ./lanes_gives_host.bend as Gh
import ./lanes_grown.bend as Gw
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_view.bend as V
import ./lanes_rests_first.bend as F
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S
import ./lanes_links_lens.bend as Le
import ./lanes_links_open.bend as Op
import ./lanes_links_rest.bend as Rs
import ./lanes_links_rise.bend as Ri
import ./lanes_links_sim.bend as R
import ./lanes_links_slice.bend as Is
import ./lanes_links_start.bend as Sr
import ./lanes_links_tasks.bend as Tt
import ./lanes_went.bend as We
import ./lanes_went_still.bend as Sl

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Ws(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Le.Wrote(g, l, cs, li, u, w), Tt.Moved(N.Prog.two(g), l, u, w))

# The buffers
# -----------

def size(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +kn: {Sc.Buffer.is_known(b) == True{} : Bool}, k: Le.Wrote(g, l, cs, li, u, w)) -> {W.Size(w, b) == W.Size(u, b) : Mu()}:
  (_, (z, _)) = k
  Equal.sym(Mu(), W.Size(u, b), W.Size(w, b), Qu.sizes(Is.Zones(g, l, cs, li), u, w, b, z, kn))

# LEMMA
def sizes(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Le.Wrote(g, l, cs, li, u, w)) -> Bo.Sizes(u, w):
  (size(g, l, cs, li, u, w, 0, {==}, k), (size(g, l, cs, li, u, w, 1, {==}, k), (size(g, l, cs, li, u, w, 2, {==}, k), size(g, l, cs, li, u, w, 3, {==}, k))))

def code(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, k: Le.Wrote(g, l, cs, li, u, w)) -> Sc.Buffer.same(w, u, 3):
  (_, (z, _)) = k
  V.program(g, l, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, z)

def buffer(+b: U32, +u: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +w: Mm.Buffers, e1: Sc.Buffer.same(v, u, b), e2: Sc.Buffer.same(x, v, b), e3: Sc.Buffer.same(x, w, b)) -> Sc.Buffer.same(u, w, b):
  K.trans3(Mb(), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), Mm.Buffers.at(x, b), Mm.Buffers.at(w, b), Equal.sym(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), e1), Equal.sym(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), e2), e3)

def shared(+u: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +w: Mm.Buffers, a: Sc.Shared.same(v, u), b: Sc.Shared.same(x, v), c: Sc.Shared.same(x, w)) -> Sc.Shared.same(u, w):
  match a b c:
    case Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}} Tuple{c1, Tuple{c2, c3}}:
      (buffer(1, u, v, x, w, a1, b1, c1), (buffer(2, u, v, x, w, a2, b2, c2), buffer(3, u, v, x, w, a3, b3, c3)))

def moved(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, h: Tt.Moved(two, l, u, w)) -> Sc.Shared.same(u, w):
  match h:
    case Tuple{+v, Tuple{+x, Tuple{Tuple{Tuple{_, Tuple{_, a}}, Tuple{_, Tuple{_, c}}}, s}}}:
      shared(u, v, x, w, a, R.shared(two, v, x, s), c)

# The words
# ---------

# a word of control of the first lane
def raw(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 64n), +k: Ws(g, l, cs, li, u, w)) -> {Me.Read(u, 0, Gr.U(p)) == Me.Read(w, 0, Gr.U(p)) : Mu()}:
  match l k:
    case 0n Tuple{_, m}:
      Equal.sym(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), Sr.first(N.Prog.two(g), u, w, p, K.le.trans(1n+p, 64n, 66n, hp, {==}), m))
    case 1n++i Tuple{Tuple{Tuple{_, +ro}, Tuple{+z, _}}, _}:
      Qu.word(g, 1n+i, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, p, Rs.fine(li), ro, {==}, Is.small(N.Prog.two(g), p, K.le.trans(1n+p, 64n, 66n, hp, {==})), z)

# a link of the first lane, but base and many
def link(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +nl: {R.Is.link(q) == False{} : Bool}, +k: Ws(g, l, cs, li, u, w)) -> Sl.Keeps(N.Prog.two(g), u, w, Gr.U(q)):
  match l k:
    case 0n Tuple{_, m}:
      Equal.sym(Mu(), S.Link(w, N.Prog.two(g), Gr.U(q)), S.Link(u, N.Prog.two(g), Gr.U(q)), Sr.link(N.Prog.two(g), u, w, q, hq, nl, m))
    case 1n++i Tuple{Tuple{Tuple{_, +ro}, Tuple{+z, _}}, _}:
      Qu.link(g, 1n+i, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, q, Rs.fine(li), ro, {==}, hq, z)

def words.of(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Ws(g, l, cs, li, u, w)) -> {Me.Read(u, 0, G.Pages.all()) == Me.Read(w, 0, G.Pages.all()) : Mu()}:
  raw(l, g, cs, li, u, w, 34n, {==}, k)

def links.one(+l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Ws(g, l, cs, li, u, w)) -> Gc.And(Sl.Keeps(N.Prog.two(g), u, w, G.At.mode()), Gc.And(Sl.Keeps(N.Prog.two(g), u, w, G.At.class()), Sl.Keeps(N.Prog.two(g), u, w, G.At.less()))):
  (link(l, g, cs, li, u, w, 49n, {==}, {==}, k), (link(l, g, cs, li, u, w, 100n, {==}, {==}, k), link(l, g, cs, li, u, w, 57n, {==}, {==}, k)))

def links.two(+l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Ws(g, l, cs, li, u, w)) -> Gc.And(Sl.Keeps(N.Prog.two(g), u, w, G.At.last()), Gc.And(Sl.Keeps(N.Prog.two(g), u, w, G.At.idle()), Sl.Keeps(N.Prog.two(g), u, w, G.At.ground()))):
  (link(l, g, cs, li, u, w, 127n, {==}, {==}, k), (link(l, g, cs, li, u, w, 121n, {==}, {==}, k), link(l, g, cs, li, u, w, 124n, {==}, {==}, k)))

def same.of(+l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Ws(g, l, cs, li, u, w), s: Sc.Shared.same(u, w)) -> Sl.Same(N.Prog.two(g), u, w):
  match s:
    case Tuple{s1, Tuple{s2, _}}:
      ((s1, (s2, words.of(l, g, cs, li, u, w, k))), (links.one(l, g, cs, li, u, w, k), links.two(l, g, cs, li, u, w, k)))

def second(-a: Data, -b: Data, h: Gc.And(a, b)) -> b:
  match h:
    case Tuple{_, y}:
      y

def prior(-a: Data, -b: Data, h: Gc.And(a, b)) -> a:
  match h:
    case Tuple{x, _}:
      x

# LEMMA
def same(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Ws(g, l, cs, li, u, w)) -> Sl.Same(N.Prog.two(g), u, w):
  same.of(l, g, cs, li, u, w, k, moved(N.Prog.two(g), l, u, w, second(Le.Wrote(g, l, cs, li, u, w), Tt.Moved(N.Prog.two(g), l, u, w), k)))

# LEMMA
def fits(d: M.Disp, +g: N.Prog, +wd: Nat, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Ws(g, l, cs, li, u, w), +z: Le.Wrote(g, l, cs, li, u, w), h: M.Fits(d, N.Prog.two(g), wd, u)) -> M.Fits(d, N.Prog.two(g), wd, w):
  match d h:
    case M.Disp{+n, +sz, +kk} Tuple{+a, Tuple{+b, Tuple{Tuple{+c, +c2}, Tuple{+f, Tuple{+r, Tuple{+t, Tuple{+w1, +w2}}}}}}}:
      +two = N.Prog.two(g)
      (a, (b, ((Equal.trans(Mu(), W.Size(w, 0), W.Size(u, 0), Some{sz}, size(g, l, cs, li, u, w, 0, {==}, z), c), c2), (f, (Equal.trans(Mu(), Me.Read(w, 3, 4), Me.Read(u, 3, 4), Some{Gr.U(two)}, F.read(u, w, 3, 4, code(g, l, cs, li, u, w, z)), r),
        (Gh.turns(two, kk, u, w, Equal.sym(Mu(), Me.Read(u, 0, 2), Me.Read(w, 0, 2), raw(l, g, cs, li, u, w, 2n, {==}, k)), t), (Gh.whole(u, w, 1, size(g, l, cs, li, u, w, 1, {==}, z), w1), Gh.whole(u, w, 2, size(g, l, cs, li, u, w, 2, {==}, z), w2))))))))
