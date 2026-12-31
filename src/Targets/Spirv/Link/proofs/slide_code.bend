# A turn of Slide.bulk is some rounds of Slide.code
# =================================================
#
# Slide.turn (Machine/proofs/bulk_slide.bend) and Slide.means together, with the step of Compiler/Runtime/proofs/lane_slide.bend. Slides, which
# slides.of (lane_down.bend) gives for each right heap, says too that no word stops the code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_slide.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Si
import ../../../../Compiler/Runtime/proofs/lane_slide.bend as Ls
import ../../../../Compiler/Runtime/proofs/lane_down.bend as Ld
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./slide_spec.bend as Ss
import ./slide_means.bend as Sm

def Ws() -> Data:
  List<&2, Nt.Wd>

# no word stops the code
# ----------------------

def ask(+x: Nat, +to: Nat, +top: Nat, +w: Nt.Wd, h: Ls.Slides.word(x, to, top, w)) -> Sigma<&2, &2, Bool, b => {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}>:
  match h:
    case Inl{((no, _), _)}:
      (False{}, no)
    case Inr{(+t, (+d, (+a, (+o, (e, _)))))}:
      (True{}, (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))

def asks(n: Nat, +x: Nat, +to: Nat, +top: Nat, +ws: Ws(), +i: Nat, h: Ls.Slides(n, x, to, top, ws, i)) -> Ss.Asks(n, ws, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{w, rest}:
      (ask(x, to, top, Nt.Mem.get(ws, i), w), asks(p, x, to, top, ws, 1n+i, rest))

# the words from at to top hold the trees zs, as those of a right heap do (Hp.Live): the premise of Slide.means holds for them
def asks.heap(+zs: Sp.Tree, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +ws: Ws(), +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +four: Sp.Le(4n, lo), +la: Sp.Le(lo, at), +fit: Sp.Spots.fit(ns, at, top), +fr: Si.Spots.far(rest, lo, top, lo, top), +hz: Sp.Holds.list(zs, ws, ns, rest, at)) ->
  Ss.Asks(Sp.Tree.count(zs), ws, at):
  asks(Sp.Tree.count(zs), x, at, top, ws, at, Ld.slides.of(zs, x, lo, at, top, ws, ns, rest, four, la, fit, fr, hz))

# Rounds
# ------

# d rounds of the code, of the c that are left
def rounds(d: Nat, c: Nat, +q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: Ws(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Ls.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), +sum: {Nat.add(c, i) == top : Nat}, +le: Sp.Le(d, c), +h: Ls.Slides(c, x, to, top, m, i)) ->
  {Sl.Slide(Nat.add(d, q), i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
    Sl.Slide(q, Nat.add(d, i), Nat.add(d, j), Ss.Down(d, x, to, top, m, i, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  match d c:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.ff({Sl.Slide(1n+Nat.add(p, q), i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
        Sl.Slide(q, 1n+Nat.add(p, i), 1n+Nat.add(p, j), Ss.Down(1n+p, x, to, top, m, i, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}, le)
    case 1n+(+p) 1n+(+c1):
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +w = Nt.Mem.get(m, i)
      +m2 = Nt.Wds.set(m, j, Ls.Shift.word(x, to, top, w))
      +hw = L.fst(Ls.Slides.word(x, to, top, w), Ls.Slides(c1, x, to, top, m, 1n+i), h)
      +ht = L.snd(Ls.Slides.word(x, to, top, w), Ls.Slides(c1, x, to, top, m, 1n+i), h)
      +lt = {(%sum : Sp.Le(1n+i, _); L.le.up(c1, i)) : Sp.Le(1n+i, top)}
      +last = Ss.Down(p, x, to, top, m2, 1n+i, 1n+j)
      Equal.trans(Nt.Res, Sl.Slide(1n+Nat.add(p, q), i, j, m, r, g, fs), Sl.Slide(Nat.add(p, q), 1n+i, 1n+j, m2, r, g, fs), Sl.Slide(q, 1n+Nat.add(p, i), 1n+Nat.add(p, j), last, r, g, fs),
        Ls.slide.step(Nat.add(p, q), x, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, cap, two, lt, te, ji, dx, xt, tt, to2, hw),
        (%K.add.succ(p, i) : {Sl.Slide(Nat.add(p, q), 1n+i, 1n+j, m2, r, g, fs) == Sl.Slide(q, _, 1n+Nat.add(p, j), last, r, g, fs) : Nt.Res};
          %K.add.succ(p, j) : {Sl.Slide(Nat.add(p, q), 1n+i, 1n+j, m2, r, g, fs) == Sl.Slide(q, Nat.add(p, 1n+i), _, last, r, g, fs) : Nt.Res};
          rounds(p, c1, q, x, 1n+i, 1n+j, m2, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, cap, K.le.succ(2n, j, two), te, ji, dx, xt, tt, to2, Equal.trans(Nat, Nat.add(c1, 1n+i), 1n+Nat.add(c1, i), top, K.add.succ(c1, i), sum), le,
            Ls.slides.words(c1, x, to, top, m, m2, 1n+i, M.words.high(c1, m, j, Ls.Shift.word(x, to, top, w), 1n+i, ji), ht))))

# A turn
# ------

# what the shader does from the halves m, when the code is at the words ws: d of the c rounds that are left
def Turned(+n: Re.Nums, +d: Nat, +ws: Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +vs: List<&2, U32>, +fp: U32, +pc: U32, +next: U32) -> Type:
  Sigma<&1, &1, Mm.Buffers, +s => B.Both(Ss.Cells(n, Ss.Down(d, Nat.sub(i, j), to, top, ws, i, j), s), B.Both(Ss.Else(m, s, j, d),
    @+m2: Mm.Buffers -> @locals: {B.Slide.locals(s, fp, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j))) == Some{m2} : Maybe<&2, Mm.Buffers>} ->
      Sigma<&2, &2, List<&2, U32>, +vs2 => K.P2({R.Run(Gr.Slide.bulk(), 0, 0, vs, m) == Some{Me.St{vs2, m2}} : R.End()},
        K.P2({B.Slide.rest(vs2) == B.Slide.rest(vs) : List<&2, U32>}, B.V(vs2, Ma.Next(), Bool.pick(U32, U32.is_lt(Cd.Low8(Nat.add(d, i)), Cd.Low8(top)), pc, next))))>))>

def turned(+n: Re.Nums, +d: Nat, +ws: Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +vs: List<&2, U32>, +fp: U32, +pc: U32, +next: U32,
  +free: {Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, +has: B.Slide.has(m, fp, Cd.Low8(i), Cd.Low8(j), Cd.Low8(to), Cd.Low8(top)),
  +vars: K.P2(B.V(vs, Ma.Fp(), fp), K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Next(), next))), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool},
  h: Sm.End(n, 8n, d, ws, m, i, j, to, top)) -> Turned(n, d, ws, m, i, j, to, top, vs, fp, pc, next):
  (+s, h1) = h
  (+steps, h2) = h1
  (cells, els) = h2
  (s, (cells, (els, +m2 => locals => Bs.slide.turn()(vs, m, m2, s, fp, pc, next, Cd.Low8(i), Cd.Low8(j), Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j)), Cd.Low8(to), Cd.Low8(top), free, has, vars, size, steps, locals))))

# One turn of Slide.bulk takes the halves of the cells where min(8, c) rounds of Slide.code take the words, c the words from i to the end of
# the old space; and the code goes on from there, with the locals that the turn leaves
def turn(+n: Re.Nums, +c: Nat, +q: Nat, +ws: Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +vs: List<&2, U32>, +fp: U32, +pc: U32, +nx: U32, +cells: Ss.Cells(n, ws, m), +room: Ss.Room(m, q, top, ws),
  +sum: {Nat.add(c, i) == top : Nat}, +ji: Li.Le(j, i), +most: Li.Le(Nat.sub(i, j), to), +low: Li.Le(to, top), +h: Ls.Slides(c, Nat.sub(i, j), to, top, ws, i),
  +free: {Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, +has: B.Slide.has(m, fp, Cd.Low8(i), Cd.Low8(j), Cd.Low8(to), Cd.Low8(top)),
  +vars: K.P2(B.V(vs, Ma.Fp(), fp), K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Next(), nx))), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool},
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Ls.Slide.fun()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j), +te: Sp.Le(top, end), +tt: Sp.Le(to, end)) ->
  B.Both(Turned(n, Nat.min(8n, c), ws, m, i, j, to, top, vs, fp, pc, nx),
    @+k: Nat -> {Sl.Slide(Nat.add(Nat.min(8n, c), k), i, j, ws, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
      Sl.Slide(k, Nat.add(Nat.min(8n, c), i), Nat.add(Nat.min(8n, c), j), Ss.Down(Nat.min(8n, c), Nat.sub(i, j), to, top, ws, i, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}):
  (turned(n, Nat.min(8n, c), ws, m, i, j, to, top, vs, fp, pc, nx, free, has, vars, size,
      Sm.means()(n, 8n, c, q, ws, m, i, j, to, top, cells, room, sum, ji, most, low, asks(c, Nat.sub(i, j), to, top, ws, i, h))),
    +k => rounds(Nat.min(8n, c), c, k, Nat.sub(i, j), i, j, ws, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, cap, two, te, ji, {==}, most, tt, low, sum, Mx.min.r(8n, c), h))
