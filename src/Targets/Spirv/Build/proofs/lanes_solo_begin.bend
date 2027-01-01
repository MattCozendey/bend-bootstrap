# The first lane at its call, and the way from there
# ==================================================
#
# Stand of ./lanes_solo_call.bend says of a lane of the first module, which has no one beside it, at which call it was and that it walked since then. Road.law of ./lanes_road.bend speaks of a lane that stands at its call (Here of ./lanes_meets.bend) and
# made some steps. LEMMA begun gives these from Stand. Slice, the program and the sizes of the buffers at the call, is a premise here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ../../tuning.bend as Tl
import ./lanes_words.bend as Lw
import ./lane_funs.bend as La
import ./lane_named.bend as Nm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_track.bend as Tr
import ./lanes_meets.bend as Mt
import ./lanes_since_flag.bend as Sf
import ./lanes_stands_watch.bend as Wt
import ./lanes_stands_home.bend as Sh
import ./lanes_stands_first.bend as Fi
import ./lanes_stands_now.bend as No
import ./lanes_here_state.bend as He
import ./lanes_solo_call.bend as Ca

def Words() -> Data:
  List<&2, Nt.Wd>

# The lane at its call
# --------------------

def rested.of(+y: Rt.Layout, s: S.Space, h: N.Rested(y, None{}, 0n, 0, s)) -> Gc.And({N.Space.old(s) == Rt.Layout.old(y) : Nat}, {Sh.Start(s) == Rt.Layout.start(y) : Nat}):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{a, Tuple{_, c}}:
      (c, a)

def at.of(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +y2: Rt.Layout, +lm: Gc.Lim, +mx: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +z: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers,
  +e: {y2 == y : Rt.Layout}, +eb: {bs == La.Blocks(st, ps) : S.Blocks()}, +ly: {y == Tl.layout() : Rt.Layout}, +few: La.Few(st), +fi: Nm.Fix.fine(Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}), +sp: Ca.Space(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y2, lm, mx, st, ps}, m, x, v), +t: S.Call.suits(bs, c), sc: N.Scan.none(u, two),
  +a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 0n, c, k, z, u, B.One(m, x), x), +sl: Fi.Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m)) ->
  He.At(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, 0n, c, k, m, x, Wt.Trees(Nil{}), z, u, B.One(m, x)):
  (+fine, ((+or, (+rm, _)), (+pg, (+li, re)))) = sp
  +wd = {Sh.wide(y, ly) : Sh.Wide(y)}
  +ol = {rested.of(y, x, re) : Gc.And({N.Space.old(x) == Rt.Layout.old(y) : Nat}, {Sh.Start(x) == Rt.Layout.start(y) : Nat})}
  +w = {(rm, Unit{}) : No.Watches(None{}, c, k, Nil{}, Nil{}, m, Nil{}, x)}
  +g = {N.Prog{bs, ns, y, top, two, ms} : N.Prog}
  He.here(g, y2, N.Pages.most(), st, ps, 0n, c, k, m, x, Wt.Trees(Nil{}), z, u, Nil{}, Nil{}, [S.Lane{0n, x}], eb, Equal.trans(Rt.Layout, y2, y, Tl.layout(), e, ly), few, fi, He.plain(st, ps, He.named.of(y2, N.Pages.most(), st, ps, fi), few, c), t, sc, Unit{}, a,
    (%Equal.sym(Rt.Layout, y2, y, e) : Fi.Here(g, Ss.Fix{_, Gc.Lim.none{}, N.Pages.most(), st, ps}, c, z, u, B.One(m, x), x, k, Wt.Trees(Nil{}));
      No.listed(bs, ns, y, top, two, ms, st, ps, c, k, z, u, m, Nil{}, Nil{}, None{}, Nil{}, Nil{}, [S.Lane{0n, x}], x, Ss.Fix{y2, lm, mx, st, ps}, None{}, wd, (Nil{}, {==}), li,
        (Sh.past.one(y, x, wd, K.p2.fst(S.Spaces.fit([S.Lane{0n, x}], y), Gc.And(S.Cells.last(y, Nil{}, Nil{}, [S.Lane{0n, x}]), S.Yes(S.Spots.are_apart(Con{S.Low.words(), List.append(&2, Gc.Spot, Nil{}, List.append(&2, Gc.Spot, Nil{}, S.Spaces.spans([S.Lane{0n, x}], y)))}))), fine), ol),
          (Sh.more.one(True{}, y, x, x, wd, {==}, ol), (fine, (or, (pg, (w, (eb, ((%e : Fi.Slice(g, Ss.Fix{_, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m); sl), a)))))))))))

def fine.with(x: Ss.Fix, +n: Nat, h: Ss.Fix.fine(x)) -> Nm.Fix.fine(He.With(x, n)):
  match x:
    case Ss.Fix{+y, +l, +m, +st, +ps}:
      Nm.fine.weak(Ss.Fix{y, l, m, st, ps}, h)

# LEMMA: a run of the call is wrong, or the lane stands there
def at(g: N.Prog, fx: Ss.Fix, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +z: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, co: B.Code.there(g, fx, v), few: He.Fix.few(fx), sp: Ca.Space(g, fx, m, x, v), t: S.Call.suits(N.Prog.blocks(g), c), sc: N.Scan.none(u, N.Prog.two(g)),
  a: N.Prog.calls(g, 0n, c, k, z, u, B.One(m, x), x), sl: Fi.Slice(g, He.With(fx, N.Pages.most()), u, m)) -> He.At(g, He.With(fx, N.Pages.most()), 0n, c, k, m, x, Wt.Trees(Nil{}), z, u, B.One(m, x)):
  match g fx co few sp t sc a sl:
    case N.Prog{+bs, +ns, +y, +top, +two, +ms} Ss.Fix{+y2, +lm, +mx, +st, +ps} Tuple{_, Tuple{_, Tuple{+ly, +fi}}} +few +sp +t sc +a +sl:
      +r = {No.same.of(bs, ns, y, top, two, ms, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()})}
      at.of(bs, ns, y, top, two, ms, y2, lm, mx, st, ps, c, k, m, x, z, u, v, L.fst({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r), L.snd({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r), ly, few,
        fine.with(Ss.Fix{y2, lm, mx, st, ps}, N.Pages.most(), fi), sp, t, sc, a, sl)

# The way since then
# ------------------

# each turn of it stays in the call
def Way(+g: N.Prog, +x0: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, la => Sf.In(as, False{}, la, 0n, g, x0, u, z, v, hs)))

def way.of(+la: Bool, +g: N.Prog, +x0: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs(), h: Hp.Ex(Tr.Acts(), as => Sf.In(as, False{}, la, 0n, g, x0, u, z, v, hs))) -> Way(g, x0, u, z, v, hs):
  match h:
    case Tuple{+as, i}:
      (as, (la, i))

def way(+j: Nat, +la: Bool, +g: N.Prog, +x0: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs(), h: Ca.Goes(j, g, x0, u, z, v, la, hs)) -> Way(g, x0, u, z, v, hs):
  way.of(la, g, x0, u, z, v, hs, Sf.within(j, False{}, la, 0n, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), x0, u, z, v, hs, Tr.from.start(N.Prog.two(g), x0), Ca.goes.within(j, False{}, la, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs, h)))

def Pose(+c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space) -> Mt.Pose:
  Mt.Pose{c, k, m, x, Wt.Trees(Nil{})}
