import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as Og
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Gd
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Gst
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/ruled_ins.bend as Iq
import ./lanes_bulk_left.bend as Lf
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_scan_left.bend as Scl
import ./lanes_slide_left.bend as Sld
import ./lanes_slide_law.bend as Sll
import ./lanes_mark_rounds.bend as Mr
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ./lanes_mark_model.bend as Mo
import ./lanes_mark_walk.bend as Wa
import ../../Link/proofs/turn_row.bend as Rw

# The last round of a marked call
# ===============================
#
# What a mark leaves is a state where the code of the function ends at once. LEMMAS: quits, from the words that are left at a start; halt, with the code.

def Body(b: Bool) -> Nt.Ins:
  match b:
    case True{}:
      Gd.Fun.body(Rt.Fun.scan())
    case False{}:
      Rl.Slide.code()

def Us(b: Bool, +x: Nat, +j: Nat) -> Ss.Ws():
  match b:
    case True{}:
      [Nt.Wd.adr{x}]
    case False{}:
      [Nt.Wd.adr{x}, Nt.Wd.adr{j}]

type Last is Data:
  Last{x: Nat, j: Nat, m: List<&2, Nt.Wd>, hp: Nt.Wd, lim: Nt.Wd, from: Nt.Wd, to: Nt.Wd, t: Nat, ur: List<&2, Nt.Wd>, pe: Nat}

def Is(+b: Bool, +max: Nat, +e: Bm.Entry, l: Last) -> Data:
  match l:
    case Last{+x, +j, +m, +hp, +lim, +from, +to, +t, +ur, +pe}:
      Gc.And({e == Bm.Entry{Us(b, x, j), Mr.St(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur), pe, max, Nil{})} : Bm.Entry}, Li.Le(t, x))

def Quits(+b: Bool, +max: Nat, +e: Bm.Entry) -> Data:
  Sigma<&2, &2, Last, l => Is(b, max, e, l)>

# Where it ends
# -------------

def scan.to(+m: Ss.Ws(), +gs: Ss.Ws(), +p: Ps.Pass, +pe: Nat, +max: Nat, h: Mo.Over(p), f: Mr.Five(gs)) -> Quits(True{}, max, Bm.Scan.done(p, Mr.St(m, gs, pe, max, Nil{}))):
  (+m2, (+t2, (+x2, (+ep, +le)))) = h
  (+hp, (+lim, (+from, (+ur, +eg)))) = f
  (Last{x2, 0n, m2, hp, lim, from, Nt.Wd.adr{Lf.Hi(gs)}, t2, ur, pe}, (K.cong2(Ps.Pass, Ss.Ws(), Bm.Entry, a => b => Bm.Scan.done(a, Mr.St(m, b, pe, max, Nil{})), p, Ps.Pass{m2, t2, x2, False{}}, gs, Mr.Gs(hp, lim, from, Nt.Wd.adr{Lf.Hi(gs)}, Nt.Wd.adr{Lf.Tp(gs)}, ur), ep, eg), le))

def more.of(+k: Nat, +s: Ps.Pass, +lo: Nat, +hi: Nat, +p: Ps.Pass, +end: Nat, h: Rw.Ends(k, s, lo, hi, end, p)) -> {Ps.Pass.more(p) == False{} : Bool}:
  (_, (z, _)) = h
  z

def scan(+k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Lf.Scan.left(k, us, Mr.St(m, gs, pg, max, Nil{}), e)) -> Quits(True{}, max, e):
  (+x, (+p, (+pe, ((_, +ee), (((+l2, +lh), (+hx, +xt)), (_, +w)))))) = h
  +h1 = {K.le.trans(1n, Lf.Lo(gs), Lf.Hi(gs), Mr.one.of(Lf.Lo(gs), l2), lh) : Li.Le(1n, Lf.Hi(gs))}
  %Equal.sym(Bm.Entry, e, Bm.Scan.done(p, Mr.St(m, gs, pe, max, Nil{})), ee) : Quits(True{}, max, _)
  scan.to(m, gs, p, pe, max, Mo.over(p, more.of(k, Ps.Pass{m, Lf.Tp(gs), x, False{}}, Lf.Lo(gs), Lf.Hi(gs), p, Lf.Words(pg), w)), Mr.five(gs, h1, K.le.trans(1n, Lf.Hi(gs), Lf.Tp(gs), h1, K.le.trans(Lf.Hi(gs), x, Lf.Tp(gs), hx, xt))))

def slide.to(+k: Nat, +i: Nat, +j: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pe: Nat, +max: Nat, +le: Li.Le(Lf.Tp(gs), Nat.add(k, i)), f: Mr.Five(gs)) -> Quits(False{}, max, Bm.Entry{[Nt.Wd.adr{Nat.add(k, i)}, Nt.Wd.adr{Nat.add(k, j)}], Mr.St(Bm.Down(k, Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j), gs, pe, max, Nil{})}):
  (+hp, (+lim, (+from, (+ur, +eg)))) = f
  +m2 = Bm.Down(k, Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j)
  (Last{Nat.add(k, i), Nat.add(k, j), m2, hp, lim, from, Nt.Wd.adr{Lf.Hi(gs)}, Lf.Tp(gs), ur, pe}, (Equal.cong(Ss.Ws(), Bm.Entry, a => Bm.Entry{[Nt.Wd.adr{Nat.add(k, i)}, Nt.Wd.adr{Nat.add(k, j)}], Mr.St(m2, a, pe, max, Nil{})}, gs, Mr.Gs(hp, lim, from, Nt.Wd.adr{Lf.Hi(gs)}, Nt.Wd.adr{Lf.Tp(gs)}, ur), eg), le))

def slide(+k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Lf.Slide.left(k, us, Mr.St(m, gs, pg, max, Nil{}), e)) -> Quits(False{}, max, e):
  (+i, (+j, (+pe, ((_, +ee), ((_, (+s, _)), ((+o1, (_, +tt)), _)))))) = h
  %Equal.sym(Bm.Entry, e, Bm.Entry{[Nt.Wd.adr{Nat.add(k, i)}, Nt.Wd.adr{Nat.add(k, j)}], Mr.St(Bm.Down(k, Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j), gs, pe, max, Nil{})}, ee) : Quits(False{}, max, _)
  slide.to(k, i, j, m, gs, pe, max, Mr.le.eq(Lf.Tp(gs), Nat.add(k, i), Equal.sym(Nat, Nat.add(k, i), Lf.Tp(gs), s)), Mr.five(gs, o1, K.le.trans(1n, Lf.Hi(gs), Lf.Tp(gs), o1, tt)))

# LEMMA
def quits(b: Bool, +k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Lf.Left(Wa.Fun(b), k, us, Mr.St(m, gs, pg, max, Nil{}), e)) -> Quits(b, max, e):
  match b:
    case True{}:
      scan(k, us, m, gs, pg, max, e, h)
    case False{}:
      slide(k, us, m, gs, pg, max, e, h)

# The code
# --------

def quit(+nr: Ck.Rule, p: Nat, +h: Nt.Ins, +x: Nt.Exp, +y: Nt.Exp, +ls: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +e: {Ck.State.test(nr, Mr.St(m, gs, pg, max, oks), Nt.Test.lt{}, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}) -> {Hoc.run(nr, p, Nt.Ins.if{Nt.Test.lt{}, x, y, h, Rt.Ret(Nt.Wd.num{0n})}, ls, Mr.St(m, gs, pg, max, oks), fs) == Ho.done(Nt.Wd.num{0n}, Mr.St(m, gs, pg, max, oks)) : Nt.Res}:
  match p:
    case 0n:
      Gd.if.to(Ck.State.test(nr, Mr.St(m, gs, pg, max, oks), Nt.Test.lt{}, x, y, ls), False{}, u => Hoc.run(nr, 0n, h, ls, Mr.St(m, gs, pg, max, oks), fs), u => Hoc.run(nr, 0n, Rt.Ret(Nt.Wd.num{0n}), ls, Mr.St(m, gs, pg, max, oks), fs), Ho.done(Nt.Wd.num{0n}, Mr.St(m, gs, pg, max, oks)), e, {==})
    case 1n+(+q):
      Gd.if.to(Ck.State.test(nr, Mr.St(m, gs, pg, max, oks), Nt.Test.lt{}, x, y, ls), False{}, u => Hoc.run(nr, 1n+q, h, ls, Mr.St(m, gs, pg, max, oks), fs), u => Hoc.run(nr, 1n+q, Rt.Ret(Nt.Wd.num{0n}), ls, Mr.St(m, gs, pg, max, oks), fs), Ho.done(Nt.Wd.num{0n}, Mr.St(m, gs, pg, max, oks)), e, {==})

# LEMMA
def halt(b: Bool, +nr: Ck.Rule, +p: Nat, +x: Nat, +j: Nat, +m: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +t: Nat, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +le: Li.Le(t, x)) ->
  {Hoc.run(nr, p, Body(b), Us(b, x, j), Mr.St(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur), pg, max, oks), fs) == Ho.done(Nt.Wd.num{0n}, Mr.St(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur), pg, max, oks)) : Nt.Res}:
  match b:
    case True{}:
      quit(nr, p, Mo.Then(Gd.Fun.body(Rt.Fun.scan())), Rt.L(0n), Rt.Reg(Nt.Reg.top()), [Nt.Wd.adr{x}], m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur), pg, max, oks, fs, Og.lt.no(x, t, le))
    case False{}:
      quit(nr, p, Mo.Then(Rl.Slide.code()), Rt.L(0n), Rt.Reg(Nt.Reg.top()), [Nt.Wd.adr{x}, Nt.Wd.adr{j}], m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur), pg, max, oks, fs, Og.lt.no(x, t, le))
