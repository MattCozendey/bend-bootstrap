# A turn of the plain code at a mark
# ==================================
#
# At a mark the model makes a turn of the plain code when the next round of the host does not choose the cells and no cell is half moved (Chosen of ./mark.bend). LEMMA going: the rule of the host (./rule.bend) lets such a turn be.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../../group.bend as G
import ../../../../shared/word.bend as Wo
import ../run.bend as R
import ../operand.bend as Oe
import ../tail.bend as T
import ../step.bend as S
import ../does.bend as D
import ../may.bend as My
import ../answers.bend as An
import ../pages.bend as Pa
import ../arrays.bend as Aa
import ../may_pages.bend as Pg
import ../may_arrays.bend as Ar
import ../wait.bend as Wa
import ../may_answer.bend as Am
import ../may_counted.bend as Ac2
import ../answers_counted.bend as An2
import ../may_loose.bend as Ls
import ../../../Shader/proofs/lane.bend as L
import ./model.bend as Md
import ./live.bend as Li
import ./low.bend as Lo
import ./over.bend as Ov
import ./act.bend as Ac
import ./awake.bend as Aw
import ./sure.bend as Su
import ./mark.bend as Mk
import ../lets.bend as Le
import ./quiet.bend as Qu
import ./other.bend as Ot
import ./cell.bend as Qc
import ../together.bend as T0
import ../may_memory.bend as Mz
import ../turn_memory.bend as Mt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ./rule.bend as Qr

# the next step is no step with the cells
def Plain(+m: Mm.Buffers, +two: U32, +r: Md.Rest) -> Data:
  {(Mk.Flag(r) || Bool.not(Mk.Whole(m, U32.to_nat(two)))) == False{} : Bool}

def May(+q: Qr.Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+next: U32 -> @+code: U32 -> @+pe: U32 -> @+pa: U32 -> @+pb: U32 -> @+pd: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+rl: U32 -> @+rh: U32 -> @+many: U32 -> @+to: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> {Qr.Vars.can(q, False{}, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m) == True{} : Bool}

def Fine(+q: Qr.Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> Type:
  Sigma<&1, &1, May(q, two, pc, fp, alt, sp, acc, m), _ => Qr.Fine.end(q, two, pc, fp, alt, sp, acc, m)>

def fine.may(+q: Qr.Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins.got(Qr.Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), +fr: {Mk.Sure(m, U32.to_nat(two), pc) == True{} : Bool}, hp: Qr.Hops(q, two, pc, fp, alt, sp, acc, m), h: Qr.Mem(Qr.Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m)) -> May(q, two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    K.and.i(Bool.not(Mk.At(m, pc) && False{}), Mk.Sure(m, U32.to_nat(two), pc) && Qr.Mem.may(q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), Qr.no.is(Mk.At(m, pc) && False{}, Mk.and.no(Mk.At(m, pc), False{}, {==})), K.and.i(Mk.Sure(m, U32.to_nat(two), pc), Qr.Mem.may(q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), fr, K.and.i(Mz.Touches.may(Qr.Rule.zo(q), T0.Code.touches(Ma.Turn(), 0, 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)), Qr.Hop.may(q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), K.p2.snd(Unit, Mz.Fine(Qr.Rule.zo(q), Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m),
      Mt.turn(Qr.Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, i,
        +pa2 => +pb2 => +u2 => +w2 => (Unit{}, Mt.rest(Qr.Rule.zo(q), n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa2, pb2, ok, u2, w2, fs, fe, fm, h(run)(left)(pa2)(pb2)(ok)(u2)(w2)(fs)(fe)(fm))))), hp(run)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm))))

def Turns(+q: Qr.Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine(q, two, pc, fp, alt, sp, acc, m), _ => S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

def front(+ru: Qr.Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +i: Mt.Ins(two, Qr.Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n), +fr: {Mk.Sure(m, U32.to_nat(two), pc) == True{} : Bool}, +o1: Qu.Is(n), +hp: {Bool.not(Qr.Hop.op(n)) == True{} : Bool}, o2: Mz.Yes(Mz.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0))) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m2):
  ((fine.may(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, Mt.ins.got(two, Qr.Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), fr, Qr.hops.can(ru, two, pc, fp, alt, sp, acc, m, n, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Qr.Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), Qr.hop.not(ru, n, sp, hp)), Qr.still(Qr.Rule.zo(ru), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, o2)),
    Qr.fine.other(ru, two, pc, fp, alt, sp, acc, m, Qu.other(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, Qr.ins.plain(two, Qr.Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), o1))), D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, Qr.ins.plain(two, Qr.Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h))

def act.at(short: Bool, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +w0: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +q: Qr.Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +u: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {(Md.Shared(most) && U32.is_eq(left, 0)) == short : Bool}, l: Li.Live(Su.Turn.on([1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, Su.Turn.sees([1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r, most), 1n+b, r, most), Ac.After(Bool.pick(U32, short, 1, left), two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r),
  +k: {Su.Turn.sees([1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r, most) == u : Mm.Buffers}, +ec: {Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r) == False{} : Bool}, h: Fine(q, two, pc, fp, alt, sp, acc, u), y: {Qr.Owns([1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], u) == True{} : Bool}) -> Qr.Done(short, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most):
  match short e l k y:
    case True{} +e0 l0 +k0 y0:
      (z, g) = h
      +us : List<&2, U32> = [1, 1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      (Ac.shut.live(True{}, Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, e0, l0),
        %Equal.sym(Mm.Buffers, Su.Turn.sees(us, m, r, most), u, k0) : {(Qr.Vars.may(q, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), us, _) && Qr.Cfg.fine(q, Su.Shut(True{}, Su.Turn.on(us, m, _, 1n+b, r, most)))) == True{} : Bool};
        K.and.i(Qr.Vars.may(q, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), us, u), Qr.Cfg.fine(q, Su.Shut(True{}, Su.Turn.on(us, m, u, 1n+b, r, most))), Qr.both.may(Bool.not(Mk.Vars.mark(us, u) && Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r)), Mk.Sure.of(u, Mk.Two.of(us), Me.At(U32, us, Ma.Pc(), 0)) && Qr.Mem.may(q, us, u), Qr.Owns(us, u), (%Equal.sym(Bool, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), False{}, ec) : {Qr.Vars.can(q, _, us, u) == True{} : Bool}; z(1)(1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm)), y0), Qr.fine.shut(True{}, q, Su.Turn.on(us, m, u, 1n+b, r, most), Qr.fine.if(Su.Turn.fits(us, m, u, most) && Su.Turn.may(us, u, r), q, Md.Turn(1n+b, us, u, r), Qr.fine.turn(1n+b, q, us, u, r, g(1)(1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm))))))
    case False{} +e0 l0 +k0 y0:
      (z, g) = h
      +us : List<&2, U32> = [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      (Ac.shut.live(False{}, Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, e0, l0),
        %Equal.sym(Mm.Buffers, Su.Turn.sees(us, m, r, most), u, k0) : {(Qr.Vars.may(q, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), us, _) && Qr.Cfg.fine(q, Su.Shut(False{}, Su.Turn.on(us, m, _, 1n+b, r, most)))) == True{} : Bool};
        K.and.i(Qr.Vars.may(q, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), us, u), Qr.Cfg.fine(q, Su.Shut(False{}, Su.Turn.on(us, m, u, 1n+b, r, most))), Qr.both.may(Bool.not(Mk.Vars.mark(us, u) && Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r)), Mk.Sure.of(u, Mk.Two.of(us), Me.At(U32, us, Ma.Pc(), 0)) && Qr.Mem.may(q, us, u), Qr.Owns(us, u), (%Equal.sym(Bool, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), False{}, ec) : {Qr.Vars.can(q, _, us, u) == True{} : Bool}; z(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm)), y0), Qr.fine.shut(False{}, q, Su.Turn.on(us, m, u, 1n+b, r, most), Qr.fine.if(Su.Turn.fits(us, m, u, most) && Su.Turn.may(us, u, r), q, Md.Turn(1n+b, us, u, r), Qr.fine.turn(1n+b, q, us, u, r, g(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm))))))

def act.of(o: Li.Other, +q: Qr.Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +s: Ac.Silent(stop, m2, most), +ec: Plain(m, two, r), t: Turns(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Qr.Step(q, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +w0, +w, +fs, +fe, +fm}:
      (f, tn) = t
      +short = {Md.Shared(most) && U32.is_eq(left, 0) : Bool}
      +l1 = Bool.pick(U32, short, 1, left)
      +us : List<&2, U32> = [1, l1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      +long = {Qr.long.pick(short, left, most, {==}) : Ac.Long(l1, most)}
      +x = {tn(1)(l1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm) : K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, us, m))}
      Qr.act.end(next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, act.at(short, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, {==}, K.p2.fst(Li.Live(Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), {Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most) == Md.Turn(1n+b, us, m, r) : Md.Cfg}, Ac.turned.fine(us, l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, x, {==}, long, s)),
        Qr.sees.same(us, m, r, most, Qr.looks.not(us, l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, most, K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, us, m), x), My.none(Su.Turn.touches(us, m), two, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, us, m), x)), long, s)), ec, f, Qr.owns.pages(us, m, My.pages(Su.Turn.touches(us, m), two, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, us, m), x)))))

def act(+q: Qr.Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), +s: Ac.Silent(stop, m2, most), +ec: Plain(m, two, r), t: Turns(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Qr.Step(q, c, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Li.Live(Qr.Step(q, _, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  act.of(o, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, s, ec, t)

# LEMMA
def going(+q: Qr.Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), +ec: Plain(m, two, Md.Rest{ts, gs, xs, qs}), t: Turns(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Aw.At(Qr.Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Aw.At(Qr.Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      Aw.going.if(U32.is_ne(left, 0), Qr.Step(q, c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, {==}, h, act(q, c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, Unit{}, ec, t))

