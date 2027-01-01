# A turn with the cells is a step of the model of the host
# ========================================================
#
# At a mark the model makes the turn of a lane of many (Mark of ../../Machine/proofs/host/mark.bend), with own variables that the turn before it left nothing to do. LEMMA step: such a turn, which keeps the rule (Mark.may), takes the
# machine of the model to the machine that the turn leaves, in the same dispatch and with the same turns left.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_state.bend as S
import ./lanes_scans.bend as Sc

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# the machine d in a turn of a dispatch
def Kept(d: S.Cpu, +left: U32, +two: U32, +m: Mm.Buffers) -> T.Kept:
  match d:
    case S.Cpu{pc, fp, alt, sp, acc}:
      T.Kept{1, left, pc, fp, alt, sp, two, acc, m}

def Up(+c: Md.Cfg, +m: Mm.Buffers, +left: U32, d: S.Cpu, +two: U32, +b: Nat, +r: Md.Rest) -> Data:
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, r)

# The variables of the lane
# -------------------------

def at.con(b: Bool, +w: U32, +rest: Vs(), +ys: Vs(), +i: U32, +j: U32, +x: U32, ih: {Me.At(U32, rest, i, U32.inc(j)) == Some{x} : Mu()} -> {Me.At(U32, List.append(&2, U32, rest, ys), i, U32.inc(j)) == Some{x} : Mu()},
  h: {Bool.pick(Mu(), b, Some{w}, Me.At(U32, rest, i, U32.inc(j))) == Some{x} : Mu()}) -> {Bool.pick(Mu(), b, Some{w}, Me.At(U32, List.append(&2, U32, rest, ys), i, U32.inc(j))) == Some{x} : Mu()}:
  match b:
    case True{}:
      h
    case False{}:
      ih(h)

def at.app(ws: Vs(), +ys: Vs(), +i: U32, +j: U32, +x: U32, h: {Me.At(U32, ws, i, j) == Some{x} : Mu()}) -> {Me.At(U32, List.append(&2, U32, ws, ys), i, j) == Some{x} : Mu()}:
  match ws:
    case Nil{}:
      K.none.some(U32, {Me.At(U32, List.append(&2, U32, Nil{}, ys), i, j) == Some{x} : Mu()}, x, h)
    case Con{+w, +rest}:
      at.con(U32.is_eq(j, i), w, rest, ys, i, j, x, g => at.app(rest, ys, i, U32.inc(j), x, g), h)

def var(+ws: Vs(), +ys: Vs(), +i: U32, +x: U32, h: S.Vars.has(ws, i, x)) -> {Mk.Var(List.append(&2, U32, ws, ys), i) == x : U32}:
  %Equal.sym(Mu(), Me.At(U32, List.append(&2, U32, ws, ys), i, 0), Some{x}, at.app(ws, ys, i, 0, x, h)) : {Maybe.default(&2, U32, _, 0) == x : U32}
  {==}

def full(+left: U32, d: S.Cpu, +two: U32, +m: Mm.Buffers, o: Lv.Other) -> Sc.From(Lv.Vars(Kept(d, left, two, m), o), d):
  match d o:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

# The step
# --------

def may.if(a: Bool, +b: Bool, +c: Md.Cfg, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Su.Turn.if(a && b, c) == c : Md.Cfg}:
  match a:
    case True{}:
      %Equal.sym(Bool, b, True{}, g) : {Su.Turn.if(_, c) == c : Md.Cfg}
      {==}
    case False{}:
      K.ff({Su.Turn.if(False{} && b, c) == c : Md.Cfg}, h)

# what the rule asks of the turn from vs and m to u
def May(+q: Qr.Rule, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2({Mk.Mem.kept(Qr.Rule.zo(q), m, u) == True{} : Bool}, {Mk.Touches.may(Mk.Turn.touches(vs, m)) == True{} : Bool})

def mark.to(+vs: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +xs: Vs(), +u: Mm.Buffers, z: {Me.Read(m, 0, 0) == Some{0} : Mu()}, e: {Mk.Turn(vs, m) == Some{Me.St{xs, u}} : R.End()}) -> {Mk.Mark(Md.Cfg.on{vs, m, b, r}) == Md.Cfg.on{Mk.Regs(vs, xs), u, b, Mk.Taken(r)} : Md.Cfg}:
  %Equal.sym(Mu(), Me.Read(m, 0, 0), Some{0}, z) : {Su.Turn.if(Mk.Calm(_), Mk.Ends(Mk.Turn(vs, m), vs, b, Mk.Taken(r))) == Md.Cfg.on{Mk.Regs(vs, xs), u, b, Mk.Taken(r)} : Md.Cfg}
  %Equal.sym(R.End(), Mk.Turn(vs, m), Some{Me.St{xs, u}}, e) : {Mk.Ends(_, vs, b, Mk.Taken(r)) == Md.Cfg.on{Mk.Regs(vs, xs), u, b, Mk.Taken(r)} : Md.Cfg}
  {==}

def mark.step(+q: Qr.Rule, +vs: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +xs: Vs(), +u: Mm.Buffers, +most: U32, +ch: {Mk.Cfg.mark(Md.Cfg.on{vs, m, b, r}) == True{} : Bool}, +z: {Me.Read(m, 0, 0) == Some{0} : Mu()}, +e: {Mk.Turn(vs, m) == Some{Me.St{xs, u}} : R.End()}, h: May(q, vs, m, u)) ->
  {Qr.Step(q, Md.Cfg.on{vs, m, b, r}, most) == Md.Cfg.on{Mk.Regs(vs, xs), u, b, Mk.Taken(r)} : Md.Cfg}:
  (a, t) = h
  +k = mark.to(vs, m, b, r, xs, u, z, e)
  %Equal.sym(Bool, Mk.Cfg.mark(Md.Cfg.on{vs, m, b, r}), True{}, ch) : {Qr.Step.if(_, q, Md.Cfg.on{vs, m, b, r}, most) == Md.Cfg.on{Mk.Regs(vs, xs), u, b, Mk.Taken(r)} : Md.Cfg}
  %Equal.sym(Md.Cfg, Mk.Mark(Md.Cfg.on{vs, m, b, r}), Md.Cfg.on{Mk.Regs(vs, xs), u, b, Mk.Taken(r)}, k) : {Su.Turn.if(Mk.Mark.may(Qr.Rule.zo(q), Md.Cfg.on{vs, m, b, r}, _), _) == Md.Cfg.on{Mk.Regs(vs, xs), u, b, Mk.Taken(r)} : Md.Cfg}
  may.if(Mk.Mem.kept(Qr.Rule.zo(q), m, u), Mk.Touches.may(Mk.Turn.touches(vs, m)), Md.Cfg.on{Mk.Regs(vs, xs), u, b, Mk.Taken(r)}, a, t)

# the variables that the host keeps
def Next(o: Lv.Other) -> Lv.Other:
  match o:
    case Lv.Other{_, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}:
      Lv.Other{1, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}

def regs(+left: U32, d: S.Cpu, d1: S.Cpu, +two: U32, +m: Mm.Buffers, +u: Mm.Buffers, o: Lv.Other, +ws: Vs(), +ys: Vs(), h: S.Vars.cpu(ws, d1)) -> {Mk.Regs(Lv.Vars(Kept(d, left, two, m), o), List.append(&2, U32, ws, ys)) == Lv.Vars(Kept(d1, left, two, u), Next(o)) : Vs()}:
  match d d1 o h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cpu{+p2, +f2, +a2, +s2, +c2} Lv.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u0, +w, +fs, +fe, +fm} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}}:
      +xs = List.append(&2, U32, ws, ys)
      %var(ws, ys, Ma.Pc(), p2, h1) : {Mk.Regs(Lv.Vars(Kept(S.Cpu{pc, fp, alt, sp, acc}, left, two, m), Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm}), xs) == [1, left, _, 1, f2, a2, s2, two, c2, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm] : Vs()}
      %var(ws, ys, Ma.Fp(), f2, h2) : {Mk.Regs(Lv.Vars(Kept(S.Cpu{pc, fp, alt, sp, acc}, left, two, m), Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm}), xs) == [1, left, Mk.Var(xs, Ma.Pc()), 1, _, a2, s2, two, c2, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm] : Vs()}
      %var(ws, ys, Ma.Alt(), a2, h3) : {Mk.Regs(Lv.Vars(Kept(S.Cpu{pc, fp, alt, sp, acc}, left, two, m), Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm}), xs) == [1, left, Mk.Var(xs, Ma.Pc()), 1, Mk.Var(xs, Ma.Fp()), _, s2, two, c2, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm] : Vs()}
      %var(ws, ys, Ma.Sp(), s2, h4) : {Mk.Regs(Lv.Vars(Kept(S.Cpu{pc, fp, alt, sp, acc}, left, two, m), Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm}), xs) == [1, left, Mk.Var(xs, Ma.Pc()), 1, Mk.Var(xs, Ma.Fp()), Mk.Var(xs, Ma.Alt()), _, two, c2, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm] : Vs()}
      %var(ws, ys, Ma.Acc(), c2, h5) : {Mk.Regs(Lv.Vars(Kept(S.Cpu{pc, fp, alt, sp, acc}, left, two, m), Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm}), xs) == [1, left, Mk.Var(xs, Ma.Pc()), 1, Mk.Var(xs, Ma.Fp()), Mk.Var(xs, Ma.Alt()), Mk.Var(xs, Ma.Sp()), two, _, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u0, w, fs, fe, fm] : Vs()}
      {==}

def two.of(d: S.Cpu, +left: U32, +tw: U32, +m: Mm.Buffers, o: Lv.Other) -> {Mk.Two(Lv.Vars(Kept(d, left, tw, m), o)) == U32.to_nat(tw) : Nat}:
  match d o:
    case S.Cpu{pc, fp, alt, sp, acc} Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}:
      {==}

def up.of(d: S.Cpu, +c: Md.Cfg, +m: Mm.Buffers, +left: U32, +tw: U32, +b: Nat, +r: Md.Rest, +o: Lv.Other, e: {c == Md.Cfg.on{Lv.Vars(Kept(d, left, tw, m), o), m, b, r} : Md.Cfg}, h: L.Le(1n+U32.to_nat(left), b)) -> Up(c, m, left, d, tw, b, r):
  match d e:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} e1:
      ((o, e1), h)

# LEMMA
def step(+q: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +left: U32, +d: S.Cpu, +two: Nat, +tw: U32, +b: Nat, +r: Md.Rest, +most: U32, +d1: S.Cpu, +ws: Vs(), +ys: Vs(), +u: Mm.Buffers, +et: {U32.to_nat(tw) == two : Nat}, +ch: {Mk.Cfg.mark(c) == True{} : Bool}, +z: {Me.Read(m, 0, 0) == Some{0} : Mu()},
  +o: Lv.Other, +ec: {c == Md.Cfg.on{Lv.Vars(Kept(d, left, tw, m), o), m, b, r} : Md.Cfg}, +h: L.Le(1n+U32.to_nat(left), b), +run: Sc.Runs(Gt.Lane.vars(Lv.Vars(Kept(d, left, tw, m), o), Sc.Owns(two)), m, Gt.Lane.vars(ws, ys), u), +to: S.Vars.cpu(ws, d1), may: May(q, Lv.Vars(Kept(d, left, tw, m), o), m, u)) -> Up(Qr.Step(q, c, most), u, left, d1, tw, b, Mk.Taken(r)):
  +vs = Lv.Vars(Kept(d, left, tw, m), o)
  +xs = List.append(&2, U32, ws, ys)
  +e = {(%Equal.sym(Nat, Mk.Two(vs), two, Equal.trans(Nat, Mk.Two(vs), U32.to_nat(tw), two, two.of(d, left, tw, m, o), et)) : {R.Run(G.Group.turn(), 0, 0, List.append(&2, U32, vs, Mk.Owns(_)), m) == Some{Me.St{xs, u}} : R.End()}; run) : {Mk.Turn(vs, m) == Some{Me.St{xs, u}} : R.End()}}
  +s = {Equal.trans(Md.Cfg, Qr.Step(q, c, most), Qr.Step(q, Md.Cfg.on{vs, m, b, r}, most), Md.Cfg.on{Lv.Vars(Kept(d1, left, tw, u), Next(o)), u, b, Mk.Taken(r)}, Equal.cong(Md.Cfg, Md.Cfg, y => Qr.Step(q, y, most), c, Md.Cfg.on{vs, m, b, r}, ec),
    (%regs(left, d, d1, tw, m, u, o, ws, ys, to) : {Qr.Step(q, Md.Cfg.on{vs, m, b, r}, most) == Md.Cfg.on{_, u, b, Mk.Taken(r)} : Md.Cfg};
      mark.step(q, vs, m, b, r, xs, u, most, (%ec : {Mk.Cfg.mark(_) == True{} : Bool}; ch), z, e, may))) : {Qr.Step(q, c, most) == Md.Cfg.on{Lv.Vars(Kept(d1, left, tw, u), Next(o)), u, b, Mk.Taken(r)} : Md.Cfg}}
  up.of(d1, Qr.Step(q, c, most), u, left, tw, b, Mk.Taken(r), Next(o), s, h)
