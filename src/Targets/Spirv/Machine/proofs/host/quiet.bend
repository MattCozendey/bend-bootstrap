import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../fetch.bend as F
import ../tail.bend as T
import ../step.bend as S
import ../does.bend as D
import ../may.bend as My
import ./model.bend as Md
import ./live.bend as Li
import ./low.bend as Lo
import ./over.bend as Ov
import ./act.bend as Ac
import ./awake.bend as Aw
import ./sure.bend as Su

# Steps without a new cell
# ========================
#
# As Step and Steps of ./sure.bend, but a turn that makes a cell (Ma.Op.new) has no next state either. Only such a turn can push the frame of a fork, so in these steps none is pushed.
# In the steps of Once the last turn is free: this is how the machine makes one cell.

# the code word x is not of the operation that makes a cell
def Word.other(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{c}:
      Bool.not(U32.is_eq(U32.and(c, 255), Ma.Op.number(Ma.Op.new{})))
    case None{}:
      True{}

# the turn from the variables vs on makes no cell
def Turn.other(vs: List<&2, U32>, m: Mm.Buffers) -> Bool:
  Word.other(Me.Read(m, 3, Maybe.default(&2, U32, Me.At(U32, vs, Ma.Pc(), 0), 0)))

def Run.other(run: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  match run:
    case Some{0}:
      True{}
    case Some{_}:
      Turn.other(vs, m)
    case None{}:
      True{}

def Cfg.other(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.on{+vs, +m, _, _}:
      Run.other(Me.At(U32, vs, 0, 0), vs, m)
    case _:
      True{}

def Step(+c: Md.Cfg, +most: U32) -> Md.Cfg:
  Su.Turn.if(Cfg.other(c), Su.Step(c, most))

def Steps(k: Nat, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Steps(p, Step(c, most), most)

# k steps, of which only the last one may make a cell
def Once(k: Nat, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Su.Step(Steps(p, c, most), most)

# The operation at a place of the code
# ------------------------------------

# n is the number of another operation
def Is(n: U32) -> Data:
  {Bool.not(U32.is_eq(n, Ma.Op.number(Ma.Op.new{}))) == True{} : Bool}

def Other(-m: Mm.Buffers, -pc: U32) -> Data:
  {Word.other(Me.Read(m, 3, pc)) == True{} : Bool}

def other.at(+m: Mm.Buffers, +pc: U32, +c: U32, +n: U32, e: F.At(m, 3, pc, c), en: {U32.and(c, 255) == n : U32}, h: Is(n)) -> Other(m, pc):
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, pc), Some{c}, e) : {Word.other(_) == True{} : Bool}
  %Equal.sym(U32, U32.and(c, 255), n, en) : {Bool.not(U32.is_eq(_, Ma.Op.number(Ma.Op.new{}))) == True{} : Bool}
  h

# the instruction at pc is n, which is another operation
def other(+two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: S.Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh), h: Is(n)) -> Other(m, pc):
  (+c, (_, (_, (_, (_, ((ec, _), ((en, _), _))))))) = i
  other.at(m, pc, c, n, ec, en, h)

# a turn at another operation
def Turns(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&2, &1, Other(m, pc), _ => S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

# The steps are those of ./sure.bend
# ----------------------------------

def step.same(+c: Md.Cfg, +most: U32, h: {Cfg.other(c) == True{} : Bool}) -> {Step(c, most) == Su.Step(c, most) : Md.Cfg}:
  %Equal.sym(Bool, Cfg.other(c), True{}, h) : {Su.Turn.if(_, Su.Step(c, most)) == Su.Step(c, most) : Md.Cfg}
  {==}

def up.vars(w: Li.Other, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, o: Other(m, pc)) -> {Cfg.other(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}) == True{} : Bool}:
  match w:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      o

def over.vars(w: Li.Other, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest) -> {Cfg.other(Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}) == True{} : Bool}:
  match w:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      {==}

# a turn that comes, at another operation
def up.other(+c: Md.Cfg, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, b, r), o: Other(m, pc)) -> {Cfg.other(c) == True{} : Bool}:
  (+w, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, e) : {Cfg.other(_) == True{} : Bool}
  up.vars(w, left, pc, fp, alt, sp, two, acc, m, b, r, o)

# the end of a dispatch is no turn
def over.other(+c: Md.Cfg, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, l: Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, r)) -> {Cfg.other(c) == True{} : Bool}:
  (+w, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, e) : {Cfg.other(_) == True{} : Bool}
  over.vars(w, left, pc, fp, alt, sp, two, acc, m, b, r)

def steps.succ(k: Nat, +c: Md.Cfg, +most: U32) -> {Steps(1n+k, c, most) == Step(Steps(k, c, most), most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.succ(p, Step(c, most), most)

# The rules for a turn, as in ./act.bend and ./awake.bend
# -------------------------------------------------------

def going(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Aw.At(Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (+l, h) = u
  (+o, tn) = t
  %Equal.sym(Md.Cfg, Step(c, most), Su.Step(c, most), step.same(c, most, up.other(c, left, pc, fp, alt, sp, two, acc, m, b, Md.Rest{ts, gs, xs, qs}, l, o))) : Aw.At(_, m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)
  Aw.going(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, b, ts, gs, xs, qs, most, (l, h), tn)

def ending(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns(two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2), s: {(Su.Question(m2) && Md.Gives(most)) == False{} : Bool}) -> Aw.Stopped(Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (+l, h) = u
  (+o, tn) = t
  %Equal.sym(Md.Cfg, Step(c, most), Su.Step(c, most), step.same(c, most, up.other(c, left, pc, fp, alt, sp, two, acc, m, b, Md.Rest{ts, gs, xs, qs}, l, o))) : Aw.Stopped(_, m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)
  Aw.ending(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, b, ts, gs, xs, qs, most, (l, h), tn, s)

def Served(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, -r: Md.Rest, -most: U32, -st: U32, -a: U32, -n: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m5 => K.P2({Step(c, most) == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg}, K.P2(Ov.Kept(m5, pc, fp, alt, sp, acc), Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)))>

def over(+c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, +most: U32, +st: U32, +a: U32, +n: U32, g: Lo.Big(m), +l: Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, r), s: Ov.Reads(m, 0, 0, st), i: Ov.Reads(m, 0, 3, a), j: Ov.Reads(m, 0, 4, n)) ->
  Served(c, m, pc, fp, alt, sp, acc, r, most, st, a, n):
  %Equal.sym(Md.Cfg, Step(c, most), Su.Step(c, most), step.same(c, most, over.other(c, left, pc, fp, alt, sp, two, acc, m, b, r, l))) :
    Sigma<&2, &2, Mm.Buffers, m5 => K.P2({_ == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg}, K.P2(Ov.Kept(m5, pc, fp, alt, sp, acc), Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)))>
  Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, r, most, st, a, n, g, l, s, i, j)

# The rules of ../does.bend, with the operation
# ---------------------------------------------

def none(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +i: S.Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n), o: Is(n)) ->
  Turns(two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m2):
  (other(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, i, o), D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, i, q, h))

def one(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +i: S.Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 1, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, +pl: My.Yes(My.Puts(two, S.Place(to, d2))), o: Is(n)) ->
  Turns(two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m3):
  (other(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, i, o), D.one(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, i, q, h, hw, pl))

def both(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +i: S.Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 2, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw2: {T.Puts(m3, 0, U32.add(S.Place(to, d2), 2), y1, y2) == Some{m4} : Maybe<&2, Mm.Buffers>}, +a: {U32.add(U32.add(S.Place(to, d2), 2), 1) == U32.add(S.Place(to, d2), 3) : U32}, +pl: My.Yes(My.Puts(two, S.Place(to, d2))), +pl2: My.Yes(My.Puts(two, U32.add(S.Place(to, d2), 2))), o: Is(n)) ->
  Turns(two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m4):
  (other(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, i, o), D.both(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, m4, i, q, h, hw, hw2, a, pl, pl2))
