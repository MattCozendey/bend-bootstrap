import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../run.bend as R
import ../tail.bend as T
import ../step.bend as S
import ./model.bend as Md
import ./rest.bend as Re
import ./live.bend as Li
import ./low.bend as Lo
import ./over.bend as Ov
import ./sure.bend as Su
import ../may.bend as My
import ../may_answer.bend as An
import ../answers.bend as Aw
import ../together.bend as Tg

# Steps of the model
# ==================

# what the end of a dispatch leaves, and what the host then does for the status st with a and n
def Served(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, -r: Md.Rest, -most: U32, -st: U32, -a: U32, -n: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m5 => K.P2({Su.Step(c, most) == Md.Serve(st, m5, a, n, r, most) : Md.Cfg}, K.P2(Ov.Kept(m5, pc, fp, alt, sp, acc), Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)))>

def over.of(+m: Mm.Buffers, +o: Li.Other, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, +most: U32, +st: U32, +a: U32, +n: U32, e: Ov.Ends(m, pc, fp, alt, sp, acc), s: Ov.Reads(m, 0, 0, st), i: Ov.Reads(m, 0, 3, a), j: Ov.Reads(m, 0, 4, n)) ->
  Served(Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, m, pc, fp, alt, sp, acc, r, most, st, a, n):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      (+m5, e1) = e
      (+h, +l) = e1
      (m5, ((%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, [0, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), Some{Me.St{[0, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m5}},
          Re.saves(0, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, m, m5, h)) : {Md.Over(_, r, most) == Md.Serve(st, m5, a, n, r, most) : Md.Cfg};
        %Equal.sym(U32, Sv.Spirv.control(m5, 0), st, Lo.control(m5, 0, st, Ov.low(m, m5, pc, fp, alt, sp, acc, 0, st, l, {==}, s))) : {Md.Serve(_, m5, Sv.Spirv.control(m5, 3), Sv.Spirv.control(m5, 4), r, most) == Md.Serve(st, m5, a, n, r, most) : Md.Cfg};
        %Equal.sym(U32, Sv.Spirv.control(m5, 3), a, Lo.control(m5, 3, a, Ov.low(m, m5, pc, fp, alt, sp, acc, 3, a, l, {==}, i))) : {Md.Serve(st, m5, _, Sv.Spirv.control(m5, 4), r, most) == Md.Serve(st, m5, a, n, r, most) : Md.Cfg};
        %Equal.sym(U32, Sv.Spirv.control(m5, 4), n, Lo.control(m5, 4, n, Ov.low(m, m5, pc, fp, alt, sp, acc, 4, n, l, {==}, j))) : {Md.Serve(st, m5, a, _, r, most) == Md.Serve(st, m5, a, n, r, most) : Md.Cfg};
        {==}), (Ov.saved(m, pc, fp, alt, sp, acc, m5, h), l)))

# LAW: when the machine stops, the host serves
def over(-c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, +most: U32, +st: U32, +a: U32, +n: U32, g: Lo.Big(m), l: Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, r), s: Ov.Reads(m, 0, 0, st), i: Ov.Reads(m, 0, 3, a), j: Ov.Reads(m, 0, 4, n)) ->
  Served(c, m, pc, fp, alt, sp, acc, r, most, st, a, n):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, e) : Served(_, m, pc, fp, alt, sp, acc, r, most, st, a, n)
  over.of(m, o, left, pc, fp, alt, sp, two, acc, b, r, most, st, a, n, Ov.ends(m, pc, fp, alt, sp, acc, g), s, i, j)

# A turn
# ------

def turned(e: R.End(), +z: T.Kept, +b: Nat, +r: Md.Rest, h: Li.Whole(e, z)) -> Li.Live(Md.On(e, b, r), z, b, r):
  (+o, e1) = h
  %Equal.sym(R.End(), e, Some{Me.St{Li.Vars(z, o), Li.Mem(z)}}, e1) : Li.Live(Md.On(_, b, r), z, b, r)
  (o, {==})

# the variables after a turn
def After(+left: U32, +two: U32, stop: Bool, pc2: U32, fp2: U32, alt2: U32, sp2: U32, acc2: U32, m2: Mm.Buffers) -> T.Kept:
  T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, 1)), T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}

# such a turn is one that Sure takes
def turned.may(+vs: List<&2, U32>, +z: T.Kept, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, g: T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), z), f: {Su.Turn.may(vs, m, r) == True{} : Bool}, +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}) ->
  Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), z, b, r):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, 0, 0), Some{1}, e) : Li.Live(Su.Step.on(_, vs, m, 1n+b, r, most), z, b, r)
  %Equal.sym(Bool, Su.Turn.may(vs, m, r), True{}, f) : Li.Live(Su.Turn.if(_, Md.Turn(1n+b, vs, m, r)), z, b, r)
  turned(R.Run(Ma.Turn(), 0, 0, vs, m), z, b, r, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), z, g))

def may.strict(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +f: {My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  K.and.i(An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) || Su.Early(vs, r), My.loose(Su.Turn.touches(vs, m), Su.Turn.two(vs), f),
    An.or.l(My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), Su.Early(vs, r), f))

def may.early(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, f: {An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}, y: {Su.Early(vs, r) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  K.and.i(An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) || Su.Early(vs, r), f, An.or.r(My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), Su.Early(vs, r), y))

def turned.fine(+vs: List<&2, U32>, +z: T.Kept, +two: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), z), My.Fine(two, Ma.Turn(), 0, 0, vs, m)),
  +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}, +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}) -> Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), z, b, r):
  (g, f) = h
  turned.may(vs, z, m, b, r, most, g, may.strict(vs, m, r, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {My.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f)), e)

# the same for a turn that reads the answer
def turned.early(+vs: List<&2, U32>, +z: T.Kept, +two: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), z), An.Fine(two, Ma.Turn(), 0, 0, vs, m)),
  +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}, +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}, y: {Su.Early(vs, r) == True{} : Bool}) -> Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), z, b, r):
  (g, f) = h
  turned.may(vs, z, m, b, r, most, g, may.early(vs, m, r, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {An.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f), y), e)

def act.of(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  t: S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      +z = After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)
      turned.fine([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], z, two, m, b, r, most, t(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), {==}, {==})

# LAW: a turn is one step
def act(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  act.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, t)

# A turn that reads the answer
# ----------------------------

def early.of(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  y: {Su.Early(Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), r) == True{} : Bool}, t: Aw.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      turned.early([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), two, m, b, r, most, t(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), {==}, {==}, y)

def next.zero(+z: T.Kept, o: Li.Other, +r: Md.Rest, h: {Li.Other.next(o) == 0 : U32}) -> {Su.Early(Li.Vars(z, o), r) == True{} : Bool}:
  match z o:
    case T.Kept{+run, +left, +pc, +fp, +alt, +sp, +two, +acc, +m} Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      %Equal.sym(U32, next, 0, h) : {(U32.is_eq(_, 0) || Su.is.none(Md.Rest.reqs(r))) == True{} : Bool}
      {==}

# LAW: as the first turn of a dispatch
def act.fresh(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Fresh(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: Aw.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, (y, e)) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  early.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, next.zero(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o, r, y), t)

# LAW: as long as the program has said no request
def act.begins(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  q: {Su.is.none(Md.Rest.reqs(r)) == True{} : Bool}, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: Aw.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  early.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, An.or.r(U32.is_eq(Maybe.default(&2, U32, Me.At(U32, Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), Ma.Next(), 0), 1), 0), Su.is.none(Md.Rest.reqs(r)), q), t)
