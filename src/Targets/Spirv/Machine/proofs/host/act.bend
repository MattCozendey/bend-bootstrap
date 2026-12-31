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
import ../may_loose.bend as Ls
import ../may_pages.bend as Pg
import ../may_answer.bend as An
import ../answers.bend as Aw
import ../pages.bend as Pa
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

# a turn that ends the dispatch does not ask for pages of the memory, or the host gives only what the program asks for
def Silent(stop: Bool, +m2: Mm.Buffers, +most: U32) -> Data:
  Bool.pick(Data, stop, {(Su.Question(m2) && Md.Gives(most)) == False{} : Bool}, Unit)

def asks.on(stop: Bool, more: Bool, q: Bool, c: Bool, h: Bool.pick(Data, stop, {(q && c) == False{} : Bool}, Unit)) -> {((more && (U32.is_eq(Bool.pick(U32, more, Bool.pick(U32, stop, 0, 1), 0), 0) && q)) && c) == False{} : Bool}:
  match stop more q h:
    case _ False{} _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case True{} True{} False{} _:
      {==}
    case True{} True{} True{} h0:
      h0

def asks.vars(o: Li.Other, +vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +most: U32, +l: {Su.Var(vs, Ma.Left()) == left : U32}, s: Silent(stop, m2, most)) ->
  {(Su.Asks.on(vs, Li.Vars(After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), o), m2) && Md.Gives(most)) == False{} : Bool}:
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      %Equal.sym(U32, Su.Var(vs, Ma.Left()), left, l) : {((U32.is_ne(_, 0) && (U32.is_eq(T.Go.run(left, Bool.pick(U32, stop, 0, 1)), 0) && Su.Question(m2))) && Md.Gives(most)) == False{} : Bool}
      asks.on(stop, U32.is_ne(left, 0), Su.Question(m2), Md.Gives(most), s)

def asks.not(+vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +most: U32, +e: R.End(), +l: {Su.Var(vs, Ma.Left()) == left : U32}, s: Silent(stop, m2, most), h: Li.Whole(e, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2))) -> {(Su.Asks(vs, e) && Md.Gives(most)) == False{} : Bool}:
  (+o, e1) = h
  %Equal.sym(R.End(), e, Some{Me.St{Li.Vars(After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), o), m2}}, e1) : {(Su.Asks(vs, _) && Md.Gives(most)) == False{} : Bool}
  asks.vars(o, vs, left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, l, s)

# so it does not look how many pages there are, when it does not read the word 34
def looks.or(a: Bool, +b: Bool, +c: Bool, p: {a == False{} : Bool}, q: {(b && c) == False{} : Bool}) -> {((a || b) && c) == False{} : Bool}:
  match a p:
    case False{} _:
      q
    case True{} p0:
      K.ft({c == False{} : Bool}, p0)

def looks.not(+vs: List<&2, U32>, +m: Mm.Buffers, +most: U32, p: {Ls.Touches.pages(Su.Turn.touches(vs, m)) == False{} : Bool}, q: {(Su.Asks(vs, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m)) && Md.Gives(most)) == False{} : Bool}) -> {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}:
  looks.or(Ls.Touches.pages(Su.Turn.touches(vs, m)), Su.Asks(vs, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m)), Md.Gives(most), p, q)

def Same(+c: Md.Cfg, +most: U32) -> Data:
  {Su.Step(c, most) == Md.Step(c, most) : Md.Cfg}

# such a turn is one that Sure takes
def turned.may(+vs: List<&2, U32>, +z: T.Kept, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, g: T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), z), f: {Su.Turn.may(vs, m, r) == True{} : Bool}, +k: {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}, +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}) ->
  Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), z, b, r):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, 0, 0), Some{1}, e) : Li.Live(Su.Step.on(_, vs, m, 1n+b, r, most), z, b, r)
  %Equal.sym(Bool, Su.Looks(vs, m) && Md.Gives(most), False{}, k) :
    Li.Live(Su.Turn.if((Bool.not(_) || (Su.Told(m) && Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, Bool.pick(Mm.Buffers, _ && Su.First(vs), Su.Given(m, Su.Gift(Su.Rest.rounds(r)), most), m))))) && Su.Turn.may(vs, Bool.pick(Mm.Buffers, _ && Su.First(vs), Su.Given(m, Su.Gift(Su.Rest.rounds(r)), most), m), r),
      Md.Turn(1n+b, vs, Bool.pick(Mm.Buffers, _ && Su.First(vs), Su.Given(m, Su.Gift(Su.Rest.rounds(r)), most), m), r)), z, b, r)
  %Equal.sym(Bool, Su.Turn.may(vs, m, r), True{}, f) : Li.Live(Su.Turn.if(_, Md.Turn(1n+b, vs, m, r)), z, b, r)
  turned(R.Run(Ma.Turn(), 0, 0, vs, m), z, b, r, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), z, g))

# and it is the step of the model
def turned.same(+vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, f: {Su.Turn.may(vs, m, r) == True{} : Bool}, +k: {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}, +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}) ->
  Same(Md.Cfg.on{vs, m, b, r}, most):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, 0, 0), Some{1}, e) : {Su.Step.on(_, vs, m, b, r, most) == Md.Step.on(_, vs, m, b, r, most) : Md.Cfg}
  %Equal.sym(Bool, Su.Looks(vs, m) && Md.Gives(most), False{}, k) :
    {Su.Turn.if((Bool.not(_) || (Su.Told(m) && Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, Bool.pick(Mm.Buffers, _ && Su.First(vs), Su.Given(m, Su.Gift(Su.Rest.rounds(r)), most), m))))) && Su.Turn.may(vs, Bool.pick(Mm.Buffers, _ && Su.First(vs), Su.Given(m, Su.Gift(Su.Rest.rounds(r)), most), m), r),
      Md.Turn(b, vs, Bool.pick(Mm.Buffers, _ && Su.First(vs), Su.Given(m, Su.Gift(Su.Rest.rounds(r)), most), m), r)) == Md.Turn(b, vs, m, r) : Md.Cfg}
  %Equal.sym(Bool, Su.Turn.may(vs, m, r), True{}, f) : {Su.Turn.if(_, Md.Turn(b, vs, m, r)) == Md.Turn(b, vs, m, r) : Md.Cfg}
  {==}

def may.strict(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, f: {My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  An.or.l(Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) && Su.Early(vs, r), My.pages(Su.Turn.touches(vs, m), Su.Turn.two(vs), f))

def may.early(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, f: {An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}, y: {Su.Early(vs, r) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  An.or.r(Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) && Su.Early(vs, r), K.and.i(An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), Su.Early(vs, r), f, y))

def turned.fine(+vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, vs, m)),
  +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}, +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}, l: {Su.Var(vs, Ma.Left()) == left : U32}, s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{vs, m, 1n+b, r}, most)):
  (+g, +f) = h
  +z = After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)
  +f2 = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {My.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f) : {My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}}
  +k = looks.not(vs, m, most, My.none(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2),
    asks.not(vs, left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, R.Run(Ma.Turn(), 0, 0, vs, m), l, s, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), z, g)))
  +ok = may.strict(vs, m, r, f2)
  (turned.may(vs, z, m, b, r, most, g, ok, k, e), turned.same(vs, m, 1n+b, r, most, ok, k, e))

# the same for a turn that reads the answer
def turned.early(+vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), An.Fine(two, Ma.Turn(), 0, 0, vs, m)),
  +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}, +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}, l: {Su.Var(vs, Ma.Left()) == left : U32}, s: Silent(stop, m2, most), y: {Su.Early(vs, r) == True{} : Bool}) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{vs, m, 1n+b, r}, most)):
  (+g, +f) = h
  +z = After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)
  +f2 = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {An.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f) : {An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}}
  +k = looks.not(vs, m, most, An.none(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2),
    asks.not(vs, left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, R.Run(Ma.Turn(), 0, 0, vs, m), l, s, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), z, g)))
  +ok = may.early(vs, m, r, f2, y)
  (turned.may(vs, z, m, b, r, most, g, ok, k, e), turned.same(vs, m, 1n+b, r, most, ok, k, e))

def act.of(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  t: S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      turned.fine([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, t(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), {==}, {==}, {==}, s)

# LAW: a turn is one step, and the same step as in the model
def act(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(c, most)):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : K.P2(Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(_, most))
  act.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, t, s)

# A turn that reads the answer
# ----------------------------

def early.of(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  y: {Su.Early(Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), r) == True{} : Bool}, t: Aw.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      turned.early([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, t(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), {==}, {==}, {==}, s, y)

def next.zero(+z: T.Kept, o: Li.Other, +r: Md.Rest, h: {Li.Other.next(o) == 0 : U32}) -> {Su.Early(Li.Vars(z, o), r) == True{} : Bool}:
  match z o:
    case T.Kept{+run, +left, +pc, +fp, +alt, +sp, +two, +acc, +m} Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      %Equal.sym(U32, next, 0, h) : {(U32.is_eq(_, 0) || Su.is.none(Md.Rest.reqs(r))) == True{} : Bool}
      {==}

# LAW: as the first turn of a dispatch
def act.fresh(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Fresh(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: Aw.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(c, most)):
  (+o, (y, e)) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : K.P2(Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(_, most))
  early.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, next.zero(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o, r, y), t, s)

# LAW: as long as the program has said no request
def act.begins(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  q: {Su.is.none(Md.Rest.reqs(r)) == True{} : Bool}, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: Aw.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(c, most)):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : K.P2(Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(_, most))
  early.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, An.or.r(U32.is_eq(Maybe.default(&2, U32, Me.At(U32, Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), Ma.Next(), 0), 1), 0), Su.is.none(Md.Rest.reqs(r)), q), t, s)

# A turn that looks how many pages there are
# ------------------------------------------

# the buffers of the turn: the host gave pages, or not
def More(+m: Mm.Buffers, +u: Mm.Buffers, +most: U32) -> Data:
  Either<&2, &2, {u == m : Mm.Buffers}, Sigma<&2, &2, Nat, g => {u == Su.Given(m, g, most) : Mm.Buffers}>>

# the step from c on is a turn from the buffers u on, or it goes bad
def Seen(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Data:
  Sigma<&2, &2, Li.Other, o => Sigma<&2, &2, Bool, ok => K.P2({c == Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r} : Md.Cfg},
    {Su.Step(c, most) == Su.Turn.if(ok, Md.Turn(b, Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), u, r)) : Md.Cfg})>>

def more.if(b: Bool, +m: Mm.Buffers, +g: Nat, +most: U32) -> More(m, Bool.pick(Mm.Buffers, b, Su.Given(m, g, most), m), most):
  match b:
    case True{}:
      Inr{(g, {==})}
    case False{}:
      Inl{{==}}

# what a turn from the buffers u on gives
def Takes(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Type:
  @+stop: Bool -> @+pc2: U32 -> @+fp2: U32 -> @+alt2: U32 -> @+sp2: U32 -> @+acc2: U32 -> @+m2: Mm.Buffers -> Pa.step_Turns(two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)

def looks.fits(a: Bool, +b: Bool, +c: Bool, p: {b == True{} : Bool}, q: {c == True{} : Bool}) -> {(a || (b && c)) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.and.i(b, c, p, q)

def turned.looks(+vs: List<&2, U32>, +z: T.Kept, +m: Mm.Buffers, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eu: {Su.Turn.sees(vs, m, r, most) == u : Mm.Buffers}, g: T.Is(R.Run(Ma.Turn(), 0, 0, vs, u), z), +f: {Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) == True{} : Bool}, k: {Su.Told(m) == True{} : Bool},
  +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}) -> Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), z, b, r):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, 0, 0), Some{1}, e) : Li.Live(Su.Step.on(_, vs, m, 1n+b, r, most), z, b, r)
  %Equal.sym(Mm.Buffers, Su.Turn.sees(vs, m, r, most), u, eu) : Li.Live(Su.Turn.on(vs, m, _, 1n+b, r, most), z, b, r)
  %Equal.sym(Bool, Su.Turn.fits(vs, m, u, most) && Su.Turn.may(vs, u, r), True{}, K.and.i(Su.Turn.fits(vs, m, u, most), Su.Turn.may(vs, u, r),
    looks.fits(Bool.not(Su.Looks(vs, m) && Md.Gives(most)), Su.Told(m), Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), k, f),
    An.or.l(Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) && Su.Early(vs, r), f))) : Li.Live(Su.Turn.if(_, Md.Turn(1n+b, vs, u, r)), z, b, r)
  turned(R.Run(Ma.Turn(), 0, 0, vs, u), z, b, r, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, u), z, g))

def looks.end(+vs: List<&2, U32>, +z: T.Kept, +two: U32, +m: Mm.Buffers, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, eu: {Su.Turn.sees(vs, m, r, most) == u : Mm.Buffers}, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, u), z), Pg.Fine(two, Ma.Turn(), 0, 0, vs, u)), k: {Su.Told(m) == True{} : Bool},
  +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}, +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}) -> Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), z, b, r):
  (g, f) = h
  turned.looks(vs, z, m, u, b, r, most, eu, g, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {Pg.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, u)) == True{} : Bool}; f), k, e)

def act.looks.of(o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +k: {Su.Told(m) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, u => More(m, u, most) & Seen(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Takes(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, left, two, pc, fp, alt, sp, acc, u, b, r, most)>:
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      +vs : List<&2, U32> = [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]
      +v = Su.Turn.sees(vs, m, r, most)
      (v, (more.if((Su.Looks(vs, m) && Md.Gives(most)) && Su.First(vs), m, Su.Gift(Su.Rest.rounds(r)), most), ((Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, (Su.Turn.fits(vs, m, v, most) && Su.Turn.may(vs, v, r), ({==}, {==}))),
        +stop => +pc2 => +fp2 => +alt2 => +sp2 => +acc2 => +m2 => t =>
          looks.end(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), two, m, v, b, r, most, {==}, t(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), k, {==}, {==}))))

# LAW: such a turn finds the pages that there were, or more of them
def act.looks(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), k: {Su.Told(m) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, u => More(m, u, most) & Seen(c, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Takes(c, left, two, pc, fp, alt, sp, acc, u, b, r, most)>:
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Sigma<&2, &1, Mm.Buffers, u => More(m, u, most) & Seen(_, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Takes(_, left, two, pc, fp, alt, sp, acc, u, b, r, most)>
  act.looks.of(o, left, two, pc, fp, alt, sp, acc, m, b, r, most, k)

def and.no(a: Bool, +c: Bool, h: {c == False{} : Bool}) -> {(a && c) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def turned.pages(+vs: List<&2, U32>, +two: U32, +z: T.Kept, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), z), Pg.Fine(two, Ma.Turn(), 0, 0, vs, m)), +k: {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool},
  +e: {Me.At(U32, vs, 0, 0) == Some{1} : Maybe<&2, U32>}, +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{vs, m, 1n+b, r}, most), z, b, r), Same(Md.Cfg.on{vs, m, 1n+b, r}, most)):
  (g, f) = h
  +ok = An.or.l(Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) && Su.Early(vs, r),
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {Pg.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f))
  (turned.may(vs, z, m, b, r, most, g, ok, k, e), turned.same(vs, m, 1n+b, r, most, ok, k, e))

# LAW: when the host gives only what the program asks for, it finds those that there were
def pages.of(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  t: Pa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), n: {Md.Gives(most) == False{} : Bool}) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      +vs : List<&2, U32> = [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]
      turned.pages(vs, two, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most, t(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), and.no(Su.Looks(vs, m), Md.Gives(most), n), {==}, {==})

def act.pages(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: Pa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), n: {Md.Gives(most) == False{} : Bool}) -> K.P2(Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(c, most)):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : K.P2(Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(_, most))
  pages.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, t, n)
