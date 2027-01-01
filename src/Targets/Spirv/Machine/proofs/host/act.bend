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
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/numop.bend as Q
import ./rest.bend as Re
import ./live.bend as Li
import ./low.bend as Lo
import ./over.bend as Ov
import ./sure.bend as Su
import ../may.bend as My
import ../may_loose.bend as Ls
import ../may_pages.bend as Pg
import ../may_arrays.bend as Ar
import ../arrays.bend as Aa
import ../may_start.bend as Bo
import ../starts.bend as Be
import ../may_answer.bend as An
import ../answers.bend as Aw
import ../pages.bend as Pa
import ../together.bend as Tg

# Steps of the model
# ==================

# what the end of a dispatch leaves, and what the host then does for the status st with a and n
def Served(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, -r: Md.Rest, -most: U32, -st: U32, -a: U32, -n: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m5 => K.P2({Su.Step(c, most) == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg}, K.P2(Ov.Kept(m5, pc, fp, alt, sp, acc), Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)))>

def over.of(+m: Mm.Buffers, +o: Li.Other, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, +most: U32, +st: U32, +a: U32, +n: U32, e: Ov.Ends(m, pc, fp, alt, sp, acc), s: Ov.Reads(m, 0, 0, st), i: Ov.Reads(m, 0, 3, a), j: Ov.Reads(m, 0, 4, n)) ->
  Served(Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, m, pc, fp, alt, sp, acc, r, most, st, a, n):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      (+m5, e1) = e
      (+h, +l) = e1
      (m5, ((%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, [0, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), Some{Me.St{[0, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m5}},
          Re.saves(0, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, m, m5, h)) : {Su.Over(_, r, most) == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg};
        %Equal.sym(U32, Sv.Spirv.control(m5, 0), st, Lo.control(m5, 0, st, Ov.low(m, m5, pc, fp, alt, sp, acc, 0, st, l, {==}, s))) : {Su.After(_, Sv.Spirv.control(m5, 3), Md.Serve(_, m5, Sv.Spirv.control(m5, 3), Sv.Spirv.control(m5, 4), r, most), most) == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg};
        %Equal.sym(U32, Sv.Spirv.control(m5, 3), a, Lo.control(m5, 3, a, Ov.low(m, m5, pc, fp, alt, sp, acc, 3, a, l, {==}, i))) : {Su.After(st, _, Md.Serve(st, m5, _, Sv.Spirv.control(m5, 4), r, most), most) == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg};
        %Equal.sym(U32, Sv.Spirv.control(m5, 4), n, Lo.control(m5, 4, n, Ov.low(m, m5, pc, fp, alt, sp, acc, 4, n, l, {==}, j))) : {Su.After(st, a, Md.Serve(st, m5, a, _, r, most), most) == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg};
        {==}), (Ov.saved(m, pc, fp, alt, sp, acc, m5, h), l)))

# LAW: when the machine stops, the host serves
def over(-c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, +most: U32, +st: U32, +a: U32, +n: U32, g: Lo.Big(m), l: Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, r), s: Ov.Reads(m, 0, 0, st), i: Ov.Reads(m, 0, 3, a), j: Ov.Reads(m, 0, 4, n)) ->
  Served(c, m, pc, fp, alt, sp, acc, r, most, st, a, n):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, e) : Served(_, m, pc, fp, alt, sp, acc, r, most, st, a, n)
  over.of(m, o, left, pc, fp, alt, sp, two, acc, b, r, most, st, a, n, Ov.ends(m, pc, fp, alt, sp, acc, g), s, i, j)

# LAW: and when the machine asked nothing, the next dispatch is there, but no turn of it may read an answer
def late.vars(z: T.Kept, o: Li.Other, +b: Nat, +r: Md.Rest) -> Li.Live(Su.Late(Md.Cfg.on{Li.Vars(z, o), Li.Mem(z), b, r}), z, b, r):
  match z o:
    case T.Kept{+run, +left, +pc, +fp, +alt, +sp, +two, +acc, +m} Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      (Li.Other{1, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, {==})

def idle(gives: Bool, +c: Md.Cfg, +z: T.Kept, +b: Nat, +r: Md.Rest, l: Li.Live(c, z, b, r)) -> Li.Live(Su.Idle(gives, c), z, b, r):
  match gives:
    case False{}:
      l
    case True{}:
      (+o, e) = l
      %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(z, o), Li.Mem(z), b, r}, e) : Li.Live(Su.Late(_), z, b, r)
      late.vars(z, o, b, r)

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

def asks.on(stop: Bool, more: Bool, q: Bool, c: Bool, l: {(c && Bool.not(more)) == False{} : Bool}, h: Bool.pick(Data, stop, {(q && c) == False{} : Bool}, Unit)) -> {((U32.is_eq(Bool.pick(U32, more, Bool.pick(U32, stop, 0, 1), 0), 0) && q) && c) == False{} : Bool}:
  match stop more q c l h:
    case False{} True{} _ _ _ _:
      {==}
    case True{} True{} False{} _ _ _:
      {==}
    case True{} True{} True{} _ _ h0:
      h0
    case _ False{} False{} _ _ _:
      {==}
    case _ False{} True{} False{} _ _:
      {==}
    case _ False{} True{} True{} l0 _:
      l0

# there is one more turn, or the host gives only what the program asks for
def Long(+left: U32, +most: U32) -> Data:
  {(Md.Shared(most) && U32.is_eq(left, 0)) == False{} : Bool}

def long.more(a: Bool, +c: Bool, h: {(c && a) == False{} : Bool}) -> {(c && Bool.not(Bool.not(a))) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      h

def and.cut(a: Bool, h: {(a && True{}) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def long.gives(a: Bool, +most: U32, h: {(Md.Shared(most) && a) == False{} : Bool}) -> {(Md.Gives(most) && a) == False{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Bool, Md.Gives(most), False{}, Md.gives.not(most, and.cut(Md.Shared(most), h))) : {(_ && True{}) == False{} : Bool}
      {==}
    case False{}:
      K.and.f(Md.Gives(most))

def asks.vars(o: Li.Other, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +most: U32, l: Long(left, most), s: Silent(stop, m2, most)) ->
  {(Su.Asks.of(Some{Me.St{Li.Vars(After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), o), m2}}) && Md.Gives(most)) == False{} : Bool}:
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      asks.on(stop, U32.is_ne(left, 0), Su.Question(m2), Md.Gives(most), long.more(U32.is_eq(left, 0), Md.Gives(most), long.gives(U32.is_eq(left, 0), most, l)), s)

def asks.not(+left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +most: U32, +e: R.End(), l: Long(left, most), s: Silent(stop, m2, most), h: Li.Whole(e, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2))) -> {(Su.Asks.of(e) && Md.Gives(most)) == False{} : Bool}:
  (+o, e1) = h
  %Equal.sym(R.End(), e, Some{Me.St{Li.Vars(After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), o), m2}}, e1) : {(Su.Asks.of(_) && Md.Gives(most)) == False{} : Bool}
  asks.vars(o, left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, l, s)

# so it does not look how many pages there are, when it does not read the word 34
def looks.or(a: Bool, +b: Bool, +c: Bool, p: {a == False{} : Bool}, q: {(b && c) == False{} : Bool}) -> {((a || b) && c) == False{} : Bool}:
  match a p:
    case False{} _:
      q
    case True{} p0:
      K.ft({c == False{} : Bool}, p0)

def looks.not(+vs: List<&2, U32>, +m: Mm.Buffers, +most: U32, p: {Ls.Touches.pages(Su.Turn.touches(vs, m)) == False{} : Bool}, q: {(Su.Asks(vs, m) && Md.Gives(most)) == False{} : Bool}) -> {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}:
  looks.or(Ls.Touches.pages(Su.Turn.touches(vs, m)), Su.Asks(vs, m), Md.Gives(most), p, q)

def Same(+c: Md.Cfg, +most: U32) -> Data:
  {Su.Step(c, most) == Su.Free(c, most) : Md.Cfg}

# such a turn is one that Sure takes, and it is the step of the model
def and.no(a: Bool, +c: Bool, h: {c == False{} : Bool}) -> {(a && c) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def no.and(a: Bool, +c: Bool, h: {a == False{} : Bool}) -> {(a && c) == False{} : Bool}:
  match a h:
    case True{} h0:
      K.ft({c == False{} : Bool}, h0)
    case False{} _:
      {==}

def counts.not(+vs: List<&2, U32>, +m: Mm.Buffers, +most: U32, h: {(Ls.Touches.arrays(Su.Turn.touches(vs, m)) && Md.Gives(most)) == False{} : Bool}) -> {Su.Turn.counts(vs, m, most) == True{} : Bool}:
  %Equal.sym(Bool, Ls.Touches.arrays(Su.Turn.touches(vs, m)) && Md.Gives(most), False{}, h) : {(Bool.not(_) || Su.Counted(Mm.Buffers.at(m, 2), Sv.Spirv.control(m, 38))) == True{} : Bool}
  {==}

def on.same(+vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, f: {Su.Turn.may(vs, m, r) == True{} : Bool}, +k: {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}, +n: {Su.Turn.counts(vs, m, most) == True{} : Bool}) -> {Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), b, r, most) == Md.Turn(b, vs, m, r) : Md.Cfg}:
  %Equal.sym(Bool, Su.Looks(vs, m) && Md.Gives(most), False{}, k) :
    {Su.Turn.if(((Bool.not(_) || (Su.Told(m) && (Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m))) && Su.Turn.dry(vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m), most)))) && Su.Turn.counts(vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m), most))
      && Su.Turn.may(vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m), r), Md.Turn(b, vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m), r)) == Md.Turn(b, vs, m, r) : Md.Cfg}
  %Equal.sym(Bool, Su.Turn.counts(vs, m, most), True{}, n) : {Su.Turn.if(_ && Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) == Md.Turn(b, vs, m, r) : Md.Cfg}
  %Equal.sym(Bool, Su.Turn.may(vs, m, r), True{}, f) : {Su.Turn.if(_, Md.Turn(b, vs, m, r)) == Md.Turn(b, vs, m, r) : Md.Cfg}
  {==}

# From the variables vs on: it comes to z, and it is a turn of the model
def Turned(+vs: List<&2, U32>, +z: T.Kept, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Data:
  K.P2(Li.Live(Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), 1n+b, r, most), z, b, r), {Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), 1n+b, r, most) == Md.Turn(1n+b, vs, m, r) : Md.Cfg})

def turned.may(+vs: List<&2, U32>, +z: T.Kept, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, g: T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), z), f: {Su.Turn.may(vs, m, r) == True{} : Bool}, +k: {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}, +n: {Su.Turn.counts(vs, m, most) == True{} : Bool}) -> Turned(vs, z, m, b, r, most):
  +e = {on.same(vs, m, 1n+b, r, most, f, k, n) : {Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), 1n+b, r, most) == Md.Turn(1n+b, vs, m, r) : Md.Cfg}}
  ((%Equal.sym(Md.Cfg, Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), 1n+b, r, most), Md.Turn(1n+b, vs, m, r), e) : Li.Live(_, z, b, r);
    turned(R.Run(Ma.Turn(), 0, 0, vs, m), z, b, r, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), z, g))), e)

# The step from a last turn is that of a turn with one more to come, and then the machine stops
def Goes(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Type:
  @+l: U32 -> Long(l, most) -> Turned(Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), After(l, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most)

def stops.vars(o: Li.Other, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest) ->
  Li.Live(Su.Stop(Md.Cfg.on{Li.Vars(After(1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), o), m2, b, r}), After(0, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      (Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, {==})

def stops(+c: Md.Cfg, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, h: Li.Live(c, After(1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)) -> Li.Live(Su.Stop(c), After(0, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, e) = h
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(After(1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), o), m2, b, r}, e) : Li.Live(Su.Stop(_), After(0, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  stops.vars(o, two, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r)

def left.zero(+left: U32, +c: Bool, h: {(c && U32.is_eq(left, 0)) == True{} : Bool}) -> {left == 0 : U32}:
  Q.eq.of(left, 0, K.and.r(c, U32.is_eq(left, 0), h))

def step.short(+o: Li.Other, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: Turned(Li.Vars(T.Kept{1, 1, pc, fp, alt, sp, two, acc, m}, o), After(1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most)) ->
  K.P2(Li.Live(Su.Turns.on(True{}, Li.Vars(T.Kept{1, 1, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r, most), After(0, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), {Su.Turns.on(True{}, Li.Vars(T.Kept{1, 1, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r, most) == Su.Shut(True{}, Md.Turn(1n+b, Li.Vars(T.Kept{1, 1, pc, fp, alt, sp, two, acc, m}, o), m, r)) : Md.Cfg}):
  (l, e) = h
  +vs = {Li.Vars(T.Kept{1, 1, pc, fp, alt, sp, two, acc, m}, o) : List<&2, U32>}
  (stops(Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), 1n+b, r, most), two, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, l), Equal.cong(Md.Cfg, Md.Cfg, c => Su.Stop(c), Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), 1n+b, r, most), Md.Turn(1n+b, vs, m, r), e))

def step.if(short: Bool, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {(Md.Shared(most) && U32.is_eq(left, 0)) == short : Bool},
  h: Goes(Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most)) ->
  K.P2(Li.Live(Su.Turns.on(short, Su.Full(short, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]), m, 1n+b, r, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r),
    {Su.Turns.on(short, Su.Full(short, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]), m, 1n+b, r, most) == Su.Shut(short, Md.Turn(1n+b, Su.Full(short, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]), m, r)) : Md.Cfg}):
  match short:
    case False{}:
      h(left)(e)
    case True{}:
      %Equal.sym(U32, left, 0, left.zero(left, Md.Shared(most), e)) :
        K.P2(Li.Live(Su.Turns.on(True{}, Su.Full(True{}, [1, _, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]), m, 1n+b, r, most), After(_, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r),
          {Su.Turns.on(True{}, Su.Full(True{}, [1, _, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]), m, 1n+b, r, most) == Su.Shut(True{}, Md.Turn(1n+b, Su.Full(True{}, [1, _, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]), m, r)) : Md.Cfg})
      step.short(Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, h(1)(and.no(Md.Shared(most), False{}, {==})))

def step.of(o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: Goes(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most)) ->
  K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      step.if(Md.Shared(most) && U32.is_eq(left, 0), next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, {==}, h)

def Pages.may(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m))

def Arrays.may(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m))

def Answer.may(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest) -> Bool:
  An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) && Su.Early(vs, r)

def Start.may(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Bo.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m))

def may.pages(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, f: {Pages.may(vs, m) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  An.or.l(Pages.may(vs, m), Arrays.may(vs, m) || (Answer.may(vs, m, r) || Start.may(vs, m)), f)

def may.strict(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, f: {My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  may.pages(vs, m, r, My.pages(Su.Turn.touches(vs, m), Su.Turn.two(vs), f))

def may.arrays(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, f: {Arrays.may(vs, m) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  An.or.r(Pages.may(vs, m), Arrays.may(vs, m) || (Answer.may(vs, m, r) || Start.may(vs, m)), An.or.l(Arrays.may(vs, m), Answer.may(vs, m, r) || Start.may(vs, m), f))

def may.early(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, f: {An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}, y: {Su.Early(vs, r) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  An.or.r(Pages.may(vs, m), Arrays.may(vs, m) || (Answer.may(vs, m, r) || Start.may(vs, m)), An.or.r(Arrays.may(vs, m), Answer.may(vs, m, r) || Start.may(vs, m), An.or.l(Answer.may(vs, m, r), Start.may(vs, m), K.and.i(An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)), Su.Early(vs, r), f, y))))

def may.start(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, f: {Start.may(vs, m) == True{} : Bool}) -> {Su.Turn.may(vs, m, r) == True{} : Bool}:
  An.or.r(Pages.may(vs, m), Arrays.may(vs, m) || (Answer.may(vs, m, r) || Start.may(vs, m)), An.or.r(Arrays.may(vs, m), Answer.may(vs, m, r) || Start.may(vs, m), An.or.r(Answer.may(vs, m, r), Start.may(vs, m), f)))

def turned.fine(+vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, vs, m)),
  +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}, l: Long(left, most), s: Silent(stop, m2, most)) -> Turned(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most):
  (+g, +f) = h
  +f2 = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {My.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f) : {My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}}
  +k = looks.not(vs, m, most, My.none(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2), asks.not(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, R.Run(Ma.Turn(), 0, 0, vs, m), l, s, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), g)))
  turned.may(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most, g, may.strict(vs, m, r, f2), k, counts.not(vs, m, most, no.and(Ls.Touches.arrays(Su.Turn.touches(vs, m)), Md.Gives(most), My.none.arrays(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2))))

def turned.early(+vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), An.Fine(two, Ma.Turn(), 0, 0, vs, m)),
  +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}, l: Long(left, most), s: Silent(stop, m2, most), y: {Su.Early(vs, r) == True{} : Bool}) -> Turned(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most):
  (+g, +f) = h
  +f2 = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {An.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f) : {An.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}}
  +k = looks.not(vs, m, most, An.none(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2), asks.not(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, R.Run(Ma.Turn(), 0, 0, vs, m), l, s, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), g)))
  turned.may(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most, g, may.early(vs, m, r, f2, y), k, counts.not(vs, m, most, no.and(Ls.Touches.arrays(Su.Turn.touches(vs, m)), Md.Gives(most), An.none.arrays(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2))))

def turned.start(+vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Bo.Fine(two, Ma.Turn(), 0, 0, vs, m)),
  +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}, l: Long(left, most), s: Silent(stop, m2, most)) -> Turned(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most):
  (+g, +f) = h
  +f2 = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {Bo.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f) : {Bo.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}}
  +k = looks.not(vs, m, most, Bo.none(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2), asks.not(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, R.Run(Ma.Turn(), 0, 0, vs, m), l, s, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), g)))
  turned.may(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most, g, may.start(vs, m, r, f2), k, counts.not(vs, m, most, no.and(Ls.Touches.arrays(Su.Turn.touches(vs, m)), Md.Gives(most), Bo.none.arrays(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2))))

def act.of(o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, t: S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      step.of(Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, +l => long =>
        turned.fine([1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], l, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, t(1)(l)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), {==}, long, s))

# LAW: a turn is one step, and no rule stops it
def act(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(c, most)):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : K.P2(Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(_, most))
  act.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, t, s)

# A turn that reads the answer
# ----------------------------

def early.of(o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, y: {Su.Early(Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), r) == True{} : Bool}, t: Aw.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      step.of(Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, +l => long =>
        turned.early([1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], l, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, t(1)(l)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), {==}, long, s, y))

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

# A turn of the start of a program
# --------------------------------

def start.of(o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, t: Be.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      step.of(Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, +l => long =>
        turned.start([1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], l, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, t(1)(l)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), {==}, long, s))

# LAW: it may write the words 52 and 53
def act.start(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: Be.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most)) -> K.P2(Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(c, most)):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : K.P2(Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(_, most))
  start.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, t, s)

# A turn that looks how many pages there are
# ------------------------------------------

# the buffers of the turn: the host gave pages, or not
def More(+m: Mm.Buffers, +u: Mm.Buffers, +most: U32) -> Data:
  Either<&2, &2, {u == m : Mm.Buffers}, Sigma<&2, &2, Nat, g => {u == Su.Given(m, g, most) : Mm.Buffers}>>

# the step from c on is a turn from the buffers u on, or it goes bad
def Seen(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Data:
  Sigma<&2, &2, Li.Other, o => Sigma<&2, &2, Bool, ok => K.P2({c == Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r} : Md.Cfg},
    {Su.Step(c, most) == Su.Shut(Md.Shared(most) && U32.is_eq(left, 0), Su.Turn.if(ok, Md.Turn(b, Su.Full(Md.Shared(most) && U32.is_eq(left, 0), Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o)), u, r))) : Md.Cfg})>>

def more.if(b: Bool, +m: Mm.Buffers, +g: Nat, +most: U32) -> More(m, Bool.pick(Mm.Buffers, b, Su.Given(m, g, most), m), most):
  match b:
    case True{}:
      Inr{(g, {==})}
    case False{}:
      Inl{{==}}

# a turn that ends the dispatch, as one that asks does, does not read how many pages there are
def Dry(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  match stop:
    case True{}:
      Aa.step_Turns(two, pc, fp, alt, sp, acc, u, True{}, pc2, fp2, alt2, sp2, acc2, m2)
    case False{}:
      Unit

# what a turn from the buffers u on gives
def Takes(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Type:
  @+stop: Bool -> @+pc2: U32 -> @+fp2: U32 -> @+alt2: U32 -> @+sp2: U32 -> @+acc2: U32 -> @+m2: Mm.Buffers -> Pa.step_Turns(two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Dry(two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)

def looks.fits(a: Bool, +b: Bool, +c: Bool, p: {b == True{} : Bool}, q: {c == True{} : Bool}) -> {(a || (b && c)) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.and.i(b, c, p, q)

def turned.looks(+vs: List<&2, U32>, +z: T.Kept, +two: U32, +m: Mm.Buffers, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eu: {Su.Turn.sees(vs, m, r, most) == u : Mm.Buffers}, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, u), z), Pg.Fine(two, Ma.Turn(), 0, 0, vs, u)), k: {Su.Told(m) == True{} : Bool}, +dr: {Su.Turn.dry(vs, u, most) == True{} : Bool},
  +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}) -> Li.Live(Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), 1n+b, r, most), z, b, r):
  (g, f1) = h
  +f = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {Pg.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, u)) == True{} : Bool}; f1) : {Pages.may(vs, u) == True{} : Bool}}
  %Equal.sym(Mm.Buffers, Su.Turn.sees(vs, m, r, most), u, eu) : Li.Live(Su.Turn.on(vs, m, _, 1n+b, r, most), z, b, r)
  %Equal.sym(Bool, Su.Turn.fits(vs, m, u, most) && Su.Turn.may(vs, u, r), True{}, K.and.i(Su.Turn.fits(vs, m, u, most), Su.Turn.may(vs, u, r),
    K.and.i(Su.Turn.told(vs, m, u, most), Su.Turn.counts(vs, u, most), looks.fits(Bool.not(Su.Looks(vs, m) && Md.Gives(most)), Su.Told(m), Pages.may(vs, u) && Su.Turn.dry(vs, u, most), k, K.and.i(Pages.may(vs, u), Su.Turn.dry(vs, u, most), f, dr)),
      counts.not(vs, u, most, no.and(Ls.Touches.arrays(Su.Turn.touches(vs, u)), Md.Gives(most), Pg.none.arrays(Su.Turn.touches(vs, u), Su.Turn.two(vs), f)))),
    may.pages(vs, u, r, f))) : Li.Live(Su.Turn.if(_, Md.Turn(1n+b, vs, u, r)), z, b, r)
  turned(R.Run(Ma.Turn(), 0, 0, vs, u), z, b, r, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, u), z, g))

def dry.or(a: Bool, +c: Bool, h: {a == False{} : Bool}) -> {Bool.not(a && c) == True{} : Bool}:
  match a h:
    case True{} h0:
      K.ft({Bool.not(c) == True{} : Bool}, h0)
    case False{} _:
      {==}

def dry.right(+a: Bool, +c: Bool, h: {c == False{} : Bool}) -> {Bool.not(a && c) == True{} : Bool}:
  %Equal.sym(Bool, a && c, False{}, and.no(a, c, h)) : {Bool.not(_) == True{} : Bool}
  {==}

def turned.dry(stop: Bool, +vs: List<&2, U32>, +left: U32, +two: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +u: Mm.Buffers, +most: U32, l: Long(left, most), g: T.Is(R.Run(Ma.Turn(), 0, 0, vs, u), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)),
  f: Bool.pick(Data, stop, {Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) == True{} : Bool}, Unit)) -> {Su.Turn.dry(vs, u, most) == True{} : Bool}:
  match stop g f:
    case True{} _ +f0:
      dry.right(Su.Asks(vs, u) && Md.Gives(most), Ls.Touches.pages(Su.Turn.touches(vs, u)), Ar.none(Su.Turn.touches(vs, u), Su.Turn.two(vs), f0))
    case False{} g0 _:
      dry.or(Su.Asks(vs, u) && Md.Gives(most), Ls.Touches.pages(Su.Turn.touches(vs, u)), asks.not(left, two, False{}, pc2, fp2, alt2, sp2, acc2, m2, most, R.Run(Ma.Turn(), 0, 0, vs, u), l, Unit{}, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, u), After(left, two, False{}, pc2, fp2, alt2, sp2, acc2, m2), g0)))

def dry.of(stop: Bool, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +w0: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +l: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, h: Dry(two, pc, fp, alt, sp, acc, v, stop, pc2, fp2, alt2, sp2, acc2, m2)) ->
  Bool.pick(Data, stop, {Ar.Touches.may(two, Su.Turn.touches([1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], v)) == True{} : Bool}, Unit):
  match stop h:
    case True{} h0:
      +vs : List<&2, U32> = [1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, vs, v), After(l, two, True{}, pc2, fp2, alt2, sp2, acc2, m2)), Ar.Fine(two, Ma.Turn(), 0, 0, vs, v), h0(1)(l)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm))
    case False{} _:
      Unit{}

def long.pick(short: Bool, +left: U32, +most: U32, e: {(Md.Shared(most) && U32.is_eq(left, 0)) == short : Bool}) -> Long(Bool.pick(U32, short, 1, left), most):
  match short e:
    case True{} _:
      and.no(Md.Shared(most), False{}, {==})
    case False{} e0:
      e0

# in a dispatch with l turns behind this one
def Looks.at(+o: Li.Other, +left: U32, +l: U32, +short: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => More(m, u, most) & Hp.Ex(Bool, ok => {Su.Turns.on(short, Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r, most) == Su.Shut(short, Su.Turn.if(ok, Md.Turn(1n+b, Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), u, r))) : Md.Cfg}) &
    (@+stop: Bool -> @+pc2: U32 -> @+fp2: U32 -> @+alt2: U32 -> @+sp2: U32 -> @+acc2: U32 -> @+m2: Mm.Buffers -> Pa.step_Turns(two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Dry(two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Li.Live(Su.Turns.on(short, Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r))>

def shut.live(short: Bool, +c: Md.Cfg, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {(Md.Shared(most) && U32.is_eq(left, 0)) == short : Bool}, h: Li.Live(c, After(Bool.pick(U32, short, 1, left), two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)) -> Li.Live(Su.Shut(short, c), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match short:
    case False{}:
      h
    case True{}:
      %Equal.sym(U32, left, 0, left.zero(left, Md.Shared(most), e)) : Li.Live(Su.Stop(c), After(_, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
      stops(c, two, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, h)

def looks.at(o: Li.Other, +left: U32, +short: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {(Md.Shared(most) && U32.is_eq(left, 0)) == short : Bool}, +k: {Su.Told(m) == True{} : Bool}) -> Looks.at(o, left, Bool.pick(U32, short, 1, left), short, two, pc, fp, alt, sp, acc, m, b, r, most):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      +l = Bool.pick(U32, short, 1, left)
      +vs : List<&2, U32> = [1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]
      +v = Su.Turn.sees(vs, m, r, most)
      (v, (more.if(Su.Looks(vs, m) && Md.Gives(most), m, Su.Gift(m, Su.Blind(vs, m), r), most), ((Su.Turn.fits(vs, m, v, most) && Su.Turn.may(vs, v, r), {==}),
        +stop => +pc2 => +fp2 => +alt2 => +sp2 => +acc2 => +m2 => t => dr =>
          +g = {t(1)(l)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm) : K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, v), After(l, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Pg.Fine(two, Ma.Turn(), 0, 0, vs, v))}
          shut.live(short, Su.Turn.on(vs, m, v, 1n+b, r, most), left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, e, turned.looks(vs, After(l, two, stop, pc2, fp2, alt2, sp2, acc2, m2), two, m, v, b, r, most, {==}, g, k,
            turned.dry(stop, vs, l, two, pc2, fp2, alt2, sp2, acc2, m2, v, most, long.pick(short, left, most, e), K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, vs, v), After(l, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Pg.Fine(two, Ma.Turn(), 0, 0, vs, v), g),
              dry.of(stop, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, l, two, pc, fp, alt, sp, acc, v, pc2, fp2, alt2, sp2, acc2, m2, dr)), {==})))))

def Found(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => More(m, u, most) & Seen(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Takes(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, left, two, pc, fp, alt, sp, acc, u, b, r, most)>

def full.vars(o: Li.Other, short: Bool, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> {Su.Full(short, Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o)) == Li.Vars(T.Kept{1, Bool.pick(U32, short, 1, left), pc, fp, alt, sp, two, acc, m}, o) : List<&2, U32>}:
  match o short:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm} True{}:
      {==}
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm} False{}:
      {==}

def step.vars(o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) ->
  {Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, most) == Su.Turns.on(Md.Shared(most) && U32.is_eq(left, 0), Su.Full(Md.Shared(most) && U32.is_eq(left, 0), Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o)), m, b, r, most) : Md.Cfg}:
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      {==}

def looks.up(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: Looks.at(o, left, Bool.pick(U32, Md.Shared(most) && U32.is_eq(left, 0), 1, left), Md.Shared(most) && U32.is_eq(left, 0), two, pc, fp, alt, sp, acc, m, b, r, most)) -> Found(o, left, two, pc, fp, alt, sp, acc, m, b, r, most):
  (+u, (a, ((+ok, +e), f))) = h
  +s = {Md.Shared(most) && U32.is_eq(left, 0) : Bool}
  +l = Bool.pick(U32, s, 1, left)
  +c : Md.Cfg = Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}
  +q = {Equal.trans(Md.Cfg, Su.Step(c, most), Su.Turns.on(s, Su.Full(s, Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o)), m, 1n+b, r, most), Su.Turns.on(s, Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r, most), step.vars(o, left, two, pc, fp, alt, sp, acc, m, 1n+b, r, most),
    Equal.cong(List<&2, U32>, Md.Cfg, vs => Su.Turns.on(s, vs, m, 1n+b, r, most), Su.Full(s, Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o)), Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), full.vars(o, s, left, two, pc, fp, alt, sp, acc, m))) : {Su.Step(c, most) == Su.Turns.on(s, Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r, most) : Md.Cfg}}
  (u, (a, ((o, (ok, ({==}, %Equal.sym(List<&2, U32>, Su.Full(s, Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o)), Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), full.vars(o, s, left, two, pc, fp, alt, sp, acc, m)) : {Su.Step(c, most) == Su.Shut(s, Su.Turn.if(ok, Md.Turn(1n+b, _, u, r))) : Md.Cfg};
      Equal.trans(Md.Cfg, Su.Step(c, most), Su.Turns.on(s, Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r, most), Su.Shut(s, Su.Turn.if(ok, Md.Turn(1n+b, Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), u, r))), q, e)))),
    +stop => +pc2 => +fp2 => +alt2 => +sp2 => +acc2 => +m2 => t => dr =>
      %Equal.sym(Md.Cfg, Su.Step(c, most), Su.Turns.on(s, Li.Vars(T.Kept{1, l, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r, most), q) : Li.Live(_, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r);
      f(stop)(pc2)(fp2)(alt2)(sp2)(acc2)(m2)(t)(dr))))

def act.looks.of(+o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +k: {Su.Told(m) == True{} : Bool}) -> Found(o, left, two, pc, fp, alt, sp, acc, m, b, r, most):
  looks.up(o, left, two, pc, fp, alt, sp, acc, m, b, r, most, looks.at(o, left, Md.Shared(most) && U32.is_eq(left, 0), two, pc, fp, alt, sp, acc, m, b, r, most, {==}, k))

# LAW: such a turn finds the pages that there were, or more of them
def act.looks(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), k: {Su.Told(m) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, u => More(m, u, most) & Seen(c, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Takes(c, left, two, pc, fp, alt, sp, acc, u, b, r, most)>:
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Sigma<&2, &1, Mm.Buffers, u => More(m, u, most) & Seen(_, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Takes(_, left, two, pc, fp, alt, sp, acc, u, b, r, most)>
  act.looks.of(o, left, two, pc, fp, alt, sp, acc, m, b, r, most, k)

def turned.pages(+vs: List<&2, U32>, +two: U32, +z: T.Kept, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), z), Pg.Fine(two, Ma.Turn(), 0, 0, vs, m)), +k: {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}, +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}) -> Turned(vs, z, m, b, r, most):
  (g, f) = h
  +f2 = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {Pg.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f) : {Pages.may(vs, m) == True{} : Bool}}
  turned.may(vs, z, m, b, r, most, g, may.pages(vs, m, r, f2), k, counts.not(vs, m, most, no.and(Ls.Touches.arrays(Su.Turn.touches(vs, m)), Md.Gives(most), Pg.none.arrays(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2))))

# LAW: when the host gives only what the program asks for, it finds those that there were
def pages.of(o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  t: Pa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), +n: {Md.Gives(most) == False{} : Bool}) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      step.of(Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, +l => _ =>
        turned.pages([1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], two, After(l, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most, t(1)(l)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), and.no(Su.Looks([1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), Md.Gives(most), n), {==}))

def act.pages(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: Pa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), n: {Md.Gives(most) == False{} : Bool}) -> K.P2(Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(c, most)):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : K.P2(Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(_, most))
  pages.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, t, n)

# A turn that reads how many pages the arrays have
# ------------------------------------------------

def turned.arrays(+vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Ar.Fine(two, Ma.Turn(), 0, 0, vs, m)),
  +e2: {Me.At(U32, vs, Ma.Two(), 0) == Some{two} : Maybe<&2, U32>}, l: Long(left, most), s: Silent(stop, m2, most), n: {Su.Turn.counts(vs, m, most) == True{} : Bool}) -> Turned(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most):
  (+g, +f) = h
  +f2 = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Some{two}, e2) : {Ar.Touches.may(Maybe.default(&2, U32, _, 0), Su.Turn.touches(vs, m)) == True{} : Bool}; f) : {Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, m)) == True{} : Bool}}
  +k = looks.not(vs, m, most, Ar.none(Su.Turn.touches(vs, m), Su.Turn.two(vs), f2), asks.not(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, R.Run(Ma.Turn(), 0, 0, vs, m), l, s, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), g)))
  turned.may(vs, After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most, g, may.arrays(vs, m, r, f2), k, n)

# the word 38 says how many there are, or no host gives pages unasked
def Tells(+m: Mm.Buffers, +most: U32) -> Data:
  Either<&2, &2, {Md.Gives(most) == False{} : Bool}, {Su.Counted(Mm.Buffers.at(m, 2), Sv.Spirv.control(m, 38)) == True{} : Bool}>

def tells(+vs: List<&2, U32>, +m: Mm.Buffers, +most: U32, h: Tells(m, most)) -> {Su.Turn.counts(vs, m, most) == True{} : Bool}:
  match h:
    case Inl{n}:
      counts.not(vs, m, most, and.no(Ls.Touches.arrays(Su.Turn.touches(vs, m)), Md.Gives(most), n))
    case Inr{e}:
      An.or.r(Bool.not(Ls.Touches.arrays(Su.Turn.touches(vs, m)) && Md.Gives(most)), Su.Counted(Mm.Buffers.at(m, 2), Sv.Spirv.control(m, 38)), e)

def arrays.of(o: Li.Other, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, t: Aa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most), n: Tells(m, most)) -> K.P2(Li.Live(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most)):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      step.of(Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, +l => long =>
        turned.arrays([1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], l, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, t(1)(l)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm), {==}, long, s, tells([1, l, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, most, n)))

# LAW: no rule stops such a turn
def act.arrays(-c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32,
  l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), t: Aa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), s: Silent(stop, m2, most), n: Tells(m, most)) -> K.P2(Li.Live(Su.Step(c, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(c, most)):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : K.P2(Li.Live(Su.Step(_, most), After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), Same(_, most))
  arrays.of(o, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, t, s, n)
