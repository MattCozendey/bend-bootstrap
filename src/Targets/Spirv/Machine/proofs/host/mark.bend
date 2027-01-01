import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../../Shared/proofs/u32.bend as Ue
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../../group.bend as G
import ../group.bend as Sl
import ../run.bend as R
import ../may.bend as My
import ../together.bend as T
import ../writes.bend as W
import ./model.bend as Md
import ./sure.bend as Su

# A step of the model at a mark
# =============================
#
# Rt.scan and Rt.slide start with a mark (Bulk.words of ../../group.bend). There the turn of a lane does many of their steps at once. The model of the host does the same turn there, with own variables of a lane that the
# turn before it left nothing to do (Owns). Such a step ends no dispatch and takes no turn of one: the instruction is one of the program, and how many turns it takes no program sees.

# the instruction with the words x and y at its start is the mark of Rt.slide (1) or Rt.scan (2). The mark at the front of a block (3) is a jump for the model
def Is.mark(x: Maybe<&2, U32>, y: Maybe<&2, U32>) -> Bool:
  match x y:
    case Some{a} Some{+k}:
      U32.is_eq(a, 189) && (U32.is_eq(k, 1) || U32.is_eq(k, 2))
    case _ _:
      False{}

def At(+m: Mm.Buffers, +pc: U32) -> Bool:
  Is.mark(Me.Read(m, 3, pc), Me.Read(m, 3, U32.add(pc, 1)))

def At.of(+m: Mm.Buffers, pc: Maybe<&2, U32>) -> Bool:
  match pc:
    case Some{+p}:
      At(m, p)
    case None{}:
      False{}

def Vars.mark(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  At.of(m, Me.At(U32, vs, Ma.Pc(), 0))

def Run.mark(run: Maybe<&2, U32>, b: Bool) -> Bool:
  match run:
    case Some{x}:
      Bool.pick(Bool, U32.is_eq(x, 0), False{}, b)
    case None{}:
      False{}

# The choice at a mark
# --------------------
#
# The module of one lane knows no mark: its turn there is one turn of Rt.scan or Rt.slide. A lane of many makes the turn with the cells. A lane may start with the one and go on with the other, so the model may do each: the flag of the next
# round of the host (ready, which no program of lanes reads) says which, and a step with the cells takes this round. But a cell that is half moved has to be moved to its end
def Flag.of(ts: List<&2, Sv.Spirv.Round>) -> Bool:
  match ts:
    case Con{Sv.Spirv.Round{_, _, b}, _}:
      b
    case Nil{}:
      False{}

def Flag(r: Md.Rest) -> Bool:
  match r:
    case Md.Rest{ts, _, _, _}:
      Flag.of(ts)

def Taken(r: Md.Rest) -> Md.Rest:
  match r:
    case Md.Rest{ts, gs, xs, qs}:
      Md.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}

def Nought(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{y}:
      U32.is_eq(y, 0)
    case None{}:
      False{}

def Link(+m: Mm.Buffers, +two: Nat, +i: U32) -> Maybe<&2, U32>:
  Me.Read(m, 0, U32.add(Gr.U(Sl.Slice.links(two)), i))

# no cell is half moved (Scan.none of ../../../Build/proofs/lanes_now.bend)
def Whole(+m: Mm.Buffers, +two: Nat) -> Bool:
  Nought(Link(m, two, G.At.follow())) && Nought(Link(m, two, G.At.copy()))

# the code word c is that of another instruction than the mark (Unmarked there)
def Bare(c: Maybe<&2, U32>) -> Bool:
  match c:
    case Some{x}:
      Bool.not(U32.is_eq(U32.and(x, 255), 189))
    case None{}:
      False{}

# one turn of the module of one lane may be at pc
def Sure(+m: Mm.Buffers, +two: Nat, +pc: U32) -> Bool:
  Bare(Me.Read(m, 3, pc)) || Whole(m, two)

def Sure.of(+m: Mm.Buffers, +two: Nat, pc: Maybe<&2, U32>) -> Bool:
  match pc:
    case Some{+p}:
      Sure(m, two, p)
    case None{}:
      False{}

def Two.of(+vs: List<&2, U32>) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, Me.At(U32, vs, Ma.Two(), 0), 0))

def Chosen(+vs: List<&2, U32>, +m: Mm.Buffers, r: Md.Rest) -> Bool:
  Flag(r) || Bool.not(Whole(m, Two.of(vs)))

# whether the next step of the model is one at a mark, with the cells
def Cfg.mark(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.on{+vs, +m, _, r}:
      Run.mark(Me.At(U32, vs, 0, 0), Vars.mark(vs, m) && Chosen(vs, m, r))
    case _:
      False{}

# The step
# --------

def Zeros(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0, Zeros(p)}

# the own variables, 60 of them: On is 1, Rel is where the links start, and the others are 0
def Owns(+two: Nat) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, Zeros(60n), G.Rel(), Ma.Vars.count(), Gr.U(Sl.Slice.links(two))), G.On(), Ma.Vars.count(), 1)

def Var(+vs: List<&2, U32>, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.At(U32, vs, i, 0), 0)

def Two(+vs: List<&2, U32>) -> Nat:
  U32.to_nat(Var(vs, Ma.Two()))

# the variables vs with the registers of ws. The next turn is no longer the first one after an answer: behind a step with the cells no turn reads it (Early of ./sure.bend)
def Regs(+vs: List<&2, U32>, +ws: List<&2, U32>) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, Me.With(U32, Me.With(U32, Me.With(U32, Me.With(U32, vs, Ma.Pc(), 0, Var(ws, Ma.Pc())), Ma.Fp(), 0, Var(ws, Ma.Fp())), Ma.Alt(), 0, Var(ws, Ma.Alt())), Ma.Sp(), 0, Var(ws, Ma.Sp())), Ma.Acc(), 0, Var(ws, Ma.Acc())), Ma.Next(), 0, 1)

def Turn(+vs: List<&2, U32>, +m: Mm.Buffers) -> R.End():
  R.Run(G.Group.turn(), 0, 0, List.append(&2, U32, vs, Owns(Two(vs))), m)

def Ends(e: R.End(), +vs: List<&2, U32>, b: Nat, r: Md.Rest) -> Md.Cfg:
  match e:
    case Some{Me.St{+ws, u}}:
      Md.Cfg.on{Regs(vs, ws), u, b, r}
    case None{}:
      Md.Cfg.bad{}

# the machine asks nothing
def Calm(st: Maybe<&2, U32>) -> Bool:
  match st:
    case Some{x}:
      U32.is_eq(x, 0)
    case None{}:
      False{}

def Mark(c: Md.Cfg) -> Md.Cfg:
  match c:
    case Md.Cfg.on{+vs, +m, b, r}:
      Su.Turn.if(Calm(Me.Read(m, 0, 0)), Ends(Turn(vs, m), vs, b, Taken(r)))
    case c0:
      c0

# The step of ./sure.bend, and at a mark, when it is chosen, one with the cells
def Step(+c: Md.Cfg, +most: U32) -> Md.Cfg:
  Bool.pick(Md.Cfg, Cfg.mark(c), Mark(c), Su.Step(c, most))

def Steps(k: Nat, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Steps(p, Step(c, most), most)

# What it may write
# -----------------

def Same(x: Maybe<&2, U32>, y: Maybe<&2, U32>) -> Bool:
  match x y:
    case Some{a} Some{b}:
      U32.is_eq(a, b)
    case None{} None{}:
      True{}
    case _ _:
      False{}

# the half word k of a memory with that many of them is the same in u
def Half.kept(+k: Nat, +size: Nat, +m: Mm.Buffers, +u: Mm.Buffers) -> Bool:
  Bool.not(Nat.is_lt(k, size)) || Same(Me.Read(u, 1, Gr.U(k)), Me.Read(m, 1, Gr.U(k)))

# each of the first n words that the rule does not let be written is the same
def Words.kept(n: Nat, +zo: Ck.Rule, +size: Nat, +m: Mm.Buffers, +u: Mm.Buffers) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      (Ck.Put.ok(zo, p) || (Half.kept(Nat.add(p, p), size, m, u) && Half.kept(1n+Nat.add(p, p), size, m, u))) && Words.kept(p, zo, size, m, u)

def Size(x: Maybe<&2, U32>) -> Nat:
  match x:
    case Some{s}:
      U32.to_nat(s)
    case None{}:
      0n

def Mem.kept(+zo: Ck.Rule, +m: Mm.Buffers, +u: Mm.Buffers) -> Bool:
  Words.kept(Size(W.Size(m, 1)), zo, Size(W.Size(m, 1)), m, u)

# the words of control that such a turn touches are none that the host writes, and none that says how many pages there are
def Touch.may(t: T.Touch) -> Bool:
  match t:
    case T.Touch{_, b, +i}:
      Bool.not(U32.is_eq(b, 0)) || (U32.is_le(16, i) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], i)))

def Touches.may(ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.may(t) && Touches.may(rest)

def Turn.touches(+vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, Owns(Two(vs))), m)

def Mark.may(+zo: Ck.Rule, c: Md.Cfg, d: Md.Cfg) -> Bool:
  match c d:
    case Md.Cfg.on{+vs, +m, _, _} Md.Cfg.on{_, +u, _, _}:
      Mem.kept(zo, m, u) && Touches.may(Turn.touches(vs, m))
    case _ _:
      True{}

# No mark
# -------

def not.and(+a: Bool, +b: Bool, h: {a == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {(_ && b) == False{} : Bool}
  {==}

def and.no(a: Bool, +b: Bool, h: {b == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

# another instruction than the mark
def Is.other(+n: U32) -> Data:
  {Bool.not(U32.is_eq(n, 189)) == True{} : Bool}

def word.no(b: Bool, +c: U32, +y: Maybe<&2, U32>, +e: {U32.is_eq(c, 189) == b : Bool}, h: Is.other(U32.and(c, 255))) -> {Is.mark(Some{c}, y) == False{} : Bool}:
  match b y:
    case _ None{}:
      {==}
    case False{} Some{+k}:
      not.and(U32.is_eq(c, 189), U32.is_eq(k, 1) || U32.is_eq(k, 2), e)
    case True{} Some{+k}:
      K.ff({Is.mark(Some{c}, Some{k}) == False{} : Bool}, (%Ue.u32.eq(c, 189, e) : Is.other(U32.and(_, 255)); h))

def other(+m: Mm.Buffers, +pc: U32, +c: U32, +n: U32, e: {Me.Read(m, 3, pc) == Some{c} : Maybe<&2, U32>}, en: {U32.and(c, 255) == n : U32}, h: Is.other(n)) -> {At(m, pc) == False{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, pc), Some{c}, e) : {Is.mark(_, Me.Read(m, 3, U32.add(pc, 1))) == False{} : Bool}
  word.no(U32.is_eq(c, 189), c, Me.Read(m, 3, U32.add(pc, 1)), {==}, (%Equal.sym(U32, U32.and(c, 255), n, en) : Is.other(_); h))

def sure(+m: Mm.Buffers, +two: Nat, +pc: U32, +c: U32, +n: U32, e: {Me.Read(m, 3, pc) == Some{c} : Maybe<&2, U32>}, en: {U32.and(c, 255) == n : U32}, h: Is.other(n)) -> {Sure(m, two, pc) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, pc), Some{c}, e) : {(Bare(_) || Whole(m, two)) == True{} : Bool}
  %Equal.sym(U32, U32.and(c, 255), n, en) : {(Bool.not(U32.is_eq(_, 189)) || Whole(m, two)) == True{} : Bool}
  %Equal.sym(Bool, Bool.not(U32.is_eq(n, 189)), True{}, h) : {(_ || Whole(m, two)) == True{} : Bool}
  {==}

def front.of(x: Maybe<&2, U32>, +k: U32, h: {(U32.is_eq(k, 1) || U32.is_eq(k, 2)) == False{} : Bool}) -> {Is.mark(x, Some{k}) == False{} : Bool}:
  match x:
    case None{}:
      {==}
    case Some{+a}:
      and.no(U32.is_eq(a, 189), U32.is_eq(k, 1) || U32.is_eq(k, 2), h)

# the mark at the front of a block
def front(+m: Mm.Buffers, +pc: U32, +k: U32, e: {Me.Read(m, 3, U32.add(pc, 1)) == Some{k} : Maybe<&2, U32>}, h: {(U32.is_eq(k, 1) || U32.is_eq(k, 2)) == False{} : Bool}) -> {At(m, pc) == False{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, U32.add(pc, 1)), Some{k}, e) : {Is.mark(Me.Read(m, 3, pc), _) == False{} : Bool}
  front.of(Me.Read(m, 3, pc), k, h)

# The pages that the model gives leave the code alone
# ---------------------------------------------------

def Code.same(+m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Mm.Buffers.at(u, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}

def control.code(b: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +n: U32, +x: U32) -> Code.same(m, Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(m, 0, Sv.Spirv.with_word(b, n, x)), b), m)):
  match b:
    case Some{+d}:
      W.with.other(m, 0, Sv.Spirv.with_word(d, n, x), 3, {==})
    case None{}:
      {==}

def paged.code(+m: Mm.Buffers, b: Mm.Buffer, +p: U32) -> Code.same(m, Su.Paged(m, b, p)):
  match b:
    case Mm.Buffer{+s, +ws, +cs}:
      +m1 = Mm.Buffers.with(m, 1, Mm.Buffer{U32.mul(p, 16384), ws, cs})
      +m2 = Sv.Spirv.with_control(m1, 34, p)
      K.trans3(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Sv.Spirv.with_control(m2, 35, 0), 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3),
        control.code(Mm.Buffers.at(m2, 0), m2, 35, 0), control.code(Mm.Buffers.at(m1, 0), m1, 34, p), W.with.other(m, 1, Mm.Buffer{U32.mul(p, 16384), ws, cs}, 3, {==}))

def given.at(b: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +g: Nat, +most: U32) -> Code.same(m, Su.Given.at(b, m, g, most)):
  match b:
    case None{}:
      {==}
    case Some{+d}:
      paged.code(m, d, Sv.Spirv.grown(Some{g}, Sv.Spirv.pages(d), 0, Md.Cap(most)))

def given.if(ok: Bool, +m: Mm.Buffers, +g: Nat, +most: U32) -> Code.same(m, Su.Given.if(ok, m, g, most)):
  match ok:
    case True{}:
      given.at(Mm.Buffers.at(m, 1), m, g, most)
    case False{}:
      {==}

def sees.if(ok: Bool, +m: Mm.Buffers, +g: Nat, +most: U32) -> Code.same(m, Bool.pick(Mm.Buffers, ok, Su.Given(m, g, most), m)):
  match ok:
    case True{}:
      given.if(Bool.not(Nat.is_eq(g, 0n)), m, g, most)
    case False{}:
      {==}

# LEMMA
def sees.code(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32) -> Code.same(m, Su.Turn.sees(vs, m, r, most)):
  sees.if(Su.Looks(vs, m) && Md.Gives(most), m, Su.Gift(m, Su.Blind(vs, m), r), most)
