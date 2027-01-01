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

# Steps under a rule
# ==================
#
# As Step and Steps of ./sure.bend, but a turn that does what the rule does not allow has no next state. The rule says at which addresses the frame of a fork may be pushed. So all that is shown of these steps holds for each
# rule, and says of each turn that it kept the rule.

# forks: the low halves of the pointers to the frames that may be pushed, or none when each may be. zones: the words of the memory that a turn may touch. hops: whether a turn at the depth 1 may be a jump to a function
type Rule is Data:
  Rule{forks: Maybe<&2, List<&2, U32>>, zones: Ck.Rule, hops: Bool}

def Rule.zo(q: Rule) -> Ck.Rule:
  match q:
    case Rule{_, zo, _}:
      zo

def Rule.forks(q: Rule) -> Maybe<&2, List<&2, U32>>:
  match q:
    case Rule{fs, _, _}:
      fs

def Rule.has(q: Rule, +x: U32) -> Bool:
  match q:
    case Rule{Some{fs}, _, _}:
      My.Among(fs, x)
    case Rule{None{}, _, _}:
      True{}

def Rule.hops(q: Rule) -> Bool:
  match q:
    case Rule{_, _, b}:
      b

# the operation n goes to the first word of a function: jump, jump_one, jump_two, goto or goto_one, with the mark of a def or without it
def Hop.op(+n: U32) -> Bool:
  U32.is_lt(U32.sub(U32.and(n, 127), Ma.Op.number(Ma.Op.jump{})), 5)

# it goes there by a word: goto or goto_one
def Hop.goto(+n: U32) -> Bool:
  U32.is_lt(U32.sub(n, Ma.Op.number(Ma.Op.goto{})), 2)

# one: at the depth 1. No function that is called has a goto
def Hop.bad(one: Bool, +n: U32) -> Bool:
  Hop.op(n) && (one || Hop.goto(n))

def Hop.word(+one: Bool, x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{+c}:
      Hop.bad(one, U32.and(c, 255))
    case None{}:
      False{}

def Hop.one(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{+sp}:
      U32.is_eq(sp, 1)
    case None{}:
      False{}

def Hop.at(+one: Bool, +u: Mm.Buffers, x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{+pc}:
      Hop.word(one, Me.Read(u, 3, pc))
    case None{}:
      False{}

def Hop.zero(k: Maybe<&2, T.Kept>) -> Bool:
  match k:
    case Some{T.Kept{run, _, _, _, _, _, _, _, _}}:
      U32.is_eq(run, 0)
    case None{}:
      True{}

# the machine does not go on behind the turn
def Hop.halts(e: R.End()) -> Bool:
  Hop.zero(T.Seen(e))

# the turn from the variables vs goes to no function, or it is deep and no goto, or the machine ends there, or the rule lets it
def Hop.may(q: Rule, +vs: List<&2, U32>, +u: Mm.Buffers) -> Bool:
  Rule.hops(q) || (Bool.not(Hop.at(Hop.one(Me.At(U32, vs, Ma.Sp(), 0)), u, Me.At(U32, vs, Ma.Pc(), 0))) || Hop.halts(R.Run(Ma.Turn(), 0, 0, vs, u)))

# the same of the operation n at the depth sp
def Hop.can(q: Rule, +n: U32, +sp: U32) -> Bool:
  Rule.hops(q) || Bool.not(Hop.bad(U32.is_eq(sp, 1), n))

# whether the turn pushed a fork: Turn.forks of ../../../Build/proofs/lanes_now.bend
def Forks() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.new{}))), Ma.And(G.IsFrame(Ma.V(Ma.RH())), G.Flags(Ma.V(Ma.RL()))))

def Is.fork(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{n}:
      U32.is_eq(U32.and(n, 1), 1)
    case None{}:
      False{}

def Low.has(q: Rule, x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{+n}:
      Rule.has(q, n)
    case None{}:
      False{}

def Vars.fine(q: Rule, +vs: List<&2, U32>, m: Mm.Buffers) -> Bool:
  Bool.or(Bool.not(Is.fork(Me.Exp.eval(Forks(), 0, vs, m))), Low.has(q, Me.At(U32, vs, Ma.RL(), 0)))

def Cfg.fine(q: Rule, d: Md.Cfg) -> Bool:
  match d:
    case Md.Cfg.on{+vs, m, _, _}:
      Vars.fine(q, vs, m)
    case _:
      True{}

# At the end of a dispatch the machine asks nothing (0), or for pages (4) of the memory or of the flat arrays (1 and 2 in the word 3) with no address (the word 5), and its frame is not 0: the next dispatch would take 0 for the start
# of the run. Or it is at an end
def Asks.frame(fp: Maybe<&2, U32>) -> Bool:
  match fp:
    case Some{x}:
      U32.is_ne(x, 0)
    case None{}:
      False{}

def Asks.pages(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match a b:
    case Some{+x} Some{y}:
      Bool.and(Bool.or(U32.is_eq(x, 1), U32.is_eq(x, 2)), U32.is_eq(y, 0))
    case _ _:
      False{}

def Asks.of(st: Maybe<&2, U32>, fp: Maybe<&2, U32>, a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match st:
    case Some{0}:
      Asks.frame(fp)
    case Some{4}:
      Bool.and(Asks.frame(fp), Asks.pages(a, b))
    case _:
      True{}

def Asks.fine(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Asks.of(Me.Read(m, 0, 0), Me.At(U32, vs, Ma.Fp(), 0), Me.Read(m, 0, 3), Me.Read(m, 0, 5))

# The turn behind a question for pages of the flat arrays does not write the word 34, how many pages the memory has: such an answer says nothing of the memory, and a lane may have more pages of it than the program knows
# (Turn.sees of ./sure.bend). Behind this question the word 38 is stale (Stale of ./sure.bend), and the program writes 38 first. So a turn that writes the word 34 finds a number of pages in the word 38
def Counts(+vs: List<&2, U32>, +u: Mm.Buffers) -> Bool:
  Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) || (Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) || (Ac2.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) || U32.is_lt(Sv.Spirv.control(u, 38), 65536)))

# the rule of ./sure.bend, without its exception for the start of the program: such a turn writes the words 52 and 53 neither
def Owns(+vs: List<&2, U32>, +u: Mm.Buffers) -> Bool:
  Counts(vs, u) && Ls.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u))

# the turn touches only the words of the memory that the rule allows, and is a jump where the rule lets it
def Mem.may(+q: Rule, +vs: List<&2, U32>, +u: Mm.Buffers) -> Bool:
  Mz.Touches.may(Rule.zo(q), T0.Code.touches(Ma.Turn(), 0, 0, 0, vs, u)) && Hop.may(q, vs, u)

# whether a turn from there is no step with the cells (./mark.bend; chosen: when it is at a mark), leaves no cell that is half moved, and touches only the words of the memory that the rule allows. m: the buffers before the turn. The turn may find more pages there (Turn.sees of ./sure.bend)
def Vars.can(+q: Rule, +chosen: Bool, +vs: List<&2, U32>, +u: Mm.Buffers) -> Bool:
  Bool.not(Mk.Vars.mark(vs, u) && chosen) && (Mk.Sure.of(u, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)) && Mem.may(q, vs, u))

# and it writes the word 34, and the words 52 and 53, as it may
def Vars.may(+q: Rule, +chosen: Bool, +vs: List<&2, U32>, +u: Mm.Buffers) -> Bool:
  Bool.not(Mk.Vars.mark(vs, u) && chosen) && ((Mk.Sure.of(u, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)) && Mem.may(q, vs, u)) && Owns(vs, u))

def Run.fine(run: Maybe<&2, U32>, asks: Bool, may: Bool, q: Rule, d: Md.Cfg) -> Bool:
  match run:
    case Some{x}:
      Bool.pick(Bool, U32.is_eq(x, 0), asks, may && Cfg.fine(q, d))
    case None{}:
      True{}

# the step from c to d. The end of a dispatch is no turn, and there the machine asks as it should
def Guard(+q: Rule, c: Md.Cfg, d: Md.Cfg, +most: U32) -> Bool:
  match c:
    case Md.Cfg.on{+vs, +m, _, +r}:
      Run.fine(Me.At(U32, vs, 0, 0), Asks.fine(vs, m), Vars.may(q, Mk.Chosen(vs, m, r), Su.Full(Su.Short(vs, most), vs), Su.Turn.sees(Su.Full(Su.Short(vs, most), vs), m, r, most)), q, d)
    case _:
      True{}

def Step.if(mark: Bool, +q: Rule, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  match mark:
    case True{}:
      Su.Turn.if(Mk.Mark.may(Rule.zo(q), c, Mk.Mark(c)), Mk.Mark(c))
    case False{}:
      Su.Turn.if(Guard(q, c, Su.Step(c, most), most), Su.Step(c, most))

def Step(+q: Rule, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  Step.if(Mk.Cfg.mark(c), q, c, most)

def Steps(+q: Rule, k: Nat, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Steps(q, p, Step(q, c, most), most)

def steps.succ(+q: Rule, k: Nat, +c: Md.Cfg, +most: U32) -> {Steps(q, 1n+k, c, most) == Step(q, Steps(q, k, c, most), most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.succ(q, p, Step(q, c, most), most)

def steps.add(a: Nat, +q: Rule, +b: Nat, +c: Md.Cfg, +most: U32) -> {Steps(q, Nat.add(a, b), c, most) == Steps(q, b, Steps(q, a, c, most), most) : Md.Cfg}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, q, b, Step(q, c, most), most)

# the rule with another word on the jumps
def Rule.with(+q: Rule, b: Bool) -> Rule:
  Rule{Rule.forks(q), Rule.zo(q), b}

# k steps, and the last of them may be a jump when b says so
def Last(+q: Rule, +b: Bool, k: Nat, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Step(Rule.with(q, b), Steps(q, p, c, most), most)

# LEMMA: the last step has the same rule
def last.same(+fs: Maybe<&2, List<&2, U32>>, +zo: Ck.Rule, +b: Bool, k: Nat, +c: Md.Cfg, +most: U32) -> {Last(Rule{fs, zo, b}, b, k, c, most) == Steps(Rule{fs, zo, b}, k, c, most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.sym(Md.Cfg, Steps(Rule{fs, zo, b}, 1n+p, c, most), Step(Rule{fs, zo, b}, Steps(Rule{fs, zo, b}, p, c, most), most), steps.succ(Rule{fs, zo, b}, p, c, most))

# LEMMA: behind k steps of the rule
def last.add(+q: Rule, +b: Bool, +a: Nat, k: Nat, +c: Md.Cfg, +most: U32, h: L.Le(1n, k)) -> {Last(q, b, Nat.add(a, k), c, most) == Last(q, b, k, Steps(q, a, c, most), most) : Md.Cfg}:
  match k h:
    case 0n h0:
      K.ff({Last(q, b, Nat.add(a, 0n), c, most) == Last(q, b, 0n, Steps(q, a, c, most), most) : Md.Cfg}, h0)
    case 1n++p _:
      %Equal.sym(Nat, Nat.add(a, 1n+p), 1n+Nat.add(a, p), K.add.succ(a, p)) : {Last(q, b, _, c, most) == Step(Rule.with(q, b), Steps(q, p, Steps(q, a, c, most), most), most) : Md.Cfg}
      Equal.cong(Md.Cfg, Md.Cfg, d => Step(Rule.with(q, b), d, most), Steps(q, Nat.add(a, p), c, most), Steps(q, p, Steps(q, a, c, most), most), steps.add(a, q, p, c, most))

# The steps are those of ./sure.bend, but at a mark
# -------------------------------------------------

def no.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def no.is(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def full.pc(short: Bool, +vs: List<&2, U32>) -> {Me.At(U32, Su.Full(short, vs), Ma.Pc(), 0) == Me.At(U32, vs, Ma.Pc(), 0) : Maybe<&2, U32>}:
  match short:
    case True{}:
      Le.with.other(vs, Ma.Left(), Ma.Pc(), 0, 1, {==})
    case False{}:
      {==}

def at.code(+m: Mm.Buffers, +u: Mm.Buffers, pc: Maybe<&2, U32>, e: Mk.Code.same(m, u)) -> {Mk.At.of(u, pc) == Mk.At.of(m, pc) : Bool}:
  match pc:
    case None{}:
      {==}
    case Some{+p}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Bool, +b => Mk.Is.mark(Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, p)), Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, U32.add(p, 1)))), Mm.Buffers.at(u, 3), Mm.Buffers.at(m, 3), e)

# the pages that come before the turn change no mark
def seen.mark(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32) -> {Mk.Vars.mark(Su.Full(Su.Short(vs, most), vs), Su.Turn.sees(Su.Full(Su.Short(vs, most), vs), m, r, most)) == Mk.Vars.mark(vs, m) : Bool}:
  +us = Su.Full(Su.Short(vs, most), vs)
  +u = Su.Turn.sees(us, m, r, most)
  Equal.trans(Bool, Mk.At.of(u, Me.At(U32, us, Ma.Pc(), 0)), Mk.At.of(m, Me.At(U32, us, Ma.Pc(), 0)), Mk.At.of(m, Me.At(U32, vs, Ma.Pc(), 0)), at.code(m, u, Me.At(U32, us, Ma.Pc(), 0), Mk.sees.code(us, m, r, most)),
    Equal.cong(Maybe<&2, U32>, Bool, p => Mk.At.of(m, p), Me.At(U32, us, Ma.Pc(), 0), Me.At(U32, vs, Ma.Pc(), 0), full.pc(Su.Short(vs, most), vs)))

def run.if(z: Bool, +mk: Bool, +asks: Bool, +mk2: Bool, +may: Bool, +f: Bool, +e: {mk2 == mk : Bool}, +h: {Bool.pick(Bool, z, asks, (Bool.not(mk2) && may) && f) == True{} : Bool}) -> {Bool.pick(Bool, z, False{}, mk) == False{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      no.true(mk, (%e : {Bool.not(_) == True{} : Bool}; K.and.l(Bool.not(mk2), may, K.and.l(Bool.not(mk2) && may, f, h))))

def run.mark(run: Maybe<&2, U32>, +mk: Bool, +asks: Bool, +mk2: Bool, +may: Bool, +q: Rule, +d: Md.Cfg, +e: {mk2 == mk : Bool}, +h: {Run.fine(run, asks, Bool.not(mk2) && may, q, d) == True{} : Bool}) -> {Mk.Run.mark(run, mk) == False{} : Bool}:
  match run h:
    case None{} _:
      {==}
    case Some{+x} +h0:
      run.if(U32.is_eq(x, 0), mk, asks, mk2, may, Cfg.fine(q, d), e, h0)

def guard.mark(c: Md.Cfg, +q: Rule, +d: Md.Cfg, +most: U32, h: {Guard(q, c, d, most) == True{} : Bool}) -> {Mk.Cfg.mark(c) == False{} : Bool}:
  match c h:
    case Md.Cfg.on{+vs, +m, _, +r} h0:
      +us = Su.Full(Su.Short(vs, most), vs)
      +u = Su.Turn.sees(us, m, r, most)
      +ch = Mk.Chosen(vs, m, r)
      run.mark(Me.At(U32, vs, 0, 0), Mk.Vars.mark(vs, m) && ch, Asks.fine(vs, m), Mk.Vars.mark(us, u) && ch, (Mk.Sure.of(u, Mk.Two.of(us), Me.At(U32, us, Ma.Pc(), 0)) && Mem.may(q, us, u)) && Owns(us, u), q, d, Equal.cong(Bool, Bool, x => x && ch, Mk.Vars.mark(us, u), Mk.Vars.mark(vs, m), seen.mark(vs, m, r, most)), h0)
    case Md.Cfg.end{_} _:
      {==}
    case Md.Cfg.bad{} _:
      {==}

def step.same(+q: Rule, +c: Md.Cfg, +most: U32, +h: {Guard(q, c, Su.Step(c, most), most) == True{} : Bool}) -> {Step(q, c, most) == Su.Step(c, most) : Md.Cfg}:
  %Equal.sym(Bool, Mk.Cfg.mark(c), False{}, guard.mark(c, q, Su.Step(c, most), most, h)) : {Step.if(_, q, c, most) == Su.Step(c, most) : Md.Cfg}
  %Equal.sym(Bool, Guard(q, c, Su.Step(c, most), most), True{}, h) : {Su.Turn.if(_, Su.Step(c, most)) == Su.Step(c, most) : Md.Cfg}
  {==}

# A turn that pushes no fork
# --------------------------

def and.no(p: Maybe<&2, U32>) -> {Is.fork(Maybe.bind(&2, U32, U32, p, b => Me.Bin.eval(Sh.Bin.and{}, 0, b))) == False{} : Bool}:
  match p:
    case Some{+x}:
      %Equal.sym(U32, U32.and(0, x), 0, Wa.zero.and(x)) : {Is.fork(Some{_}) == False{} : Bool}
      {==}
    case None{}:
      {==}

def code.no(b: Bool, +n: U32, +p: Maybe<&2, U32>, +e: {U32.is_eq(n, 49) == b : Bool}, h: {Bool.not(b) == True{} : Bool}) ->
  {Is.fork(Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.eq{}, n, 49), +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool}:
  match b:
    case True{}:
      K.ff({Is.fork(Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.eq{}, n, 49), +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool}, h)
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n, 49), False{}, e) : {Is.fork(Maybe.bind(&2, U32, U32, Some{Me.Bit(_)}, +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool}
      and.no(p)

def fork.no(a: Maybe<&2, U32>, +p: Maybe<&2, U32>, h: {Ot.Not(a) == True{} : Bool}) ->
  {Is.fork(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, a, +n => Maybe.bind(&2, U32, U32, Some{49}, k => Me.Bin.eval(Sh.Bin.eq{}, n, k))), +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool}:
  match a:
    case Some{+n}:
      code.no(U32.is_eq(n, 49), n, p, {==}, h)
    case None{}:
      {==}

def not.fork(+q: Rule, +ws: List<&2, U32>, +u: Mm.Buffers, +e: {Is.fork(Me.Exp.eval(Forks(), 0, ws, u)) == False{} : Bool}) -> {Vars.fine(q, ws, u) == True{} : Bool}:
  %Equal.sym(Bool, Is.fork(Me.Exp.eval(Forks(), 0, ws, u)), False{}, e) : {Bool.or(Bool.not(_), Low.has(q, Me.At(U32, ws, Ma.RL(), 0))) == True{} : Bool}
  {==}

# after a turn at another operation than the one that makes a cell
def other(+q: Rule, +ws: List<&2, U32>, +u: Mm.Buffers, h: Ot.After(Me.St{ws, u})) -> {Vars.fine(q, ws, u) == True{} : Bool}:
  not.fork(q, ws, u, fork.no(Me.At(U32, ws, Ma.Code(), 0), Me.Exp.eval(Ma.And(G.IsFrame(Ma.V(Ma.RH())), G.Flags(Ma.V(Ma.RL()))), 0, ws, u), h))

# A turn that makes a cell
# ------------------------

def Kind.is(k: Maybe<&2, U32>) -> Bool:
  match k:
    case Some{n}:
      U32.is_eq(n, Wo.Kind.frame())
    case None{}:
      False{}

# the pointer rl, rh is not one to a frame, or the rule has it
def Good(q: Rule, +rl: U32, +rh: U32) -> Bool:
  Bool.or(Bool.not(Kind.is(Me.Bin.eval(Sh.Bin.shr{}, rh, 7))), Rule.has(q, rl))

def made.has(o: Bool, b: Bool, h: {b == True{} : Bool}) -> {Bool.or(o, b) == True{} : Bool}:
  match o:
    case True{}:
      {==}
    case False{}:
      h

def zero.in(f: Maybe<&2, U32>) -> {Is.fork(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, f, y => Me.Bin.eval(Sh.Bin.and{}, 0, y)), y => Me.Bin.eval(Sh.Bin.and{}, 1, y))) == False{} : Bool}:
  match f:
    case Some{+x}:
      %Equal.sym(U32, U32.and(0, x), 0, Wa.zero.and(x)) : {Is.fork(Some{U32.and(1, _)}) == False{} : Bool}
      {==}
    case None{}:
      {==}

def made.no(k: Maybe<&2, U32>, +p: Maybe<&2, U32>, +e: {Kind.is(k) == False{} : Bool}) ->
  {Is.fork(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, k, +n => Maybe.bind(&2, U32, U32, Some{Wo.Kind.frame()}, x => Me.Bin.eval(Sh.Bin.eq{}, n, x))), +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y))), y => Me.Bin.eval(Sh.Bin.and{}, 1, y))) == False{} : Bool}:
  match k:
    case Some{+n}:
      %Equal.sym(Bool, U32.is_eq(n, Wo.Kind.frame()), False{}, e) : {Is.fork(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Some{Me.Bit(_)}, +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y))), y => Me.Bin.eval(Sh.Bin.and{}, 1, y))) == False{} : Bool}
      zero.in(p)
    case None{}:
      {==}

def made.if(f: Bool, +q: Rule, +ws: List<&2, U32>, +u: Mm.Buffers, +rl: U32, +rh: U32, +ef: {Kind.is(Me.Bin.eval(Sh.Bin.shr{}, rh, 7)) == f : Bool}, +e0: {Me.At(U32, ws, Ma.RL(), 0) == Some{rl} : Maybe<&2, U32>}, +e1: {Me.At(U32, ws, Ma.RH(), 0) == Some{rh} : Maybe<&2, U32>},
  +e2: {Me.At(U32, ws, Ma.Code(), 0) == Some{49} : Maybe<&2, U32>}, h: {Bool.or(Bool.not(f), Rule.has(q, rl)) == True{} : Bool}) -> {Vars.fine(q, ws, u) == True{} : Bool}:
  match f:
    case True{}:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, Ma.RL(), 0), Some{rl}, e0) : {Bool.or(Bool.not(Is.fork(Me.Exp.eval(Forks(), 0, ws, u))), Low.has(q, _)) == True{} : Bool}
      made.has(Bool.not(Is.fork(Me.Exp.eval(Forks(), 0, ws, u))), Rule.has(q, rl), h)
    case False{}:
      +p = Me.Exp.eval(G.Flags(Ma.V(Ma.RL())), 0, ws, u)
      not.fork(q, ws, u,
        (%Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, Ma.Code(), 0), Some{49}, e2) :
           {Is.fork(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +n => Maybe.bind(&2, U32, U32, Some{49}, k => Me.Bin.eval(Sh.Bin.eq{}, n, k))), +x => Maybe.bind(&2, U32, U32, Me.Exp.eval(Ma.And(G.IsFrame(Ma.V(Ma.RH())), G.Flags(Ma.V(Ma.RL()))), 0, ws, u), y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool};
         %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, Ma.RH(), 0), Some{rh}, e1) :
           {Is.fork(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +n => Maybe.bind(&2, U32, U32, Some{7}, k => Me.Bin.eval(Sh.Bin.shr{}, n, k))), +n => Maybe.bind(&2, U32, U32, Some{Wo.Kind.frame()}, k => Me.Bin.eval(Sh.Bin.eq{}, n, k))), +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y))), y => Me.Bin.eval(Sh.Bin.and{}, 1, y))) == False{} : Bool};
         made.no(Me.Bin.eval(Sh.Bin.shr{}, rh, 7), p, ef)))

def made(+q: Rule, +ws: List<&2, U32>, +u: Mm.Buffers, +rl: U32, +rh: U32, h: Qc.Holds(ws, rl, rh), g: {Good(q, rl, rh) == True{} : Bool}) -> {Vars.fine(q, ws, u) == True{} : Bool}:
  (+e0, (+e1, +e2)) = h
  made.if(Kind.is(Me.Bin.eval(Sh.Bin.shr{}, rh, 7)), q, ws, u, rl, rh, {==}, e0, e1, e2, g)

# One step
# --------

# each end of the turn keeps the rule
def End.fine(e: R.End(), +q: Rule) -> Data:
  match e:
    case None{}:
      Unit
    case Some{Me.St{+ws, +u}}:
      {Vars.fine(q, ws, u) == True{} : Bool}

def fine.on(e: R.End(), +q: Rule, +b: Nat, +r: Md.Rest, h: End.fine(e, q)) -> {Cfg.fine(q, Md.On(e, b, r)) == True{} : Bool}:
  match e:
    case None{}:
      {==}
    case Some{Me.St{+ws, +u}}:
      h

def fine.turn(b: Nat, +q: Rule, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, h: End.fine(R.Run(Ma.Turn(), 0, 0, vs, m), q)) -> {Cfg.fine(q, Md.Turn(b, vs, m, r)) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      fine.on(R.Run(Ma.Turn(), 0, 0, vs, m), q, p, r, h)

def fine.if(ok: Bool, +q: Rule, +c: Md.Cfg, h: {Cfg.fine(q, c) == True{} : Bool}) -> {Cfg.fine(q, Su.Turn.if(ok, c)) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

# whatever the other variables are
def Fine.end(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+next: U32 -> @+code: U32 -> @+pe: U32 -> @+pa: U32 -> @+pb: U32 -> @+pd: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+rl: U32 -> @+rh: U32 -> @+many: U32 -> @+to: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> End.fine(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), q)

def Fine.may(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> Type:
  @+chosen: Bool -> @+run: U32 -> @+left: U32 -> @+next: U32 -> @+code: U32 -> @+pe: U32 -> @+pa: U32 -> @+pb: U32 -> @+pd: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+rl: U32 -> @+rh: U32 -> @+many: U32 -> @+to: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> {Vars.can(q, chosen, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m) == True{} : Bool}

def Fine(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine.may(q, two, pc, fp, alt, sp, acc, m), _ => Fine.end(q, two, pc, fp, alt, sp, acc, m)>

def stop.fine(ws: List<&2, U32>, +q: Rule, +u: Mm.Buffers, h: {Vars.fine(q, ws, u) == True{} : Bool}) -> {Vars.fine(q, Me.With(U32, ws, Ma.Run(), 0, 0), u) == True{} : Bool}:
  match ws h:
    case Nil{} h0:
      h0
    case Con{_, _} h0:
      h0

def fine.stop(c: Md.Cfg, +q: Rule, h: {Cfg.fine(q, c) == True{} : Bool}) -> {Cfg.fine(q, Su.Stop(c)) == True{} : Bool}:
  match c h:
    case Md.Cfg.on{+ws, +u, _, _} h0:
      stop.fine(ws, q, u, h0)
    case Md.Cfg.end{_} _:
      {==}
    case Md.Cfg.bad{} _:
      {==}

def fine.shut(short: Bool, +q: Rule, +c: Md.Cfg, h: {Cfg.fine(q, c) == True{} : Bool}) -> {Cfg.fine(q, Su.Shut(short, c)) == True{} : Bool}:
  match short:
    case True{}:
      fine.stop(c, q, h)
    case False{}:
      h

def Asked(+m: Mm.Buffers, +fp: U32) -> Data:
  {Asks.of(Me.Read(m, 0, 0), Some{fp}, Me.Read(m, 0, 3), Me.Read(m, 0, 5)) == True{} : Bool}

def over.vars(w: Li.Other, +q: Rule, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +d: Md.Cfg, +most: U32, +h: Asked(m, fp)) -> {Guard(q, Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, d, most) == True{} : Bool}:
  match w:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      h

def over.fine(+q: Rule, +c: Md.Cfg, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, r), +h: Asked(m, fp)) -> {Guard(q, c, Su.Step(c, most), most) == True{} : Bool}:
  (+w, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, e) : {Guard(q, _, Su.Step(_, most), most) == True{} : Bool}
  over.vars(w, q, left, pc, fp, alt, sp, two, acc, m, b, r, Su.Step(Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, most), most, h)

def end.other(e: R.End(), +q: Rule, +vs: List<&2, U32>, +m: Mm.Buffers, +o: {Qu.Turn.other(vs, m) == True{} : Bool}, +run: {R.Run(Ma.Turn(), 0, 0, vs, m) == e : R.End()}) -> End.fine(e, q):
  match e:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +u}}:
      other(q, ws, u, Ot.other(vs, m, Me.St{ws, u}, o, run))

def fine.other(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +o: Qu.Other(m, pc)) -> Fine.end(q, two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    end.other(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, o, {==})

def end.made(e: R.End(), +q: Rule, +rl: U32, +rh: U32, +g: {Good(q, rl, rh) == True{} : Bool}, h: Qc.Left(e, rl, rh)) -> End.fine(e, q):
  match e:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +u}}:
      made(q, ws, u, rl, rh, h, g)

def fine.made(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +rl: U32, +rh: U32, +g: {Good(q, rl, rh) == True{} : Bool}, h: Qc.Gives(two, pc, fp, alt, sp, acc, m, rl, rh)) -> Fine.end(q, two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl0 => +rh0 => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    end.made(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many, to, ok, u, w, fs, fe, fm], m), q, rl, rh, g, h(run)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl0)(rh0)(many)(to)(ok)(u)(w)(fs)(fe)(fm))

# The words of the memory
# -----------------------

# the instruction of a turn, whose operands are at words that the rule allows, is one
def ins.plain(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: Mt.Ins(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> S.Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, _), (y, _))))))))) = i
  (c, (a, (b, (p, (q, (h, (g, (x, y))))))))

# what the operation of a turn touches is allowed, whatever the other variables are
def Mem(+zo: Ck.Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+pa: U32 -> @+pb: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> Mt.Op.memory(zo, n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm)

# the operation n makes no cell, and is no mark
def Is.ins(+n: U32) -> Bool:
  Bool.not(U32.is_eq(n, Ma.Op.number(Ma.Op.new{}))) && Bool.not(U32.is_eq(n, 189))

# and it is no jump to a function
def Is(+n: U32) -> Data:
  {(Is.ins(n) && Bool.not(Hop.op(n))) == True{} : Bool}

def Is.any(+n: U32) -> Data:
  {Is.ins(n) == True{} : Bool}

def is.any(+n: U32, h: Is(n)) -> Is.any(n):
  K.and.l(Is.ins(n), Bool.not(Hop.op(n)), h)

def right.in(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def bad.not(a: Bool, +b: Bool, h: {Bool.not(a) == True{} : Bool}) -> {Bool.not(a && b) == True{} : Bool}:
  match a:
    case True{}:
      K.ff({Bool.not(True{} && b) == True{} : Bool}, h)
    case False{}:
      {==}

def hop.not(+q: Rule, +n: U32, +sp: U32, h: {Bool.not(Hop.op(n)) == True{} : Bool}) -> {Hop.can(q, n, sp) == True{} : Bool}:
  right.in(Rule.hops(q), Bool.not(Hop.bad(U32.is_eq(sp, 1), n)), bad.not(Hop.op(n), U32.is_eq(sp, 1) || Hop.goto(n), h))

def hop.is(+q: Rule, +n: U32, +sp: U32, h: Is(n)) -> {Hop.can(q, n, sp) == True{} : Bool}:
  hop.not(q, n, sp, K.and.r(Is.ins(n), Bool.not(Hop.op(n)), h))

def hop.of(a: Bool, one: Bool, op: Bool, go: Bool, h: {(a || Bool.not(one)) == True{} : Bool}, g: {Bool.not(go) == True{} : Bool}) -> {(a || Bool.not(op && (one || go))) == True{} : Bool}:
  match a one op go:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      K.ff({(False{} || Bool.not(op && (True{} || go))) == True{} : Bool}, h)
    case False{} False{} False{} _:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{}:
      K.ff({(False{} || Bool.not(True{} && (False{} || True{}))) == True{} : Bool}, g)

# LEMMA: a jump to a function by its name, where the rule lets it or it is deep
def hop.in(+q: Rule, +n: U32, +sp: U32, h: {(Rule.hops(q) || Bool.not(U32.is_eq(sp, 1))) == True{} : Bool}, g: {Bool.not(Hop.goto(n)) == True{} : Bool}) -> {Hop.can(q, n, sp) == True{} : Bool}:
  hop.of(Rule.hops(q), U32.is_eq(sp, 1), Hop.op(n), Hop.goto(n), h, g)

def left.in(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({(False{} || b) == True{} : Bool}, h)

# LEMMA: any jump, where the rule lets it
def hop.let(+q: Rule, +n: U32, +sp: U32, h: {Rule.hops(q) == True{} : Bool}) -> {Hop.can(q, n, sp) == True{} : Bool}:
  left.in(Rule.hops(q), Bool.not(Hop.bad(U32.is_eq(sp, 1), n)), h)

def hop.more(a: Bool, b: Bool, +z: Bool, h: {(a || b) == True{} : Bool}) -> {(a || (b || z)) == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      K.ff({z == True{} : Bool}, h)

def hop.word(+q: Rule, +m: Mm.Buffers, +pc: U32, +fp: U32, +sp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: Mt.Ins.got(Rule.zo(q), m, pc, fp, n, e, d, xl, xh, yl, yh), +z: Bool, h: {Hop.can(q, n, sp) == True{} : Bool}) ->
  {(Rule.hops(q) || (Bool.not(Hop.word(U32.is_eq(sp, 1), Me.Read(m, 3, pc))) || z)) == True{} : Bool}:
  (+c, (_, (_, (_, (_, ((+ec, _), ((+en, _), _))))))) = i
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, pc), Some{c}, ec) : {(Rule.hops(q) || (Bool.not(Hop.word(U32.is_eq(sp, 1), _)) || z)) == True{} : Bool}
  %Equal.sym(U32, U32.and(c, 255), n, en) : {(Rule.hops(q) || (Bool.not(Hop.bad(U32.is_eq(sp, 1), _)) || z)) == True{} : Bool}
  hop.more(Rule.hops(q), Bool.not(Hop.bad(U32.is_eq(sp, 1), n)), z, h)

# whatever the other variables are
def Hops(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+next: U32 -> @+code: U32 -> @+pe: U32 -> @+pa: U32 -> @+pb: U32 -> @+pd: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+rl: U32 -> @+rh: U32 -> @+many: U32 -> @+to: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> {Hop.may(q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m) == True{} : Bool}

# LEMMA
def hops.can(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +n: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +i: Mt.Ins.got(Rule.zo(q), m, pc, fp, n, e, d, x1, x2, y1, y2), +h: {Hop.can(q, n, sp) == True{} : Bool}) -> Hops(q, two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    hop.word(q, m, pc, fp, sp, n, e, d, x1, x2, y1, y2, i, Hop.halts(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)), h)

def run.none(b: Bool) -> {U32.is_eq(Bool.pick(U32, b, 0, 0), 0) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def halts.at(+e: R.End(), +left: U32, +l2: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32, +m2: Mm.Buffers, h: T.Is(e, T.Kept{T.Go.run(left, 0), l2, pc2, fp2, alt2, sp2, two, acc2, m2})) -> {Hop.halts(e) == True{} : Bool}:
  %Equal.sym(Maybe<&2, T.Kept>, T.Seen(e), Some{T.Kept{T.Go.run(left, 0), l2, pc2, fp2, alt2, sp2, two, acc2, m2}}, h) : {Hop.zero(_) == True{} : Bool}
  run.none(U32.is_ne(left, 0))

# LEMMA: a turn where the machine ends
def hops.ends(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: S.Turns(two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Hops(q, two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    +e = {R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m) : R.End()}
    +b = Bool.not(Hop.word(U32.is_eq(sp, 1), Me.Read(m, 3, pc)))
    right.in(Rule.hops(q), b || Hop.halts(e), right.in(b, Hop.halts(e),
      halts.at(e, left, T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2, K.p2.fst(T.Is(e, T.Kept{T.Go.run(left, 0), T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}), My.Fine(two, Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), t(run)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm)))))

def cell.any(+n: U32, h: Is.any(n)) -> Qu.Is(n):
  K.and.l(Bool.not(U32.is_eq(n, Ma.Op.number(Ma.Op.new{}))), Bool.not(U32.is_eq(n, 189)), h)

def cell.not(+n: U32, h: Is(n)) -> Qu.Is(n):
  cell.any(n, is.any(n, h))

def mark.any(+n: U32, h: Is.any(n)) -> Mk.Is.other(n):
  K.and.r(Bool.not(U32.is_eq(n, Ma.Op.number(Ma.Op.new{}))), Bool.not(U32.is_eq(n, 189)), h)

def mark.not(+n: U32, h: Is(n)) -> Mk.Is.other(n):
  mark.any(n, is.any(n, h))

# there is no mark at pc, or one that is a jump for the model, and then no cell is half moved
def Free(+two: U32, +m: Mm.Buffers, +pc: U32) -> Data:
  K.P2({Mk.At(m, pc) == False{} : Bool}, {Mk.Sure(m, U32.to_nat(two), pc) == True{} : Bool})

def free.any(+zo: Ck.Rule, +two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: Mt.Ins.got(zo, m, pc, fp, n, e, d, xl, xh, yl, yh), +h: Is.any(n)) -> Free(two, m, pc):
  (+c, (_, (_, (_, (_, ((+ec, _), ((+en, _), _))))))) = i
  (Mk.other(m, pc, c, n, ec, en, mark.any(n, h)), Mk.sure(m, U32.to_nat(two), pc, c, n, ec, en, mark.any(n, h)))

def free(+zo: Ck.Rule, +two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: Mt.Ins.got(zo, m, pc, fp, n, e, d, xl, xh, yl, yh), +h: Is(n)) -> Free(two, m, pc):
  free.any(zo, two, m, pc, fp, n, e, d, xl, xh, yl, yh, i, is.any(n, h))

# the operation n makes no cell and touches no word of the memory
def Calm(+n: U32) -> Data:
  K.P2(Is(n), Mz.Yes(Mz.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0)))

def Calm.any(+n: U32) -> Data:
  K.P2(Is.any(n), Mz.Yes(Mz.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0)))

def still(+zo: Ck.Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +h: Mz.Yes(Mz.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0))) -> Mem(zo, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => Mt.Op.quiet(zo, n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, h)

def fine.may(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins.got(Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), +fr: Free(two, m, pc), hp: Hops(q, two, pc, fp, alt, sp, acc, m), h: Mem(Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m)) -> Fine.may(q, two, pc, fp, alt, sp, acc, m):
  +chosen => +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    K.and.i(Bool.not(Mk.At(m, pc) && chosen), Mk.Sure(m, U32.to_nat(two), pc) && Mem.may(q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), no.is(Mk.At(m, pc) && chosen, Mk.not.and(Mk.At(m, pc), chosen, K.p2.fst({Mk.At(m, pc) == False{} : Bool}, {Mk.Sure(m, U32.to_nat(two), pc) == True{} : Bool}, fr))), K.and.i(Mk.Sure(m, U32.to_nat(two), pc), Mem.may(q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), K.p2.snd({Mk.At(m, pc) == False{} : Bool}, {Mk.Sure(m, U32.to_nat(two), pc) == True{} : Bool}, fr), K.and.i(Mz.Touches.may(Rule.zo(q), T0.Code.touches(Ma.Turn(), 0, 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)), Hop.may(q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), K.p2.snd(Unit, Mz.Fine(Rule.zo(q), Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m),
      Mt.turn(Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, i,
        +pa2 => +pb2 => +u2 => +w2 => (Unit{}, Mt.rest(Rule.zo(q), n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa2, pb2, ok, u2, w2, fs, fe, fm, h(run)(left)(pa2)(pb2)(ok)(u2)(w2)(fs)(fe)(fm))))), hp(run)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm))))

# a turn at an operation that makes no cell
def fine.ins(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), +fr: Free(two, m, pc), +o: Qu.Is(n), hp: Hops(q, two, pc, fp, alt, sp, acc, m), h: Mem(Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  (fine.may(q, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, Mt.ins.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), fr, hp, h),
   fine.other(q, two, pc, fp, alt, sp, acc, m, Qu.other(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, ins.plain(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), o)))

def fine.calm.any(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), hp: Hops(q, two, pc, fp, alt, sp, acc, m), o: Calm.any(n)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  (+o1, o2) = o
  fine.ins(q, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, free.any(Rule.zo(q), two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), o1), cell.any(n, o1), hp, still(Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, o2))

def fine.calm(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), o: Calm(n)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  (+o1, o2) = o
  fine.calm.any(q, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, hops.can(q, two, pc, fp, alt, sp, acc, m, n, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), hop.is(q, n, sp, o1)), (is.any(n, o1), o2))

# a jump to a function, where the rule lets it or it is deep
def fine.hop(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), h: {Hop.can(q, n, sp) == True{} : Bool}, o: Calm.any(n)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  fine.calm.any(q, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, hops.can(q, two, pc, fp, alt, sp, acc, m, n, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), h), o)

# the same for a mark that is a jump for the model
def fine.front(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), +fr: Free(two, m, pc), +hp: {Bool.not(Hop.op(n)) == True{} : Bool}, o: K.P2(Qu.Is(n), Mz.Yes(Mz.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0)))) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  (o1, o2) = o
  fine.ins(q, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, fr, o1, hops.can(q, two, pc, fp, alt, sp, acc, m, n, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), hop.not(q, n, sp, hp)), still(Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, o2))

# a turn that may read the answer of the host
def answer.plain(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: Mt.Ins.answer(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> An.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, _), (y, _))))))))) = i
  (c, (a, (b, (p, (q, (h, (g, (x, y))))))))

def answer.other(+two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: An.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh), h: Qu.Is(n)) -> Qu.Other(m, pc):
  (+c, (_, (_, (_, (_, ((ec, _), ((en, _), _))))))) = i
  Qu.other.at(m, pc, c, n, ec, en, h)

def fine.answer(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins.answer(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), o: Calm(n)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  (+o1, o2) = o
  (fine.may(q, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, Mt.answer.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), free(Rule.zo(q), two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, Mt.answer.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), o1), hops.can(q, two, pc, fp, alt, sp, acc, m, n, e1, d1, x1, x2, y1, y2, Mt.answer.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), hop.is(q, n, sp, o1)), still(Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, o2)),
   fine.other(q, two, pc, fp, alt, sp, acc, m, answer.other(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, answer.plain(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), cell.not(n, o1))))

# a turn that may read how many pages there are
def pages.plain(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: Mt.Ins.pages(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Pa.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, _), (y, _))))))))) = i
  (c, (a, (b, (p, (q, (h, (g, (x, y))))))))

def pages.other(+two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: Pa.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh), h: Qu.Is(n)) -> Qu.Other(m, pc):
  (+c, (_, (_, (_, (_, ((ec, _), ((en, _), _))))))) = i
  Qu.other.at(m, pc, c, n, ec, en, h)

def fine.pages(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins.pages(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), o: Calm(n)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  (+o1, o2) = o
  (fine.may(q, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, Mt.pages.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), free(Rule.zo(q), two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, Mt.pages.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), o1), hops.can(q, two, pc, fp, alt, sp, acc, m, n, e1, d1, x1, x2, y1, y2, Mt.pages.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), hop.is(q, n, sp, o1)), still(Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, o2)),
   fine.other(q, two, pc, fp, alt, sp, acc, m, pages.other(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, pages.plain(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), cell.not(n, o1))))

# a turn that may read how many pages the arrays have
def arrays.plain(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: Mt.Ins.arrays(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Aa.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, _), (y, _))))))))) = i
  (c, (a, (b, (p, (q, (h, (g, (x, y))))))))

def arrays.other(+two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: Aa.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh), h: Qu.Is(n)) -> Qu.Other(m, pc):
  (+c, (_, (_, (_, (_, ((ec, _), ((en, _), _))))))) = i
  Qu.other.at(m, pc, c, n, ec, en, h)

def fine.arrays(+q: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins.arrays(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2), o: Calm(n)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  (+o1, o2) = o
  (fine.may(q, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, Mt.arrays.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), free(Rule.zo(q), two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, Mt.arrays.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), o1), hops.can(q, two, pc, fp, alt, sp, acc, m, n, e1, d1, x1, x2, y1, y2, Mt.arrays.got(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), hop.is(q, n, sp, o1)), still(Rule.zo(q), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, o2)),
   fine.other(q, two, pc, fp, alt, sp, acc, m, arrays.other(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, arrays.plain(two, Rule.zo(q), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), cell.not(n, o1))))

# a turn that keeps the rule
def Turns(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine(q, two, pc, fp, alt, sp, acc, m), _ => S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

def Turns.pages(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine(q, two, pc, fp, alt, sp, acc, m), _ => Pa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

def Turns.arrays(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine(q, two, pc, fp, alt, sp, acc, m), _ => Aa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

# what each turn that is none with the answer may write
def both.may(a: Bool, b: Bool, c: Bool, h: {(a && b) == True{} : Bool}, g: {c == True{} : Bool}) -> {(a && (b && c)) == True{} : Bool}:
  match a b:
    case True{} True{}:
      g
    case True{} False{}:
      h
    case False{} _:
      h

def or.in(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.on(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({(False{} || b) == True{} : Bool}, h)

def Rests(+vs: List<&2, U32>, +u: Mm.Buffers) -> Bool:
  Ac2.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) || U32.is_lt(Sv.Spirv.control(u, 38), 65536)

def counts.pages(+vs: List<&2, U32>, +u: Mm.Buffers, h: {Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) == True{} : Bool}) -> {Counts(vs, u) == True{} : Bool}:
  or.on(Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) || Rests(vs, u), h)

def counts.arrays(+vs: List<&2, U32>, +u: Mm.Buffers, h: {Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) == True{} : Bool}) -> {Counts(vs, u) == True{} : Bool}:
  or.in(Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) || Rests(vs, u), or.on(Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), Rests(vs, u), h))

def counts.counted(+vs: List<&2, U32>, +u: Mm.Buffers, h: {Ac2.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) == True{} : Bool}) -> {Counts(vs, u) == True{} : Bool}:
  or.in(Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) || Rests(vs, u), or.in(Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), Rests(vs, u), or.on(Ac2.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), U32.is_lt(Sv.Spirv.control(u, 38), 65536), h)))

def counts.word(+vs: List<&2, U32>, +u: Mm.Buffers, h: {U32.is_lt(Sv.Spirv.control(u, 38), 65536) == True{} : Bool}) -> {Counts(vs, u) == True{} : Bool}:
  or.in(Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) || Rests(vs, u), or.in(Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), Rests(vs, u), or.in(Ac2.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), U32.is_lt(Sv.Spirv.control(u, 38), 65536), h)))

def owns.i(+vs: List<&2, U32>, +u: Mm.Buffers, a: {Counts(vs, u) == True{} : Bool}, b: {Ls.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) == True{} : Bool}) -> {Owns(vs, u) == True{} : Bool}:
  K.and.i(Counts(vs, u), Ls.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)), a, b)

def owns.pages(+vs: List<&2, U32>, +u: Mm.Buffers, +h: {Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) == True{} : Bool}) -> {Owns(vs, u) == True{} : Bool}:
  owns.i(vs, u, counts.pages(vs, u, h), Pg.loose(Su.Turn.touches(vs, u), Su.Turn.two(vs), h))

def owns.arrays(+vs: List<&2, U32>, +u: Mm.Buffers, +h: {Ar.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, u)) == True{} : Bool}) -> {Owns(vs, u) == True{} : Bool}:
  owns.i(vs, u, counts.arrays(vs, u, h), Ar.loose(Su.Turn.touches(vs, u), Su.Turn.two(vs), h))

# a turn that may read the answer: whatever the other variables are, it writes the word 34 as it may
def Tells(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+next: U32 -> @+code: U32 -> @+pe: U32 -> @+pa: U32 -> @+pb: U32 -> @+pd: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+rl: U32 -> @+rh: U32 -> @+many: U32 -> @+to: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> {Counts([run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m) == True{} : Bool}

# LEMMA: the word 38 is no stale one
def tells.word(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +h: {U32.is_lt(Sv.Spirv.control(m, 38), 65536) == True{} : Bool}) -> Tells(two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm => counts.word([run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, h)

# LEMMA: the turn does not write the word 34
def tells.counted(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: An2.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Tells(two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm => counts.counted([run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m,
    K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}), Ac2.Fine(two, Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m),
      t(run)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm)))

# such a turn reads what each turn with the answer reads
def arg.counted(o: Oe.Mode, +two: U32, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32, x: An.operand_Arg(two, o, a, e, pc, fp, m, l, h)) -> An2.operand_Arg(o, two, a, e, pc, fp, m, l, h):
  match o:
    case Oe.Mode.local{}:
      x
    case Oe.Mode.const{}:
      x
    case Oe.Mode.cell{+p}:
      x
    case Oe.Mode.reg{}:
      x

# LEMMA
def ins.counted(+two: U32, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: An.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> An2.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, (x, y)))))))) = i
  (c, (a, (b, (p, (q, (h, (g, (arg.counted(p, two, a, e, pc, fp, m, xl, xh, x), arg.counted(q, two, b, e, pc, fp, m, yl, yh, y)))))))))

# a turn that reads the answer of the host, or the word 34, and keeps the rule
def FirstTurns(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  (Fine(q, two, pc, fp, alt, sp, acc, m) & Tells(two, pc, fp, alt, sp, acc, m)) & An.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)

# The rules for a turn, as in ./act.bend and ./awake.bend
# -------------------------------------------------------

def step.sure(+q: Rule, +c: Md.Cfg, +most: U32, +z: T.Kept, +b: Nat, +r: Md.Rest, h: {Guard(q, c, Su.Step(c, most), most) == True{} : Bool}, l: Li.Live(Su.Step(c, most), z, b, r)) -> Li.Live(Step(q, c, most), z, b, r):
  %Equal.sym(Md.Cfg, Step(q, c, most), Su.Step(c, most), step.same(q, c, most, h)) : Li.Live(_, z, b, r)
  l

# a turn that does not look how many pages there are finds those that there were
def sees.same(+vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, k: {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}) -> {Su.Turn.sees(vs, m, r, most) == m : Mm.Buffers}:
  %Equal.sym(Bool, Su.Looks(vs, m) && Md.Gives(most), False{}, k) : {Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m) == m : Mm.Buffers}
  {==}

def looks.not(+vs: List<&2, U32>, +left: U32, +two: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +m: Mm.Buffers, +most: U32, g: T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), p: {Ls.Touches.pages(Su.Turn.touches(vs, m)) == False{} : Bool}, l: Ac.Long(left, most), s: Ac.Silent(stop, m2, most)) -> {(Su.Looks(vs, m) && Md.Gives(most)) == False{} : Bool}:
  Ac.looks.not(vs, m, most, p, Ac.asks.not(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, most, R.Run(Ma.Turn(), 0, 0, vs, m), l, s, Li.whole(R.Run(Ma.Turn(), 0, 0, vs, m), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), g)))

# a last turn is taken as if one more could come: one more there is
def long.pick(short: Bool, +left: U32, +most: U32, +e: {(Md.Shared(most) && U32.is_eq(left, 0)) == short : Bool}) -> Ac.Long(Bool.pick(U32, short, 1, left), most):
  match short:
    case True{}:
      Ac.and.no(Md.Shared(most), False{}, {==})
    case False{}:
      e

def Done(short: Bool, +vs: List<&2, U32>, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Data:
  K.P2(Li.Live(Su.Turns.on(short, Su.Full(short, vs), m, 1n+b, r, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), {(Vars.may(q, Mk.Chosen(vs, m, r), Su.Full(short, vs), Su.Turn.sees(Su.Full(short, vs), m, r, most)) && Cfg.fine(q, Su.Turns.on(short, Su.Full(short, vs), m, 1n+b, r, most))) == True{} : Bool})

# LEMMA: from what the turn gives, with the buffers u, to the step
def act.at(short: Bool, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +w0: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +u: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {(Md.Shared(most) && U32.is_eq(left, 0)) == short : Bool}, l: Li.Live(Su.Turn.on([1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, Su.Turn.sees([1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r, most), 1n+b, r, most), Ac.After(Bool.pick(U32, short, 1, left), two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r),
  +k: {Su.Turn.sees([1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r, most) == u : Mm.Buffers}, h: Fine(q, two, pc, fp, alt, sp, acc, u), y: {Owns([1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], u) == True{} : Bool}) -> Done(short, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most):
  match short e l k y:
    case True{} +e0 l0 +k0 y0:
      (z, g) = h
      +us : List<&2, U32> = [1, 1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      (Ac.shut.live(True{}, Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, e0, l0),
        %Equal.sym(Mm.Buffers, Su.Turn.sees(us, m, r, most), u, k0) : {(Vars.may(q, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), us, _) && Cfg.fine(q, Su.Shut(True{}, Su.Turn.on(us, m, _, 1n+b, r, most)))) == True{} : Bool};
        K.and.i(Vars.may(q, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), us, u), Cfg.fine(q, Su.Shut(True{}, Su.Turn.on(us, m, u, 1n+b, r, most))), both.may(Bool.not(Mk.Vars.mark(us, u) && Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r)), Mk.Sure.of(u, Mk.Two.of(us), Me.At(U32, us, Ma.Pc(), 0)) && Mem.may(q, us, u), Owns(us, u), z(Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r))(1)(1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm), y0), fine.shut(True{}, q, Su.Turn.on(us, m, u, 1n+b, r, most), fine.if(Su.Turn.fits(us, m, u, most) && Su.Turn.may(us, u, r), q, Md.Turn(1n+b, us, u, r), fine.turn(1n+b, q, us, u, r, g(1)(1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm))))))
    case False{} +e0 l0 +k0 y0:
      (z, g) = h
      +us : List<&2, U32> = [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      (Ac.shut.live(False{}, Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), left, two, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, e0, l0),
        %Equal.sym(Mm.Buffers, Su.Turn.sees(us, m, r, most), u, k0) : {(Vars.may(q, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), us, _) && Cfg.fine(q, Su.Shut(False{}, Su.Turn.on(us, m, _, 1n+b, r, most)))) == True{} : Bool};
        K.and.i(Vars.may(q, Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r), us, u), Cfg.fine(q, Su.Shut(False{}, Su.Turn.on(us, m, u, 1n+b, r, most))), both.may(Bool.not(Mk.Vars.mark(us, u) && Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r)), Mk.Sure.of(u, Mk.Two.of(us), Me.At(U32, us, Ma.Pc(), 0)) && Mem.may(q, us, u), Owns(us, u), z(Mk.Chosen([1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r))(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm), y0), fine.shut(False{}, q, Su.Turn.on(us, m, u, 1n+b, r, most), fine.if(Su.Turn.fits(us, m, u, most) && Su.Turn.may(us, u, r), q, Md.Turn(1n+b, us, u, r), fine.turn(1n+b, q, us, u, r, g(1)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm))))))

def act.end(+next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +w0: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: Done(Md.Shared(most) && U32.is_eq(left, 0), [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most)) -> Li.Live(Step(q, Md.Cfg.on{[1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, 1n+b, r}, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (l, g) = h
  step.sure(q, Md.Cfg.on{[1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, 1n+b, r}, most, Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r, g, l)

def act.of(o: Li.Other, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +s: Ac.Silent(stop, m2, most), t: Turns(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Step(q, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +w0, +w, +fs, +fe, +fm}:
      (f, tn) = t
      +short = {Md.Shared(most) && U32.is_eq(left, 0) : Bool}
      +l1 = Bool.pick(U32, short, 1, left)
      +us : List<&2, U32> = [1, l1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      +long = {long.pick(short, left, most, {==}) : Ac.Long(l1, most)}
      +x = {tn(1)(l1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm) : K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, us, m))}
      act.end(next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, act.at(short, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, {==}, K.p2.fst(Li.Live(Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), {Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most) == Md.Turn(1n+b, us, m, r) : Md.Cfg}, Ac.turned.fine(us, l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, x, {==}, long, s)),
        sees.same(us, m, r, most, looks.not(us, l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, most, K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, us, m), x), My.none(Su.Turn.touches(us, m), two, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, us, m), x)), long, s)), f, owns.pages(us, m, My.pages(Su.Turn.touches(us, m), two, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), My.Fine(two, Ma.Turn(), 0, 0, us, m), x)))))

def act.first.of(o: Li.Other, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +s: Ac.Silent(stop, m2, most), y: {Su.Early(Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), r) == True{} : Bool}, t: FirstTurns(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Step(q, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match o y:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +w0, +w, +fs, +fe, +fm} y0:
      ((f, ys), tn) = t
      +short = {Md.Shared(most) && U32.is_eq(left, 0) : Bool}
      +l1 = Bool.pick(U32, short, 1, left)
      +us : List<&2, U32> = [1, l1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      +long = {long.pick(short, left, most, {==}) : Ac.Long(l1, most)}
      +x = {tn(1)(l1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm) : K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Am.Fine(two, Ma.Turn(), 0, 0, us, m))}
      act.end(next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, act.at(short, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, {==}, K.p2.fst(Li.Live(Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), {Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most) == Md.Turn(1n+b, us, m, r) : Md.Cfg}, Ac.turned.early(us, l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, x, {==}, long, s, y0)),
        sees.same(us, m, r, most, looks.not(us, l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, most, K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Am.Fine(two, Ma.Turn(), 0, 0, us, m), x), Am.none(Su.Turn.touches(us, m), two, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Am.Fine(two, Ma.Turn(), 0, 0, us, m), x)), long, s)), f, owns.i(us, m, ys(1)(l1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm), Am.loose(Su.Turn.touches(us, m), two, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Am.Fine(two, Ma.Turn(), 0, 0, us, m), x)))))

def act.arrays.of(o: Li.Other, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +s: Ac.Silent(stop, m2, most), +n: Ac.Tells(m, most), t: Turns.arrays(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Step(q, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +w0, +w, +fs, +fe, +fm}:
      (f, tn) = t
      +short = {Md.Shared(most) && U32.is_eq(left, 0) : Bool}
      +l1 = Bool.pick(U32, short, 1, left)
      +us : List<&2, U32> = [1, l1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      +long = {long.pick(short, left, most, {==}) : Ac.Long(l1, most)}
      +x = {tn(1)(l1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm) : K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Ar.Fine(two, Ma.Turn(), 0, 0, us, m))}
      act.end(next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, act.at(short, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, {==}, K.p2.fst(Li.Live(Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), {Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most) == Md.Turn(1n+b, us, m, r) : Md.Cfg}, Ac.turned.arrays(us, l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, b, r, most, x, {==}, long, s, Ac.tells(us, m, most, n))),
        sees.same(us, m, r, most, looks.not(us, l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2, m, most, K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Ar.Fine(two, Ma.Turn(), 0, 0, us, m), x), Ar.none(Su.Turn.touches(us, m), two, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Ar.Fine(two, Ma.Turn(), 0, 0, us, m), x)), long, s)), f, owns.arrays(us, m, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Ar.Fine(two, Ma.Turn(), 0, 0, us, m), x))))

def act.pages.of(o: Li.Other, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +n: {Md.Gives(most) == False{} : Bool}, t: Turns.pages(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Step(q, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +w0, +w, +fs, +fe, +fm}:
      (f, tn) = t
      +short = {Md.Shared(most) && U32.is_eq(left, 0) : Bool}
      +l1 = Bool.pick(U32, short, 1, left)
      +us : List<&2, U32> = [1, l1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      +x = {tn(1)(l1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm) : K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Pg.Fine(two, Ma.Turn(), 0, 0, us, m))}
      act.end(next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, act.at(short, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, {==}, K.p2.fst(Li.Live(Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r), {Su.Turn.on(us, m, Su.Turn.sees(us, m, r, most), 1n+b, r, most) == Md.Turn(1n+b, us, m, r) : Md.Cfg}, Ac.turned.pages(us, two, Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), m, b, r, most, x, Ac.and.no(Su.Looks(us, m), Md.Gives(most), n), {==})),
        sees.same(us, m, r, most, Ac.and.no(Su.Looks(us, m), Md.Gives(most), n)), f, owns.pages(us, m, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, m), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Pg.Fine(two, Ma.Turn(), 0, 0, us, m), x))))

def act(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), +s: Ac.Silent(stop, m2, most), t: Turns(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Step(q, c, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Li.Live(Step(q, _, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  act.of(o, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, s, t)

def act.first(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Fresh(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), +s: Ac.Silent(stop, m2, most), t: FirstTurns(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Step(q, c, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, (y, e)) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Li.Live(Step(q, _, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  act.first.of(o, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, s, Ac.next.zero(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o, r, y), t)

def act.pages(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), +n: {Md.Gives(most) == False{} : Bool}, t: Turns.pages(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Step(q, c, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Li.Live(Step(q, _, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  act.pages.of(o, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, n, t)

def act.arrays(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), +s: Ac.Silent(stop, m2, most), +n: Ac.Tells(m, most), t: Turns.arrays(q, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Li.Live(Step(q, c, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Li.Live(Step(q, _, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)
  act.arrays.of(o, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, s, n, t)

def going(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      Aw.going.if(U32.is_ne(left, 0), Step(q, c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, {==}, h, act(q, c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, Unit{}, t))

def going.first(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.First(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: FirstTurns(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      Aw.going.if(U32.is_ne(left, 0), Step(q, c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, {==}, h, act.first(q, c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, Unit{}, t))

def going.pages(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns.pages(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2), +n: {Md.Gives(most) == False{} : Bool}) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      Aw.going.if(U32.is_ne(left, 0), Step(q, c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, {==}, h, act.pages(q, c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, n, t))

def going.arrays(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns.arrays(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2), +n: Ac.Tells(m, most)) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      Aw.going.if(U32.is_ne(left, 0), Step(q, c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, {==}, h, act.arrays(q, c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, Unit{}, n, t))

def ending(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns(q, two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2), +s: {(Su.Question(m2) && Md.Gives(most)) == False{} : Bool}) -> Aw.Stopped(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Aw.Stopped(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      (T.Go.left(left), (p, (ts, (%Aw.pick.same(U32.is_ne(left, 0), 0) : Li.Live(Step(q, c, most), T.Kept{_, T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}, p, Md.Rest{ts, gs, xs, qs}); act(q, c, left, two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, s, t)))))

# as Ac.Dry
def Dry(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  match stop:
    case True{}:
      Turns.arrays(q, two, pc, fp, alt, sp, acc, u, True{}, pc2, fp2, alt2, sp2, acc2, m2)
    case False{}:
      Unit

def dry.plain(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, h: Dry(q, two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Ac.Dry(two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2):
  match stop h:
    case True{} Tuple{_, t}:
      t
    case False{} _:
      Unit{}

# a turn that looks how many pages there are
def Took(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Type:
  @+stop: Bool -> @+pc2: U32 -> @+fp2: U32 -> @+alt2: U32 -> @+sp2: U32 -> @+acc2: U32 -> @+m2: Mm.Buffers -> Turns.pages(q, two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Dry(q, two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Li.Live(Step(q, c, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r)

def looks.turn(+next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +w0: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +k: {Su.Told(m) == True{} : Bool}, +ev: {Su.Turn.sees([1, Bool.pick(U32, Md.Shared(most) && U32.is_eq(left, 0), 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, r, most) == v : Mm.Buffers}, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: Turns.pages(q, two, pc, fp, alt, sp, acc, v, stop, pc2, fp2, alt2, sp2, acc2, m2), dr: Dry(q, two, pc, fp, alt, sp, acc, v, stop, pc2, fp2, alt2, sp2, acc2, m2)) ->
  Li.Live(Step(q, Md.Cfg.on{[1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm], m, 1n+b, r}, most), Ac.After(left, two, stop, pc2, fp2, alt2, sp2, acc2, m2), b, r):
  (f, tn) = t
  +short = {Md.Shared(most) && U32.is_eq(left, 0) : Bool}
  +l1 = Bool.pick(U32, short, 1, left)
  +us : List<&2, U32> = [1, l1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
  +g = {tn(1)(l1)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(w0)(w)(fs)(fe)(fm) : K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, us, v), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Pg.Fine(two, Ma.Turn(), 0, 0, us, v))}
  act.end(next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, act.at(short, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, v, stop, pc2, fp2, alt2, sp2, acc2, m2, b, r, most, {==}, Ac.turned.looks(us, Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2), two, m, v, b, r, most, ev, g, k,
    Ac.turned.dry(stop, us, l1, two, pc2, fp2, alt2, sp2, acc2, m2, v, most, Ac.long.pick(short, left, most, {==}), K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, us, v), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Pg.Fine(two, Ma.Turn(), 0, 0, us, v), g),
      Ac.dry.of(stop, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, l1, two, pc, fp, alt, sp, acc, v, pc2, fp2, alt2, sp2, acc2, m2, dry.plain(q, two, pc, fp, alt, sp, acc, v, stop, pc2, fp2, alt2, sp2, acc2, m2, dr))), {==}), ev, f, owns.pages(us, v, K.p2.snd(T.Is(R.Run(Ma.Turn(), 0, 0, us, v), Ac.After(l1, two, stop, pc2, fp2, alt2, sp2, acc2, m2)), Pg.Fine(two, Ma.Turn(), 0, 0, us, v), g))))

def full.at(short: Bool, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +w0: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> {Su.Full(short, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]) == [1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm] : List<&2, U32>}:
  match short:
    case True{}:
      {==}
    case False{}:
      {==}

def looks.of(o: Li.Other, +q: Rule, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +k: {Su.Told(m) == True{} : Bool}) -> Sigma<&2, &1, Mm.Buffers, u => Ac.More(m, u, most) & Ac.Seen(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Took(q, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, left, two, pc, fp, alt, sp, acc, u, b, r, most)>:
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +w0, +w, +fs, +fe, +fm}:
      +short = {Md.Shared(most) && U32.is_eq(left, 0) : Bool}
      +vs : List<&2, U32> = [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      +us : List<&2, U32> = [1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm]
      +v = Su.Turn.sees(us, m, r, most)
      (v, (Ac.more.if(Su.Looks(us, m) && Md.Gives(most), m, Su.Gift(m, Su.Blind(us, m), r), most), ((Li.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm}, (Su.Turn.fits(us, m, v, most) && Su.Turn.may(us, v, r), ({==},
        %Equal.sym(List<&2, U32>, Su.Full(short, vs), us, full.at(short, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, left, two, pc, fp, alt, sp, acc, m)) : {Su.Turns.on(short, _, m, 1n+b, r, most) == Su.Shut(short, Su.Turn.if(Su.Turn.fits(us, m, v, most) && Su.Turn.may(us, v, r), Md.Turn(1n+b, _, v, r))) : Md.Cfg};
        {==}))),
        +stop => +pc2 => +fp2 => +alt2 => +sp2 => +acc2 => +m2 => t => dr => looks.turn(next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, w0, w, fs, fe, fm, q, left, two, pc, fp, alt, sp, acc, m, v, b, r, most, k, {==}, stop, pc2, fp2, alt2, sp2, acc2, m2, t, dr))))

def looks.live(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, 1n+b, r), k: {Su.Told(m) == True{} : Bool}) -> Sigma<&2, &1, Mm.Buffers, u => Ac.More(m, u, most) & Ac.Seen(c, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Took(q, c, left, two, pc, fp, alt, sp, acc, u, b, r, most)>:
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, 1n+b, r}, e) : Sigma<&2, &1, Mm.Buffers, u => Ac.More(m, u, most) & Ac.Seen(_, left, two, pc, fp, alt, sp, acc, m, u, 1n+b, r, most) & Took(q, _, left, two, pc, fp, alt, sp, acc, u, b, r, most)>
  looks.of(o, q, left, two, pc, fp, alt, sp, acc, m, b, r, most, k)

def Takes(+q: Rule, +c: Md.Cfg, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Type:
  @+stop: Bool -> @+pc2: U32 -> @+fp2: U32 -> @+alt2: U32 -> @+sp2: U32 -> @+acc2: U32 -> @+m2: Mm.Buffers -> Turns.pages(q, two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Dry(q, two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Aw.Then(stop, Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)

def Looked(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => Ac.More(m, u, most) & Ac.Seen(c, left, two, pc, fp, alt, sp, acc, m, u, b, Md.Rest{ts, gs, xs, qs}, most) & Takes(q, c, two, pc, fp, alt, sp, acc, u, gs, xs, qs, most)>

def looks.in(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +p: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +h: L.Le(1n+U32.to_nat(left), 1n+p), k: Sigma<&2, &1, Mm.Buffers, u => Ac.More(m, u, most) & Ac.Seen(c, left, two, pc, fp, alt, sp, acc, m, u, 1n+p, Md.Rest{ts, gs, xs, qs}, most) & Took(q, c, left, two, pc, fp, alt, sp, acc, u, p, Md.Rest{ts, gs, xs, qs}, most)>) -> Looked(q, c, left, two, pc, fp, alt, sp, acc, m, 1n+p, ts, gs, xs, qs, most):
  (+u2, (mo, (se, tk))) = k
  (u2, (mo, (se, +stop => +pc2 => +fp2 => +alt2 => +sp2 => +acc2 => +m2 => t => dr =>
    Aw.then.if(stop, Step(q, c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, h, tk(stop)(pc2)(fp2)(alt2)(sp2)(acc2)(m2)(t)(dr)))))

def looks(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), k: {Su.Told(m) == True{} : Bool}) -> Looked(q, c, left, two, pc, fp, alt, sp, acc, m, b, ts, gs, xs, qs, most):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Looked(q, c, left, two, pc, fp, alt, sp, acc, m, 0n, ts, gs, xs, qs, most), h)
    case 1n++p Tuple{l, +h}:
      looks.in(q, c, left, two, pc, fp, alt, sp, acc, m, p, ts, gs, xs, qs, most, h, looks.live(q, c, left, two, pc, fp, alt, sp, acc, m, p, Md.Rest{ts, gs, xs, qs}, most, l, k))

def Served(+q: Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, -r: Md.Rest, -most: U32, -st: U32, -a: U32, -n: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m5 => K.P2({Step(q, c, most) == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg}, K.P2(Ov.Kept(m5, pc, fp, alt, sp, acc), Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)))>

# what is asked, from the words of control
def asked(+m: Mm.Buffers, +fp: U32, +st: U32, +a: U32, s: Ov.Reads(m, 0, 0, st), i: Ov.Reads(m, 0, 3, a), h: {Asks.of(Some{st}, Some{fp}, Some{a}, Me.Read(m, 0, 5)) == True{} : Bool}) -> Asked(m, fp):
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 0, 0), Some{st}, s) : {Asks.of(_, Some{fp}, Me.Read(m, 0, 3), Me.Read(m, 0, 5)) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 0, 3), Some{a}, i) : {Asks.of(Some{st}, Some{fp}, _, Me.Read(m, 0, 5)) == True{} : Bool}
  h

def asked.five(+m: Mm.Buffers, +fp: U32, +st: U32, +a: U32, five: Ov.Reads(m, 0, 5, 0), h: {Asks.of(Some{st}, Some{fp}, Some{a}, Some{0}) == True{} : Bool}) -> {Asks.of(Some{st}, Some{fp}, Some{a}, Me.Read(m, 0, 5)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 0, 5), Some{0}, five) : {Asks.of(Some{st}, Some{fp}, Some{a}, _) == True{} : Bool}
  h

# for pages of the memory or of the flat arrays: fl says which
def asked.pages(+fp: U32, +a: U32, +nz: {U32.is_ne(fp, 0) == True{} : Bool}, +e: {Bool.or(U32.is_eq(a, 1), U32.is_eq(a, 2)) == True{} : Bool}) -> {Asks.of(Some{4}, Some{fp}, Some{a}, Some{0}) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_ne(fp, 0), True{}, nz) : {Bool.and(_, Bool.and(Bool.or(U32.is_eq(a, 1), U32.is_eq(a, 2)), True{})) == True{} : Bool}
  %Equal.sym(Bool, Bool.or(U32.is_eq(a, 1), U32.is_eq(a, 2)), True{}, e) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

def over(+q: Rule, +c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, +most: U32, +st: U32, +a: U32, +n: U32, g: Lo.Big(m), +l: Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, r), s: Ov.Reads(m, 0, 0, st), i: Ov.Reads(m, 0, 3, a), j: Ov.Reads(m, 0, 4, n), +h: Asked(m, fp)) ->
  Served(q, c, m, pc, fp, alt, sp, acc, r, most, st, a, n):
  %Equal.sym(Md.Cfg, Step(q, c, most), Su.Step(c, most), step.same(q, c, most, over.fine(q, c, left, pc, fp, alt, sp, two, acc, m, b, r, most, l, h))) :
    Sigma<&2, &2, Mm.Buffers, m5 => K.P2({_ == Su.After(st, a, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg}, K.P2(Ov.Kept(m5, pc, fp, alt, sp, acc), Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)))>
  Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, r, most, st, a, n, g, l, s, i, j)

# The rules of ../does.bend, with the operation
# ---------------------------------------------

def none(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n), o: Calm(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m2):
  (fine.calm(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, o), D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h))

# a jump to a function
def none.hop(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n), +hp: {Hop.can(ru, n, sp) == True{} : Bool}, o: Calm.any(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m2):
  (fine.hop(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, hp, o), D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h))

# a jump to a function where the machine ends
def none.ends(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, True{}, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), q2: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, True{}, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n), o: Calm.any(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, True{}, next2, fp2, alt2, sp2, acc2, m2):
  (fine.calm.any(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, hops.ends(ru, two, pc, fp, alt, sp, acc, m, next2, fp2, alt2, sp2, acc2, m2, D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, True{}, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q2, h)), o), D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, True{}, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h))

# the same for a mark that is a jump for the model
def none.front(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n), +fr: Free(two, m, pc), +hp: {Bool.not(Hop.op(n)) == True{} : Bool}, o: K.P2(Qu.Is(n), Mz.Yes(Mz.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0)))) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m2):
  (fine.front(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, fr, hp, o), D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h))

# the same for an operation that touches the memory, where that is allowed
def none.of(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n), +o: Is(n), t: Mem(Rule.zo(ru), n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m2):
  (fine.ins(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, free(Rule.zo(ru), two, m, pc, fp, n, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), o), cell.not(n, o), hops.can(ru, two, pc, fp, alt, sp, acc, m, n, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), hop.is(ru, n, sp, o)), t), D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h))

def one(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 1, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, +pl: My.Yes(My.Puts(two, S.Place(to, d2))), o: Calm(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m3):
  (fine.calm(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, o), D.one(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h, hw, pl))

# a jump to a function, with a value
def one.hop(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 1, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, +pl: My.Yes(My.Puts(two, S.Place(to, d2))), +hp: {Hop.can(ru, n, sp) == True{} : Bool}, o: Calm.any(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m3):
  (fine.hop(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, hp, o), D.one(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h, hw, pl))

def both(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +i: Mt.Ins(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 2, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw2: {T.Puts(m3, 0, U32.add(S.Place(to, d2), 2), y1, y2) == Some{m4} : Maybe<&2, Mm.Buffers>}, +a: {U32.add(U32.add(S.Place(to, d2), 2), 1) == U32.add(S.Place(to, d2), 3) : U32}, +pl: My.Yes(My.Puts(two, S.Place(to, d2))), +pl2: My.Yes(My.Puts(two, U32.add(S.Place(to, d2), 2))), o: Calm(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m4):
  (fine.calm(ru, n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, i, o), D.both(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, m4, ins.plain(two, Rule.zo(ru), m, pc, fp, n, e1, d1, x1, x2, y1, y2, i), q, h, hw, hw2, a, pl, pl2))
