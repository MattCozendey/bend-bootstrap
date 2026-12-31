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
import ../tail.bend as T
import ../step.bend as S
import ../does.bend as D
import ../may.bend as My
import ../answers.bend as An
import ../pages.bend as Pa
import ../arrays.bend as Aa
import ../wait.bend as Wa
import ./model.bend as Md
import ./live.bend as Li
import ./low.bend as Lo
import ./over.bend as Ov
import ./act.bend as Ac
import ./awake.bend as Aw
import ./sure.bend as Su
import ./quiet.bend as Qu
import ./other.bend as Ot
import ./cell.bend as Qc

# Steps under a rule
# ==================
#
# As Step and Steps of ./sure.bend, but a turn that does what the rule does not allow has no next state. The rule says at which addresses the frame of a fork may be pushed. So all that is shown of these steps holds for each
# rule, and says of each turn that it kept the rule.

# forks: the low halves of the pointers to the frames that may be pushed, or none when each may be
type Rule is Data:
  Rule{forks: Maybe<&2, List<&2, U32>>}

def Rule.has(q: Rule, +x: U32) -> Bool:
  match q:
    case Rule{Some{fs}}:
      My.Among(fs, x)
    case Rule{None{}}:
      True{}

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

def Run.fine(run: Maybe<&2, U32>, asks: Bool, q: Rule, d: Md.Cfg) -> Bool:
  match run:
    case Some{0}:
      asks
    case Some{_}:
      Cfg.fine(q, d)
    case None{}:
      True{}

# the step from c to d. The end of a dispatch is no turn, and there the machine asks as it should
def Guard(q: Rule, c: Md.Cfg, d: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.on{+vs, +m, _, _}:
      Run.fine(Me.At(U32, vs, 0, 0), Asks.fine(vs, m), q, d)
    case _:
      True{}

def Step(q: Rule, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  Su.Turn.if(Guard(q, c, Su.Step(c, most)), Su.Step(c, most))

def Steps(+q: Rule, k: Nat, +c: Md.Cfg, +most: U32) -> Md.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Steps(q, p, Step(q, c, most), most)

# The steps are those of ./sure.bend
# ----------------------------------

def step.same(+q: Rule, +c: Md.Cfg, +most: U32, h: {Guard(q, c, Su.Step(c, most)) == True{} : Bool}) -> {Step(q, c, most) == Su.Step(c, most) : Md.Cfg}:
  %Equal.sym(Bool, Guard(q, c, Su.Step(c, most)), True{}, h) : {Su.Turn.if(_, Su.Step(c, most)) == Su.Step(c, most) : Md.Cfg}
  {==}

def steps.succ(+q: Rule, k: Nat, +c: Md.Cfg, +most: U32) -> {Steps(q, 1n+k, c, most) == Step(q, Steps(q, k, c, most), most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.succ(q, p, Step(q, c, most), most)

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
def Fine(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+next: U32 -> @+code: U32 -> @+pe: U32 -> @+pa: U32 -> @+pb: U32 -> @+pd: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+rl: U32 -> @+rh: U32 -> @+many: U32 -> @+to: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> End.fine(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), q)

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

def up.short(short: Bool, +q: Rule, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest,
  h: End.fine(R.Run(Ma.Turn(), 0, 0, [1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), q)) -> {Cfg.fine(q, Su.Shut(short, Md.Turn(b, Su.Full(short, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]), m, r))) == True{} : Bool}:
  match short:
    case True{}:
      +vs : List<&2, U32> = [1, 1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]
      fine.shut(True{}, q, Md.Turn(b, vs, m, r), fine.turn(b, q, vs, m, r, h))
    case False{}:
      fine.turn(b, q, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, r, h)

def up.vars(o: Li.Other, +q: Rule, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: Fine(q, two, pc, fp, alt, sp, acc, m)) ->
  {Guard(q, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, Su.Free(Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, most)) == True{} : Bool}:
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      up.short(Md.Gives(most) && U32.is_eq(left, 0), q, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, m, b, r, h(1)(Bool.pick(U32, Md.Gives(most) && U32.is_eq(left, 0), 1, left))(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok)(u)(w)(fs)(fe)(fm))

def up(+q: Rule, +c: Md.Cfg, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, b, r), h: Fine(q, two, pc, fp, alt, sp, acc, m)) -> {Guard(q, c, Su.Free(c, most)) == True{} : Bool}:
  (+w, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, e) : {Guard(q, _, Su.Free(_, most)) == True{} : Bool}
  up.vars(w, q, left, pc, fp, alt, sp, two, acc, m, b, r, most, h)

def Asked(+m: Mm.Buffers, +fp: U32) -> Data:
  {Asks.of(Me.Read(m, 0, 0), Some{fp}, Me.Read(m, 0, 3), Me.Read(m, 0, 5)) == True{} : Bool}

# the same for the step that is that one
def up.same(+q: Rule, +c: Md.Cfg, +most: U32, +e: {Su.Step(c, most) == Su.Free(c, most) : Md.Cfg}, g: {Guard(q, c, Su.Free(c, most)) == True{} : Bool}) -> {Step(q, c, most) == Su.Step(c, most) : Md.Cfg}:
  step.same(q, c, most, (%Equal.sym(Md.Cfg, Su.Step(c, most), Su.Free(c, most), e) : {Guard(q, c, _) == True{} : Bool}; g))

def over.vars(w: Li.Other, +q: Rule, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +d: Md.Cfg, +h: Asked(m, fp)) -> {Guard(q, Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, d) == True{} : Bool}:
  match w:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      h

def over.fine(+q: Rule, +c: Md.Cfg, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, l: Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, r), +h: Asked(m, fp)) -> {Guard(q, c, Su.Step(c, most)) == True{} : Bool}:
  (+w, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, e) : {Guard(q, _, Su.Step(_, most)) == True{} : Bool}
  over.vars(w, q, left, pc, fp, alt, sp, two, acc, m, b, r, Su.Step(Md.Cfg.on{Li.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, w), m, b, r}, most), h)

def end.other(e: R.End(), +q: Rule, +vs: List<&2, U32>, +m: Mm.Buffers, +o: {Qu.Turn.other(vs, m) == True{} : Bool}, +run: {R.Run(Ma.Turn(), 0, 0, vs, m) == e : R.End()}) -> End.fine(e, q):
  match e:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +u}}:
      other(q, ws, u, Ot.other(vs, m, Me.St{ws, u}, o, run))

def fine.other(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +o: Qu.Other(m, pc)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    end.other(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), q, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, o, {==})

def end.made(e: R.End(), +q: Rule, +rl: U32, +rh: U32, +g: {Good(q, rl, rh) == True{} : Bool}, h: Qc.Left(e, rl, rh)) -> End.fine(e, q):
  match e:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +u}}:
      made(q, ws, u, rl, rh, h, g)

def fine.made(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +rl: U32, +rh: U32, +g: {Good(q, rl, rh) == True{} : Bool}, h: Qc.Gives(two, pc, fp, alt, sp, acc, m, rl, rh)) -> Fine(q, two, pc, fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl0 => +rh0 => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    end.made(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many, to, ok, u, w, fs, fe, fm], m), q, rl, rh, g, h(run)(left)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl0)(rh0)(many)(to)(ok)(u)(w)(fs)(fe)(fm))

# a turn that keeps the rule
def Turns(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine(q, two, pc, fp, alt, sp, acc, m), _ => S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

# The rules for a turn, as in ./act.bend and ./awake.bend
# -------------------------------------------------------

def going.by(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, g: {Guard(q, c, Su.Free(c, most)) == True{} : Bool}, h: K.P2(Aw.At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), {Su.Step(c, most) == Su.Free(c, most) : Md.Cfg})) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (a, +e) = h
  %Equal.sym(Md.Cfg, Step(q, c, most), Su.Step(c, most), up.same(q, c, most, e, g)) : Aw.At(_, m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)
  a

def going(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (+l, h) = u
  (f, tn) = t
  going.by(q, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, gs, xs, qs, most, up(q, c, left, pc, fp, alt, sp, two, acc, m, b, Md.Rest{ts, gs, xs, qs}, most, l, f), Aw.going.both(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, b, ts, gs, xs, qs, most, (l, h), tn))

# a turn that reads the answer of the host, or the word 34, and keeps the rule
def FirstTurns(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine(q, two, pc, fp, alt, sp, acc, m), _ => An.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

def answer.other(+m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: An.step_Ins(m, pc, fp, n, e, d, xl, xh, yl, yh), h: Qu.Is(n)) -> Qu.Other(m, pc):
  (+c, (_, (_, (_, (_, ((ec, _), ((en, _), _))))))) = i
  Qu.other.at(m, pc, c, n, ec, en, h)

def Turns.pages(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine(q, two, pc, fp, alt, sp, acc, m), _ => Pa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

def pages.other(+m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: Pa.step_Ins(m, pc, fp, n, e, d, xl, xh, yl, yh), h: Qu.Is(n)) -> Qu.Other(m, pc):
  (+c, (_, (_, (_, (_, ((ec, _), ((en, _), _))))))) = i
  Qu.other.at(m, pc, c, n, ec, en, h)

def Turns.arrays(+q: Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  Sigma<&1, &1, Fine(q, two, pc, fp, alt, sp, acc, m), _ => Aa.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

def arrays.other(+m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: Aa.step_Ins(m, pc, fp, n, e, d, xl, xh, yl, yh), h: Qu.Is(n)) -> Qu.Other(m, pc):
  (+c, (_, (_, (_, (_, ((ec, _), ((en, _), _))))))) = i
  Qu.other.at(m, pc, c, n, ec, en, h)

def going.first.by(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, g: {Guard(q, c, Su.Free(c, most)) == True{} : Bool}, h: K.P2(Aw.At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), {Su.Step(c, most) == Su.Free(c, most) : Md.Cfg})) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (a, +e) = h
  %Equal.sym(Md.Cfg, Step(q, c, most), Su.Step(c, most), up.same(q, c, most, e, g)) : Aw.At(_, m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)
  a

def going.first(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.First(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: FirstTurns(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (+l, h) = u
  (f, tn) = t
  going.first.by(q, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, gs, xs, qs, most, up(q, c, left, pc, fp, alt, sp, two, acc, m, b, Md.Rest{ts, gs, xs, qs}, most, Li.fresh.live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}, l), f), Aw.going.first.both(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, b, ts, gs, xs, qs, most, (l, h), tn))

def going.pages.by(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, g: {Guard(q, c, Su.Free(c, most)) == True{} : Bool}, h: K.P2(Aw.At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), {Su.Step(c, most) == Su.Free(c, most) : Md.Cfg})) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (a, +e) = h
  %Equal.sym(Md.Cfg, Step(q, c, most), Su.Step(c, most), up.same(q, c, most, e, g)) : Aw.At(_, m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)
  a

def going.pages(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns.pages(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2), n: {Md.Gives(most) == False{} : Bool}) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (+l, h) = u
  (f, tn) = t
  going.pages.by(q, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, gs, xs, qs, most, up(q, c, left, pc, fp, alt, sp, two, acc, m, b, Md.Rest{ts, gs, xs, qs}, most, l, f), Aw.going.pages(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, b, ts, gs, xs, qs, most, (l, h), tn, n))

def going.arrays(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns.arrays(q, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2), n: Ac.Tells(m, most)) -> Aw.At(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (+l, h) = u
  (f, tn) = t
  going.pages.by(q, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, gs, xs, qs, most, up(q, c, left, pc, fp, alt, sp, two, acc, m, b, Md.Rest{ts, gs, xs, qs}, most, l, f), Aw.going.arrays(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, b, ts, gs, xs, qs, most, (l, h), tn, n))

def ending.by(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, g: {Guard(q, c, Su.Free(c, most)) == True{} : Bool}, h: K.P2(Aw.Stopped(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), {Su.Step(c, most) == Su.Free(c, most) : Md.Cfg})) -> Aw.Stopped(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (a, +e) = h
  %Equal.sym(Md.Cfg, Step(q, c, most), Su.Step(c, most), up.same(q, c, most, e, g)) : Aw.Stopped(_, m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)
  a

def ending(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Turns(q, two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2), s: {(Su.Question(m2) && Md.Gives(most)) == False{} : Bool}) -> Aw.Stopped(Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (+l, h) = u
  (f, tn) = t
  ending.by(q, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, gs, xs, qs, most, up(q, c, left, pc, fp, alt, sp, two, acc, m, b, Md.Rest{ts, gs, xs, qs}, most, l, f), Aw.ending.both(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, b, ts, gs, xs, qs, most, (l, h), tn, s))

# a turn that looks how many pages there are
def seen.short(short: Bool, +q: Rule, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +may: Bool,
  h: End.fine(R.Run(Ma.Turn(), 0, 0, [1, Bool.pick(U32, short, 1, left), pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), q)) -> {Cfg.fine(q, Su.Shut(short, Su.Turn.if(may, Md.Turn(b, Su.Full(short, [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]), m, r)))) == True{} : Bool}:
  match short:
    case True{}:
      +vs : List<&2, U32> = [1, 1, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]
      fine.shut(True{}, q, Su.Turn.if(may, Md.Turn(b, vs, m, r)), fine.if(may, q, Md.Turn(b, vs, m, r), fine.turn(b, q, vs, m, r, h)))
    case False{}:
      +vs : List<&2, U32> = [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]
      fine.if(may, q, Md.Turn(b, vs, m, r), fine.turn(b, q, vs, m, r, h))

def seen.fine(o: Li.Other, +q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +u: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ok: Bool,
  +e: {c == Md.Cfg.on{Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r} : Md.Cfg}, +e2: {Su.Step(c, most) == Su.Shut(Md.Gives(most) && U32.is_eq(left, 0), Su.Turn.if(ok, Md.Turn(b, Su.Full(Md.Gives(most) && U32.is_eq(left, 0), Li.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o)), u, r))) : Md.Cfg}, h: Fine(q, two, pc, fp, alt, sp, acc, u)) -> {Guard(q, c, Su.Step(c, most)) == True{} : Bool}:
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok1, +u1, +w, +fs, +fe, +fm}:
      +vs : List<&2, U32> = [1, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok1, u1, w, fs, fe, fm]
      +s = {Md.Gives(most) && U32.is_eq(left, 0) : Bool}
      %Equal.sym(Md.Cfg, Su.Step(c, most), Su.Shut(s, Su.Turn.if(ok, Md.Turn(b, Su.Full(s, vs), u, r))), e2) : {Guard(q, c, _) == True{} : Bool}
      %Equal.sym(Md.Cfg, c, Md.Cfg.on{vs, m, b, r}, e) : {Guard(q, _, Su.Shut(s, Su.Turn.if(ok, Md.Turn(b, Su.Full(s, vs), u, r)))) == True{} : Bool}
      seen.short(s, q, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok1, u1, w, fs, fe, fm, u, b, r, ok, h(1)(Bool.pick(U32, s, 1, left))(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl)(rh)(many)(to)(ok1)(u1)(w)(fs)(fe)(fm))

def Takes(+q: Rule, +c: Md.Cfg, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Type:
  @+stop: Bool -> @+pc2: U32 -> @+fp2: U32 -> @+alt2: U32 -> @+sp2: U32 -> @+acc2: U32 -> @+m2: Mm.Buffers -> Turns.pages(q, two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2) -> Aw.Then(stop, Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)

def Looked(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => Ac.More(m, u, most) & Ac.Seen(c, left, two, pc, fp, alt, sp, acc, m, u, b, Md.Rest{ts, gs, xs, qs}, most) & Takes(q, c, two, pc, fp, alt, sp, acc, u, gs, xs, qs, most)>

def looks.turn(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +u: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, 
  se: Ac.Seen(c, left, two, pc, fp, alt, sp, acc, m, u, b, Md.Rest{ts, gs, xs, qs}, most), tk: Aw.Takes(c, two, pc, fp, alt, sp, acc, u, gs, xs, qs, most), t: Turns.pages(q, two, pc, fp, alt, sp, acc, u, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Aw.Then(stop, Step(q, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  (+o, (+ok, (+e, +e2))) = se
  (f, tn) = t
  %Equal.sym(Md.Cfg, Step(q, c, most), Su.Step(c, most), step.same(q, c, most, seen.fine(o, q, c, left, two, pc, fp, alt, sp, acc, m, u, b, Md.Rest{ts, gs, xs, qs}, most, ok, e, e2, f))) : Aw.Then(stop, _, m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)
  tk(stop)(pc2)(fp2)(alt2)(sp2)(acc2)(m2)(tn)

def looks.by(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, h: Aw.Looked(c, left, two, pc, fp, alt, sp, acc, m, b, ts, gs, xs, qs, most)) -> Looked(q, c, left, two, pc, fp, alt, sp, acc, m, b, ts, gs, xs, qs, most):
  (+u, (mo, (+se, tk))) = h
  (u, (mo, (se, +stop => +pc2 => +fp2 => +alt2 => +sp2 => +acc2 => +m2 => t => looks.turn(q, c, left, two, pc, fp, alt, sp, acc, m, u, b, ts, gs, xs, qs, most, stop, pc2, fp2, alt2, sp2, acc2, m2, se, tk, t))))

def looks(+q: Rule, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), k: {Su.Told(m) == True{} : Bool}) -> Looked(q, c, left, two, pc, fp, alt, sp, acc, m, b, ts, gs, xs, qs, most):
  looks.by(q, c, left, two, pc, fp, alt, sp, acc, m, b, ts, gs, xs, qs, most, Aw.looks(c, left, two, pc, fp, alt, sp, acc, m, b, ts, gs, xs, qs, most, u, k))

def Served(+q: Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, -r: Md.Rest, -most: U32, -st: U32, -a: U32, -n: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m5 => K.P2({Step(q, c, most) == Su.After(st, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg}, K.P2(Ov.Kept(m5, pc, fp, alt, sp, acc), Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)))>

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
    Sigma<&2, &2, Mm.Buffers, m5 => K.P2({_ == Su.After(st, Md.Serve(st, m5, a, n, r, most), most) : Md.Cfg}, K.P2(Ov.Kept(m5, pc, fp, alt, sp, acc), Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)))>
  Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, r, most, st, a, n, g, l, s, i, j)

# The rules of ../does.bend, with the operation
# ---------------------------------------------

def none(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +i: S.Ins(m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n), o: Qu.Is(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m2):
  (fine.other(ru, two, pc, fp, alt, sp, acc, m, Qu.other(m, pc, fp, n, e1, d1, x1, x2, y1, y2, i, o)), D.none(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, i, q, h))

def one(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +i: S.Ins(m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 1, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, +pl: My.Yes(My.Puts(two, S.Place(to, d2))), o: Qu.Is(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m3):
  (fine.other(ru, two, pc, fp, alt, sp, acc, m, Qu.other(m, pc, fp, n, e1, d1, x1, x2, y1, y2, i, o)), D.one(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, i, q, h, hw, pl))

def both(+ru: Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +i: S.Ins(m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 2, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw2: {T.Puts(m3, 0, U32.add(S.Place(to, d2), 2), y1, y2) == Some{m4} : Maybe<&2, Mm.Buffers>}, +a: {U32.add(U32.add(S.Place(to, d2), 2), 1) == U32.add(S.Place(to, d2), 3) : U32}, +pl: My.Yes(My.Puts(two, S.Place(to, d2))), +pl2: My.Yes(My.Puts(two, U32.add(S.Place(to, d2), 2))), o: Qu.Is(n)) ->
  Turns(ru, two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m4):
  (fine.other(ru, two, pc, fp, alt, sp, acc, m, Qu.other(m, pc, fp, n, e1, d1, x1, x2, y1, y2, i, o)), D.both(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, m4, i, q, h, hw, hw2, a, pl, pl2))
