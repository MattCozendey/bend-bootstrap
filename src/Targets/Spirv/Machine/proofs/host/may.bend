import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ./model.bend as Md
import ./serve.bend as Sr
import ./turns.bend as Tu
import ./sure.bend as Su

# The words of control that the steps of a program touch
# ======================================================
#
# LEMMA free: where the guarded steps (./sure.bend) do not go bad, they are the steps of the model.
# LEMMA sure.may: and each turn of theirs touches only the words that it may touch.

# the next step of c, when it is a turn
def Run.may(run: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest) -> Bool:
  match run:
    case Some{0}:
      True{}
    case Some{_}:
      Su.Turn.may(vs, m, r)
    case None{}:
      True{}

def Cfg.may(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.on{+vs, +m, _, +r}:
      Run.may(Me.At(U32, vs, 0, 0), vs, m, r)
    case _:
      True{}

# the first k steps from c on
def Steps.may(k: Nat, +c: Md.Cfg, +most: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Cfg.may(c) && Steps.may(p, Md.Step(c, most), most)

# One step
# --------

def Sound(c: Md.Cfg) -> Data:
  {Tu.is_bad(c) == False{} : Bool}

# the guarded step is bad, or it is the step of the model and it is fine
def Case(+a: Md.Cfg, +b: Md.Cfg, +ok: Bool) -> Type:
  {a == Md.Cfg.bad{} : Md.Cfg} | K.P2({a == b : Md.Cfg}, {ok == True{} : Bool})

def turn.case(ok: Bool, +b: Md.Cfg) -> Case(Su.Turn.if(ok, b), b, ok):
  match ok:
    case True{}:
      Inr{({==}, {==})}
    case False{}:
      Inl{{==}}

# a word that is not zero
def Cases.word(n: Nat, +x: Md.Cfg, +o: Bool) -> Sr.Cases(n, _ => K.P2({x == x : Md.Cfg}, {o == o : Bool})):
  match n:
    case 0n: {==}
    case 1n+p: (r => ({==}, {==}), Cases.word(p, x, o))

def another(w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, z: {Sr.Zero(Nu.n32(), w) == False{} : Bool}) ->
  K.P2({Su.Step.on(Some{U32{w}}, vs, m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}, {Run.may(Some{U32{w}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}):
  Sr.lowest(Nu.n32(), x => K.P2({Su.Step.on(Some{U32{x}}, vs, m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}, {Run.may(Some{U32{x}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}), w, z,
    Cases.word(Nu.n32(), Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)), Su.Turn.may(vs, m, r)))

def word.case(z: Bool, +w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}) ->
  Case(Su.Step.on(Some{U32{w}}, vs, m, b, r, most), Md.Step.on(Some{U32{w}}, vs, m, b, r, most), Run.may(Some{U32{w}}, vs, m, r)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Sr.zero.is(Nu.n32(), w, e)) : Case(Su.Step.on(Some{U32{_}}, vs, m, b, r, most), Md.Step.on(Some{U32{_}}, vs, m, b, r, most), Run.may(Some{U32{_}}, vs, m, r))
      Inr{({==}, {==})}
    case False{}:
      %Equal.sym(Md.Cfg, Su.Step.on(Some{U32{w}}, vs, m, b, r, most), Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)), K.p2.fst({Su.Step.on(Some{U32{w}}, vs, m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}, {Run.may(Some{U32{w}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}, another(w, vs, m, b, r, most, e))) : Case(_, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), Run.may(Some{U32{w}}, vs, m, r))
      %Equal.sym(Bool, Run.may(Some{U32{w}}, vs, m, r), Su.Turn.may(vs, m, r), K.p2.snd({Su.Step.on(Some{U32{w}}, vs, m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}, {Run.may(Some{U32{w}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}, another(w, vs, m, b, r, most, e))) : Case(Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)), Md.Step.on(Some{U32{w}}, vs, m, b, r, most), _)
      %Equal.sym(Md.Cfg, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), Md.Turn(b, vs, m, r), Tu.another(w, vs, m, b, r, most, e)) : Case(Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)), _, Su.Turn.may(vs, m, r))
      turn.case(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r))

def on.case(y: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Case(Su.Step.on(y, vs, m, b, r, most), Md.Step.on(y, vs, m, b, r, most), Run.may(y, vs, m, r)):
  match y:
    case Some{U32{+w}}:
      word.case(Sr.Zero(Nu.n32(), w), w, vs, m, b, r, most, {==})
    case None{}:
      Inl{{==}}

def step.case(c: Md.Cfg, +most: U32) -> Case(Su.Step(c, most), Md.Step(c, most), Cfg.may(c)):
  match c:
    case Md.Cfg.on{+vs, +m, +b, +r}:
      on.case(Me.At(U32, vs, 0, 0), vs, m, b, r, most)
    case Md.Cfg.end{_}:
      Inr{({==}, {==})}
    case Md.Cfg.bad{}:
      Inl{{==}}

# Each number of steps
# --------------------

def stuck(k: Nat, +most: U32) -> {Su.Steps(k, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      stuck(p, most)

def Both(+k: Nat, +c: Md.Cfg, +most: U32) -> Data:
  K.P2({Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}, {Steps.may(k, c, most) == True{} : Bool})

def both.step(+p: Nat, +c: Md.Cfg, +most: U32, k: Case(Su.Step(c, most), Md.Step(c, most), Cfg.may(c)), h: Sound(Su.Steps(p, Su.Step(c, most), most)),
  ih: @+d: Md.Cfg -> Sound(Su.Steps(p, d, most)) -> Both(p, d, most)) -> Both(1n+p, c, most):
  match k:
    case Inl{e}:
      K.ft(Both(1n+p, c, most), Equal.trans(Bool, True{}, Tu.is_bad(Su.Steps(p, Su.Step(c, most), most)), False{},
        (%Equal.sym(Md.Cfg, Su.Step(c, most), Md.Cfg.bad{}, e) : {True{} == Tu.is_bad(Su.Steps(p, _, most)) : Bool};
         %Equal.sym(Md.Cfg, Su.Steps(p, Md.Cfg.bad{}, most), Md.Cfg.bad{}, stuck(p, most)) : {True{} == Tu.is_bad(_) : Bool}; {==}), h))
    case Inr{Tuple{+e, o}}:
      %Equal.sym(Bool, Cfg.may(c), True{}, o) : K.P2({Su.Steps(p, Su.Step(c, most), most) == Md.Steps(p, Md.Step(c, most), most) : Md.Cfg}, {(_ && Steps.may(p, Md.Step(c, most), most)) == True{} : Bool})
      %Equal.sym(Md.Cfg, Su.Step(c, most), Md.Step(c, most), e) : K.P2({Su.Steps(p, _, most) == Md.Steps(p, Md.Step(c, most), most) : Md.Cfg}, {Steps.may(p, Md.Step(c, most), most) == True{} : Bool})
      ih(Md.Step(c, most))(%e : Sound(Su.Steps(p, _, most)); h)

def both(k: Nat, +c: Md.Cfg, +most: U32, h: Sound(Su.Steps(k, c, most))) -> Both(k, c, most):
  match k h:
    case 0n _:
      ({==}, {==})
    case 1n++p h0:
      both.step(p, c, most, step.case(c, most), h0, +d => g => both(p, d, most, g))

def free(+k: Nat, +c: Md.Cfg, +most: U32, +d: Md.Cfg, ok: Sound(d), +e: {Su.Steps(k, c, most) == d : Md.Cfg}) -> {Md.Steps(k, c, most) == d : Md.Cfg}:
  Equal.trans(Md.Cfg, Md.Steps(k, c, most), Su.Steps(k, c, most), d, Equal.sym(Md.Cfg, Su.Steps(k, c, most), Md.Steps(k, c, most),
    K.p2.fst({Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}, {Steps.may(k, c, most) == True{} : Bool}, both(k, c, most, (%Equal.sym(Md.Cfg, Su.Steps(k, c, most), d, e) : Sound(_); ok)))), e)

def sure.may(+k: Nat, +c: Md.Cfg, +most: U32, h: Sound(Su.Steps(k, c, most))) -> {Steps.may(k, c, most) == True{} : Bool}:
  K.p2.snd({Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}, {Steps.may(k, c, most) == True{} : Bool}, both(k, c, most, h))

def same(+k: Nat, +c: Md.Cfg, +most: U32, h: Sound(Su.Steps(k, c, most))) -> {Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}:
  K.p2.fst({Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}, {Steps.may(k, c, most) == True{} : Bool}, both(k, c, most, h))

# steps that do not go bad do not start bad, and not go bad on the way
def sound.start(c: Md.Cfg, +k: Nat, +most: U32, h: Sound(Su.Steps(k, c, most))) -> Sound(c):
  match c h:
    case Md.Cfg.on{_, _, _, _} _:
      {==}
    case Md.Cfg.end{_} _:
      {==}
    case Md.Cfg.bad{} h0:
      (%stuck(k, most) : Sound(_); h0)

def sound.part(a: Nat, +k: Nat, +c: Md.Cfg, +most: U32, h: Sound(Su.Steps(Nat.add(a, k), c, most))) -> Sound(Su.Steps(a, c, most)):
  match a h:
    case 0n h0:
      sound.start(c, k, most, h0)
    case 1n+p h0:
      sound.part(p, k, Su.Step(c, most), most, h0)

# the steps after the first a
def later(a: Nat, +k: Nat, +c: Md.Cfg, +most: U32, h: {Steps.may(Nat.add(a, k), c, most) == True{} : Bool}) -> {Steps.may(k, Md.Steps(a, c, most), most) == True{} : Bool}:
  match a h:
    case 0n h0:
      h0
    case 1n+p h0:
      later(p, k, Md.Step(c, most), most, K.and.r(Cfg.may(c), Steps.may(Nat.add(p, k), Md.Step(c, most), most), h0))
