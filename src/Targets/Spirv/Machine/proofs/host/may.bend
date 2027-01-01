import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ./model.bend as Md
import ./serve.bend as Sr
import ./turns.bend as Tu
import ./sure.bend as Su
import ../may_pages.bend as Pg
import ../may_loose.bend as Ls

# The words of control that the steps of a program touch
# ======================================================
#
# With a plain host (Md.Plain), LEMMA free: where the guarded steps (./sure.bend) do not go bad, they are the steps of the model.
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

# a plain host gives nothing unasked
def and.no(a: Bool, +c: Bool, e: {c == False{} : Bool}) -> {(a && c) == False{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      {==}

def and.not(a: Bool, +c: Bool, e: {a == False{} : Bool}) -> {(a && c) == False{} : Bool}:
  match a e:
    case True{} e0:
      K.ft({c == False{} : Bool}, e0)
    case False{} _:
      {==}

def counts.on(+vs: List<&2, U32>, +m: Mm.Buffers, +most: U32, pl: {Md.Gives(most) == False{} : Bool}) -> {Su.Turn.counts(vs, m, most) == True{} : Bool}:
  %Equal.sym(Bool, Ls.Touches.arrays(Su.Turn.touches(vs, m)) && Md.Gives(most), False{}, and.no(Ls.Touches.arrays(Su.Turn.touches(vs, m)), Md.Gives(most), pl)) : {(Bool.not(_) || Su.Counted(Mm.Buffers.at(m, 2), Sv.Spirv.control(m, 38))) == True{} : Bool}
  {==}

def turn.on(+vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +pl: {Md.Gives(most) == False{} : Bool}) -> {Su.Turn.on(vs, m, Su.Turn.sees(vs, m, r, most), b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}:
  %Equal.sym(Bool, Su.Looks(vs, m) && Md.Gives(most), False{}, and.no(Su.Looks(vs, m), Md.Gives(most), pl)) :
    {Su.Turn.if(((Bool.not(_) || (Su.Told(m) && (Pg.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m))) && Su.Turn.dry(vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m), most)))) && Su.Turn.counts(vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m), most)) && Su.Turn.may(vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m), r),
      Md.Turn(b, vs, Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(vs, m), r), most), m), r)) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}
  %Equal.sym(Bool, Su.Turn.counts(vs, m, most), True{}, counts.on(vs, m, most, pl)) : {Su.Turn.if(_ && Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}
  {==}

def plain.on(+vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}) -> {Su.Turns.on(Su.Short(vs, most), Su.Full(Su.Short(vs, most), vs), m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}:
  %Equal.sym(Bool, Su.Short(vs, most), False{}, and.not(Md.Shared(most), U32.is_eq(Su.Var(vs, Ma.Left()), 0), pl)) : {Su.Turns.on(_, Su.Full(_, vs), m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}
  turn.on(vs, m, b, r, most, Md.gives.not(most, pl))

# the end of a dispatch
def Cases.after(n: Nat, +c: Md.Cfg) -> Sr.Cases(n, _ => {c == c : Md.Cfg}):
  match n:
    case 0n: {==}
    case 1n+p: (r => {==}, Cases.after(p, c))

# four, or a greater number with these low bits
def after.four(z: Bool, +r: Word(Nu.n29()), +a: U32, +c: Md.Cfg, +most: U32, +e: {Sr.Zero(Nu.n29(), r) == z : Bool}, g: {Su.Stale(Md.Gives(most), a, c) == c : Md.Cfg}) -> {Su.After(U32{WCon{False{}, WCon{False{}, WCon{True{}, r}}}}, a, c, most) == c : Md.Cfg}:
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), r, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), r, e)) : {Su.After(U32{WCon{False{}, WCon{False{}, WCon{True{}, _}}}}, a, c, most) == c : Md.Cfg}
      g
    case False{}:
      Sr.lowest(Nu.n29(), x => {Su.After(U32{WCon{False{}, WCon{False{}, WCon{True{}, x}}}}, a, c, most) == c : Md.Cfg}, r, e, Cases.after(Nu.n29(), c))

# nothing, or a greater number with these low bits
def after.eight(z: Bool, +r: Word(Nu.n29()), +a: U32, +c: Md.Cfg, +most: U32, +e: {Sr.Zero(Nu.n29(), r) == z : Bool}, i: {Su.Idle(Md.Shared(most), c) == c : Md.Cfg}) -> {Su.After(U32{WCon{False{}, WCon{False{}, WCon{False{}, r}}}}, a, c, most) == c : Md.Cfg}:
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), r, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), r, e)) : {Su.After(U32{WCon{False{}, WCon{False{}, WCon{False{}, _}}}}, a, c, most) == c : Md.Cfg}
      i
    case False{}:
      Sr.lowest(Nu.n29(), x => {Su.After(U32{WCon{False{}, WCon{False{}, WCon{False{}, x}}}}, a, c, most) == c : Md.Cfg}, r, e, Cases.after(Nu.n29(), c))

def after.word(s: U32, +a: U32, +c: Md.Cfg, +most: U32, i: {Su.Idle(Md.Shared(most), c) == c : Md.Cfg}, g: {Su.Stale(Md.Gives(most), a, c) == c : Md.Cfg}) -> {Su.After(s, a, c, most) == c : Md.Cfg}:
  match s:
    case U32{WCon{True{}, _}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, _}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, +r}}}}:
      after.four(Sr.Zero(Nu.n29(), r), r, a, c, most, {==}, g)
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, +r}}}}:
      after.eight(Sr.Zero(Nu.n29(), r), r, a, c, most, {==}, i)

# LEMMA: a host that gives nothing unasked
def stale.not(+a: U32, +c: Md.Cfg, +most: U32, h: {Md.Gives(most) == False{} : Bool}) -> {Su.Stale(Md.Gives(most), a, c) == c : Md.Cfg}:
  %Equal.sym(Bool, Md.Gives(most), False{}, h) : {Su.Stale(_, a, c) == c : Md.Cfg}
  {==}

def after.on(s: U32, +a: U32, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}) -> {Su.After(s, a, c, most) == c : Md.Cfg}:
  after.word(s, a, c, most, (%Equal.sym(Bool, Md.Shared(most), False{}, pl) : {Su.Idle(_, c) == c : Md.Cfg}; {==}), stale.not(a, c, most, Md.gives.not(most, pl)))

def over.on(s: Maybe<&2, Me.St>, +r: Md.Rest, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}) -> {Su.Over(s, r, most) == Md.Over(s, r, most) : Md.Cfg}:
  match s:
    case Some{Me.St{_, +m}}:
      after.on(Sv.Spirv.control(m, 0), Sv.Spirv.control(m, 3), Md.Serve(Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), r, most), most, pl)
    case None{}:
      {==}

def turn.case(ok: Bool, +b: Md.Cfg) -> Case(Su.Turn.if(ok, b), b, ok):
  match ok:
    case True{}:
      Inr{({==}, {==})}
    case False{}:
      Inl{{==}}

# a word that is not zero
def Cases.word(n: Nat, +x: Md.Cfg, +y: Md.Cfg, +o: Bool, +e: {x == y : Md.Cfg}) -> Sr.Cases(n, _ => K.P2({x == y : Md.Cfg}, {o == o : Bool})):
  match n:
    case 0n: {==}
    case 1n+p: (r => (e, {==}), Cases.word(p, x, y, o, e))

def Cases.may(n: Nat, +o: Bool) -> Sr.Cases(n, _ => {o == o : Bool}):
  match n:
    case 0n: {==}
    case 1n+p: (r => {==}, Cases.may(p, o))

def another(w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, z: {Sr.Zero(Nu.n32(), w) == False{} : Bool}) ->
  K.P2({Su.Step.on(Some{U32{w}}, vs, m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}, {Run.may(Some{U32{w}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}):
  Sr.lowest(Nu.n32(), x => K.P2({Su.Step.on(Some{U32{x}}, vs, m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}, {Run.may(Some{U32{x}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}), w, z,
    Cases.word(Nu.n32(), Su.Turns.on(Su.Short(vs, most), Su.Full(Su.Short(vs, most), vs), m, b, r, most), Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)), Su.Turn.may(vs, m, r), plain.on(vs, m, b, r, most, pl)))

def run.word(w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, z: {Sr.Zero(Nu.n32(), w) == False{} : Bool}) -> {Run.may(Some{U32{w}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}:
  Sr.lowest(Nu.n32(), x => {Run.may(Some{U32{x}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}, w, z, Cases.may(Nu.n32(), Su.Turn.may(vs, m, r)))

def word.case(z: Bool, +w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}) ->
  Case(Su.Step.on(Some{U32{w}}, vs, m, b, r, most), Md.Step.on(Some{U32{w}}, vs, m, b, r, most), Run.may(Some{U32{w}}, vs, m, r)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Sr.zero.is(Nu.n32(), w, e)) : Case(Su.Step.on(Some{U32{_}}, vs, m, b, r, most), Md.Step.on(Some{U32{_}}, vs, m, b, r, most), Run.may(Some{U32{_}}, vs, m, r))
      Inr{(over.on(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most, pl), {==})}
    case False{}:
      %Equal.sym(Md.Cfg, Su.Step.on(Some{U32{w}}, vs, m, b, r, most), Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)), K.p2.fst({Su.Step.on(Some{U32{w}}, vs, m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}, {Run.may(Some{U32{w}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}, another(w, vs, m, b, r, most, pl, e))) : Case(_, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), Run.may(Some{U32{w}}, vs, m, r))
      %Equal.sym(Bool, Run.may(Some{U32{w}}, vs, m, r), Su.Turn.may(vs, m, r), K.p2.snd({Su.Step.on(Some{U32{w}}, vs, m, b, r, most) == Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)) : Md.Cfg}, {Run.may(Some{U32{w}}, vs, m, r) == Su.Turn.may(vs, m, r) : Bool}, another(w, vs, m, b, r, most, pl, e))) : Case(Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)), Md.Step.on(Some{U32{w}}, vs, m, b, r, most), _)
      %Equal.sym(Md.Cfg, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), Md.Turn(b, vs, m, r), Tu.another(w, vs, m, b, r, most, e)) : Case(Su.Turn.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r)), _, Su.Turn.may(vs, m, r))
      turn.case(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r))

def on.case(y: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}) -> Case(Su.Step.on(y, vs, m, b, r, most), Md.Step.on(y, vs, m, b, r, most), Run.may(y, vs, m, r)):
  match y:
    case Some{U32{+w}}:
      word.case(Sr.Zero(Nu.n32(), w), w, vs, m, b, r, most, pl, {==})
    case None{}:
      Inl{{==}}

def step.case(c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}) -> Case(Su.Step(c, most), Md.Step(c, most), Cfg.may(c)):
  match c:
    case Md.Cfg.on{+vs, +m, +b, +r}:
      on.case(Me.At(U32, vs, 0, 0), vs, m, b, r, most, pl)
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

def both.step(+p: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, k: Case(Su.Step(c, most), Md.Step(c, most), Cfg.may(c)), h: Sound(Su.Steps(p, Su.Step(c, most), most)),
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

def both(k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, h: Sound(Su.Steps(k, c, most))) -> Both(k, c, most):
  match k h:
    case 0n _:
      ({==}, {==})
    case 1n++p h0:
      both.step(p, c, most, pl, step.case(c, most, pl), h0, +d => g => both(p, d, most, pl, g))

def free(+k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, +d: Md.Cfg, ok: Sound(d), +e: {Su.Steps(k, c, most) == d : Md.Cfg}) -> {Md.Steps(k, c, most) == d : Md.Cfg}:
  Equal.trans(Md.Cfg, Md.Steps(k, c, most), Su.Steps(k, c, most), d, Equal.sym(Md.Cfg, Su.Steps(k, c, most), Md.Steps(k, c, most),
    K.p2.fst({Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}, {Steps.may(k, c, most) == True{} : Bool}, both(k, c, most, pl, (%Equal.sym(Md.Cfg, Su.Steps(k, c, most), d, e) : Sound(_); ok)))), e)

def sure.may(+k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, h: Sound(Su.Steps(k, c, most))) -> {Steps.may(k, c, most) == True{} : Bool}:
  K.p2.snd({Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}, {Steps.may(k, c, most) == True{} : Bool}, both(k, c, most, pl, h))

def same(+k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, h: Sound(Su.Steps(k, c, most))) -> {Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}:
  K.p2.fst({Su.Steps(k, c, most) == Md.Steps(k, c, most) : Md.Cfg}, {Steps.may(k, c, most) == True{} : Bool}, both(k, c, most, pl, h))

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
