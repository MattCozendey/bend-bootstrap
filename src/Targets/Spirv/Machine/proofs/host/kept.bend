import Base
import ../../../../../Shared/proofs/kit.bend as K
import ./model.bend as Md
import ./sure.bend as Su
import ./mark.bend as Mk
import ./may.bend as May
import ./rule.bend as Qr

# Steps that keep a rule are steps of the model
# =============================================
#
# As ./may.bend for ./sure.bend: LEMMA both: when steps of ./rule.bend do not go bad, they are the steps of ./mark.bend, and each step on the way keeps the rule.

# whether the step from c keeps the rule
def Step.kept(+q: Qr.Rule, +c: Md.Cfg, +most: U32) -> Bool:
  Bool.pick(Bool, Mk.Cfg.mark(c), Mk.Mark.may(Qr.Rule.zo(q), c, Mk.Mark(c)), Qr.Guard(q, c, Su.Step(c, most), most))

def Steps.kept(+q: Qr.Rule, k: Nat, +c: Md.Cfg, +most: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Step.kept(q, c, most) && Steps.kept(q, p, Mk.Step(c, most), most)

def stuck(k: Nat, +q: Qr.Rule, +most: U32) -> {Qr.Steps(q, k, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      stuck(p, q, most)

def Both(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +most: U32) -> Data:
  K.P2({Qr.Steps(q, k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}, {Steps.kept(q, k, c, most) == True{} : Bool})

def step.if(mark: Bool, +q: Qr.Rule, +c: Md.Cfg, +most: U32) -> {Qr.Step.if(mark, q, c, most) == Su.Turn.if(Bool.pick(Bool, mark, Mk.Mark.may(Qr.Rule.zo(q), c, Mk.Mark(c)), Qr.Guard(q, c, Su.Step(c, most), most)), Bool.pick(Md.Cfg, mark, Mk.Mark(c), Su.Step(c, most))) : Md.Cfg}:
  match mark:
    case True{}:
      {==}
    case False{}:
      {==}

def step.of(+q: Qr.Rule, +c: Md.Cfg, +most: U32) -> {Qr.Step(q, c, most) == Su.Turn.if(Step.kept(q, c, most), Mk.Step(c, most)) : Md.Cfg}:
  step.if(Mk.Cfg.mark(c), q, c, most)

def first(ok: Bool, +q: Qr.Rule, +p: Nat, +c: Md.Cfg, +most: U32, +e: {Step.kept(q, c, most) == ok : Bool}, h: May.Sound(Qr.Steps(q, p, Su.Turn.if(ok, Mk.Step(c, most)), most)),
  ih: @+d: Md.Cfg -> May.Sound(Qr.Steps(q, p, d, most)) -> Both(q, p, d, most)) -> K.P2({Qr.Steps(q, p, Su.Turn.if(ok, Mk.Step(c, most)), most) == Mk.Steps(p, Mk.Step(c, most), most) : Md.Cfg}, {(ok && Steps.kept(q, p, Mk.Step(c, most), most)) == True{} : Bool}):
  match ok:
    case False{}:
      K.ft(K.P2({Qr.Steps(q, p, Md.Cfg.bad{}, most) == Mk.Steps(p, Mk.Step(c, most), most) : Md.Cfg}, {False{} == True{} : Bool}), (%stuck(p, q, most) : May.Sound(_); h))
    case True{}:
      ih(Mk.Step(c, most))(h)

def one(+q: Qr.Rule, +p: Nat, +c: Md.Cfg, +most: U32, h: May.Sound(Qr.Steps(q, p, Qr.Step(q, c, most), most)), ih: @+d: Md.Cfg -> May.Sound(Qr.Steps(q, p, d, most)) -> Both(q, p, d, most)) -> Both(q, 1n+p, c, most):
  %Equal.sym(Md.Cfg, Qr.Step(q, c, most), Su.Turn.if(Step.kept(q, c, most), Mk.Step(c, most)), step.of(q, c, most)) : K.P2({Qr.Steps(q, p, _, most) == Mk.Steps(p, Mk.Step(c, most), most) : Md.Cfg}, {(Step.kept(q, c, most) && Steps.kept(q, p, Mk.Step(c, most), most)) == True{} : Bool})
  first(Step.kept(q, c, most), q, p, c, most, {==}, (%step.of(q, c, most) : May.Sound(Qr.Steps(q, p, _, most)); h), ih)

# LEMMA
def both(k: Nat, +q: Qr.Rule, +c: Md.Cfg, +most: U32, h: May.Sound(Qr.Steps(q, k, c, most))) -> Both(q, k, c, most):
  match k h:
    case 0n _:
      ({==}, {==})
    case 1n++p h0:
      one(q, p, c, most, h0, +d => g => both(p, q, d, most, g))

def sure(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +most: U32, +d: Md.Cfg, ok: May.Sound(d), +e: {Qr.Steps(q, k, c, most) == d : Md.Cfg}) -> {Mk.Steps(k, c, most) == d : Md.Cfg}:
  %K.p2.fst({Qr.Steps(q, k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}, {Steps.kept(q, k, c, most) == True{} : Bool}, both(k, q, c, most, (%Equal.sym(Md.Cfg, Qr.Steps(q, k, c, most), d, e) : May.Sound(_); ok))) : {_ == d : Md.Cfg}
  e

def kept(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +most: U32, h: May.Sound(Qr.Steps(q, k, c, most))) -> {Steps.kept(q, k, c, most) == True{} : Bool}:
  K.p2.snd({Qr.Steps(q, k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}, {Steps.kept(q, k, c, most) == True{} : Bool}, both(k, q, c, most, h))
