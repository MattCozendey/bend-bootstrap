import Base
import ../../../../../Shared/proofs/kit.bend as K
import ./model.bend as Md
import ./sure.bend as Su
import ./may.bend as May
import ./turns.bend as Tu
import ./rule.bend as Qr

# Steps that keep a rule are steps of the model
# =============================================
#
# As ./may.bend for ./sure.bend: LEMMA both: when steps of ./rule.bend do not go bad, they are the steps of ./sure.bend, and each turn of the model on the way keeps the rule.

def Steps.kept(+q: Qr.Rule, k: Nat, +c: Md.Cfg, +most: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Qr.Guard(q, c, Md.Step(c, most), most) && Steps.kept(q, p, Md.Step(c, most), most)

def stuck(k: Nat, +q: Qr.Rule, +most: U32) -> {Qr.Steps(q, k, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      stuck(p, q, most)

def Both(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +most: U32) -> Data:
  K.P2({Qr.Steps(q, k, c, most) == Su.Steps(k, c, most) : Md.Cfg}, {Steps.kept(q, k, c, most) == True{} : Bool})

def first(ok: Bool, +q: Qr.Rule, +p: Nat, +c: Md.Cfg, +most: U32, k: May.Case(Su.Step(c, most), Md.Step(c, most), May.Cfg.may(c)), +e: {Qr.Guard(q, c, Su.Step(c, most), most) == ok : Bool}, h: May.Sound(Qr.Steps(q, p, Su.Turn.if(ok, Su.Step(c, most)), most)),
  ih: @+d: Md.Cfg -> May.Sound(Qr.Steps(q, p, d, most)) -> Both(q, p, d, most)) -> K.P2({Qr.Steps(q, p, Su.Turn.if(ok, Su.Step(c, most)), most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Steps.kept(q, 1n+p, c, most) == True{} : Bool}):
  match ok k:
    case False{} _:
      K.ft(K.P2({Qr.Steps(q, p, Md.Cfg.bad{}, most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Steps.kept(q, 1n+p, c, most) == True{} : Bool}), (%stuck(p, q, most) : May.Sound(_); h))
    case True{} Inl{+b}:
      K.ft(K.P2({Qr.Steps(q, p, Su.Step(c, most), most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Steps.kept(q, 1n+p, c, most) == True{} : Bool}), (%stuck(p, q, most) : May.Sound(_); (%b : May.Sound(Qr.Steps(q, p, _, most)); h)))
    case True{} Inr{Tuple{+b, _}}:
      +w : Both(q, p, Su.Step(c, most), most) = ih(Su.Step(c, most))(h)
      (K.p2.fst({Qr.Steps(q, p, Su.Step(c, most), most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Steps.kept(q, p, Su.Step(c, most), most) == True{} : Bool}, w), (%b : {(Qr.Guard(q, c, _, most) && Steps.kept(q, p, _, most)) == True{} : Bool};
        %Equal.sym(Bool, Qr.Guard(q, c, Su.Step(c, most), most), True{}, e) : {(_ && Steps.kept(q, p, Su.Step(c, most), most)) == True{} : Bool};
        K.p2.snd({Qr.Steps(q, p, Su.Step(c, most), most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Steps.kept(q, p, Su.Step(c, most), most) == True{} : Bool}, w)))

def both(k: Nat, +q: Qr.Rule, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, h: May.Sound(Qr.Steps(q, k, c, most))) -> Both(q, k, c, most):
  match k h:
    case 0n _:
      ({==}, {==})
    case 1n++p h0:
      first(Qr.Guard(q, c, Su.Step(c, most), most), q, p, c, most, May.step.case(c, most, pl), {==}, h0, +d => g => both(p, q, d, most, pl, g))

def sure(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, +d: Md.Cfg, ok: May.Sound(d), +e: {Qr.Steps(q, k, c, most) == d : Md.Cfg}) -> {Su.Steps(k, c, most) == d : Md.Cfg}:
  %K.p2.fst({Qr.Steps(q, k, c, most) == Su.Steps(k, c, most) : Md.Cfg}, {Steps.kept(q, k, c, most) == True{} : Bool}, both(k, q, c, most, pl, (%Equal.sym(Md.Cfg, Qr.Steps(q, k, c, most), d, e) : May.Sound(_); ok))) : {_ == d : Md.Cfg}
  e

def kept(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, h: May.Sound(Qr.Steps(q, k, c, most))) -> {Steps.kept(q, k, c, most) == True{} : Bool}:
  K.p2.snd({Qr.Steps(q, k, c, most) == Su.Steps(k, c, most) : Md.Cfg}, {Steps.kept(q, k, c, most) == True{} : Bool}, both(k, q, c, most, pl, h))
