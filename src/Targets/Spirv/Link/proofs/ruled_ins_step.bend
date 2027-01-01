import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/half.bend as H
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/may.bend as My
import ./may_slots.bend as Ms
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../Code/proofs/extend.bend as Pf
import ./contracts.bend as Ic
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./decode.bend as De
import ./ruled_decode.bend as Deq
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./ruled_step.bend as Spq
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./nums.bend as Ln
import ./layout.bend as Ly
import ./jump_marks.bend as Jm
import ./ruled_host_step.bend as Hsq
import ./exp.bend as Ex
import ./ruled_exp.bend as Exq
import ./exp_wits.bend as Ew
import ./ruled_exp_wits.bend as Ewq
import ./cells.bend as Ce
import ./ruled_cells.bend as Ceq
import ./grow.bend as Gw
import ./ruled_grow.bend as Gwq
import ./control.bend as Ct
import ./ruled_control.bend as Ctq
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/host/rule.bend as Qr
import ./ruled_ops.bend as Qo
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Build/group.bend as Bg
import ../../Machine/proofs/turn_memory.bend as Mt
import ./touch.bend as Tz
import ./ins_step.bend as Own
import ./ruled_keep.bend as Kq

# Generated from ins_step.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def scrub.unused.run(+ru: Qr.Rule, use: Bool, e: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +yw: Nt.Wd,
  h: {Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(e), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(use, e), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit))>:
  match use e h:
    case False{} Nt.Exp.imm{_} _: (Nt.Wd.nil{}, ({==}, Unit{}))
    case False{} Nt.Exp.loc{_} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.reg{_} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.load{_, _} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.field{_, _, _} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.byte{_, _} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.op{_, _, _} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.if{_, _, _, _, _} h0: (yw, (h0, Unit{}))
    case True{} _ h0: (yw, (h0, {==}))

def scrub.exp.run.load(+ru: Qr.Rule, +x: Nt.Exp, +i: Nat, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +hws: Own.AllCountOk(ws),
  fx: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  K.P2({Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  (+xw, (evx, +hl)) = sx
  +evx_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}, fx(xw)(evx))
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; hl),
   Own.mem.load.count_ok(ws, pg, xw, i, w, hws, Tz.load.plain(Qr.Rule.zo(ru), ws, pg, xw, i, w, hl)))

def scrub.exp.run.field(+ru: Qr.Rule, +k: Re.Bs(), +x: Nt.Exp, +i: Nat, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +hws: Own.AllCountOk(ws),
  fx: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  K.P2({Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  (+xw, (evx, +hf)) = sx
  +evx_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}, fx(xw)(evx))
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; hf),
   Own.exp.field.if.count_ok(Nt.Label.is(Nt.Wd.label(xw), k) && Nat.is_lt(i, Nt.Wd.count(xw)), ws, pg, xw, i, w, hws, Tz.field.plain(Qr.Rule.zo(ru), Nt.Label.is(Nt.Wd.label(xw), k) && Nat.is_lt(i, Nt.Wd.count(xw)), ws, pg, xw, i, w, hf)))

def scrub.exp.run.byte.go(+ru: Qr.Rule, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd,
  +evx_s: {Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy_s: {Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +hb: {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2({Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, _, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>};
    %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg), Some{yw}, evy_s) : {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, _) == Some{w} : Maybe<&2, Nt.Wd>}; hb),
   Own.exp.byte.run.count_ok(ws, pg, xw, yw, w, Tz.byte.plain(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}, w, hb)))

def scrub.exp.run.byte(+ru: Qr.Rule, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  fx: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(yw) == True{} : Bool}),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  K.P2({Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  (+xw, (+yw, (evx, (evy, hb)))) = sxy
  +evx_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}, fx(xw)(evx))
  +evy_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.byte.go(ru, x, y, vs, ws, gs, pg, w, xw, yw, evx_s, evy_s, hb)

def scrub.exp.run.op.of(+ru: Qr.Rule, +o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd, +hx: {Own.WdCountOk(xw) == True{} : Bool},
  +evx_s: {Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +hop: {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>},
  sy: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.OpCodeUsesY(o), y), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, Own.OpCodeUsesY(o), {yw2 == yw : Nt.Wd}, Unit))>) ->
  K.P2({Nt.Exp.op.run(o, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  (+yw2, (evy2, hy2)) = sy
  +eop : {Nt.Op.run(o, xw, yw2) == Some{w} : Maybe<&2, Nt.Wd>} =
    Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.run(o, xw, yw2), Nt.Op.run(o, xw, yw), Some{w},
      Own.scrub.op.run.eq(Own.OpCodeUsesY(o), o, xw, yw, yw2, {==}, hy2), hop)
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.op.run(o, _, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>};
    %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.OpCodeUsesY(o), y), vs, ws, gs, pg), Some{yw2}, evy2) : {Nt.Exp.op.run(o, Some{xw}, _) == Some{w} : Maybe<&2, Nt.Wd>}; eop),
   Own.op.run.count_ok(o, xw, yw, w, hx, hop))

def scrub.exp.run.op(+ru: Qr.Rule, +o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  fx: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(yw) == True{} : Bool}),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  K.P2({Nt.Exp.op.run(o, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  (+xw, (+yw, (evx, (evy, hop)))) = sxy
  +rx = fx(xw)(evx)
  +evx_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}, rx)
  +hx = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}, rx)
  +evy_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.op.of(ru, o, x, y, vs, ws, gs, pg, w, xw, yw, hx, evx_s, hop,
    scrub.unused.run(ru, Own.OpCodeUsesY(o), y, vs, ws, gs, pg, yw, evy_s))

def scrub.exp.run.if.branch(+ru: Qr.Rule, res: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp,
  +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +et: {Nt.Exp.test.run(Own.ScrubTest(o), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg)) == Some{res} : Maybe<&2, Bool>},
  hb: {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>},
  fa: {Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}),
  fb: {Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool})) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(Own.ScrubTest(o), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  match res et hb:
    case True{} et0 hb0:
      +ra = fa(hb0)
      +eva_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}, ra)
      +hw = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}, ra)
      ((%Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Own.ScrubTest(o), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg)), Some{True{}}, et0) :
        {Nt.Exp.if.run(_, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; eva_s), hw)
    case False{} et0 hb0:
      +rb = fb(hb0)
      +evb_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}, rb)
      +hw = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}, rb)
      ((%Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Own.ScrubTest(o), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg)), Some{False{}}, et0) :
        {Nt.Exp.if.run(_, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; evb_s), hw)

def scrub.exp.run.if.of(+ru: Qr.Rule, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp,
  +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Bool, +hx: {Own.WdCountOk(xw) == True{} : Bool},
  +evx_s: {Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +ht: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +hbr: {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>},
  fa: {Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}),
  fb: {Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}),
  sy: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, Own.TestCodeUsesY(o), {yw2 == yw : Nt.Wd}, Unit))>) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(Own.ScrubTest(o), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  (+yw2, (evy2, hy2)) = sy
  +et_run : {Nt.Test.run(Own.ScrubTest(o), xw, yw2) == Some{res} : Maybe<&2, Bool>} =
    Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Own.ScrubTest(o), xw, yw2), Nt.Test.run(o, xw, yw), Some{res},
      Own.scrub.test.run.eq(Own.TestCodeUsesY(o), o, xw, yw, yw2, hx, {==}, hy2), ht)
  +et : {Nt.Exp.test.run(Own.ScrubTest(o), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg)) == Some{res} : Maybe<&2, Bool>} =
    (%Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.test.run(Own.ScrubTest(o), _, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg)) == Some{res} : Maybe<&2, Bool>};
     %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg), Some{yw2}, evy2) : {Nt.Exp.test.run(Own.ScrubTest(o), Some{xw}, _) == Some{res} : Maybe<&2, Bool>}; et_run)
  scrub.exp.run.if.branch(ru, res, o, x, y, a, b, vs, ws, gs, pg, w, et, hbr, fa, fb)

def scrub.exp.run.if(+ru: Qr.Rule, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp,
  +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  fx: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(yw) == True{} : Bool}),
  fa: {Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}),
  fb: {Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}),
  sif: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw => Sigma<&2, &2, Bool, res =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        K.P2({Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
          {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})))>>>) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(Own.ScrubTest(o), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(Own.TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(a), vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  (+xw, (+yw, (+res, (evx, (evy, (ht, hbr)))))) = sif
  +rx = fx(xw)(evx)
  +evx_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}, rx)
  +hx = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool}, rx)
  +evy_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.if.of(ru, o, x, y, a, b, vs, ws, gs, pg, w, xw, yw, res, hx, evx_s, ht, hbr, fa, fb,
    scrub.unused.run(ru, Own.TestCodeUsesY(o), y, vs, ws, gs, pg, yw, evy_s))

def scrub.exp.run(+ru: Qr.Rule, e: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +nv: Nat, +w: Nt.Wd,
  +hvs: Own.AllCountOk(vs), +hws: Own.AllCountOk(ws), +hgs: Own.AllCountOk(gs),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(e), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}):
  match e hv ev:
    case Nt.Exp.loc{+i} _ +ev0: (ev0, Own.all_count_ok.get(vs, i, w, hvs, ev0))
    case Nt.Exp.imm{+w0} +hv0 +ev0:
      (ev0, (%K.some.inj(Nt.Wd, w0, w, ev0) : {Own.WdCountOk(_) == True{} : Bool}; Own.wd.is_const.count_ok(w0, hv0)))
    case Nt.Exp.reg{+i} _ +ev0: (ev0, Own.all_count_ok.get(gs, i, w, hgs, ev0))
    case Nt.Exp.load{+x, +i} +hv0 ev0:
      scrub.exp.run.load(ru, x, i, vs, ws, gs, pg, w, hws,
        +xw => evx => scrub.exp.run(ru, x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hv0, evx),
        Exq.exp.load.some(ru, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), ws, pg, i, w, ev0))
    case Nt.Exp.field{+k, +x, +i} +hv0 ev0:
      scrub.exp.run.field(ru, k, x, i, vs, ws, gs, pg, w, hws,
        +xw => evx => scrub.exp.run(ru, x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hv0, evx),
        Exq.exp.field.some(ru, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), ws, pg, k, i, w, ev0))
    case Nt.Exp.byte{+x, +y} +hv0 ev0:
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.is_valid(y, nv), hv0)
      +hvy = K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.is_valid(y, nv), hv0)
      scrub.exp.run.byte(ru, x, y, vs, ws, gs, pg, w,
        +xw => evx => scrub.exp.run(ru, x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hvx, evx),
        +yw => evy => scrub.exp.run(ru, y, vs, ws, gs, pg, nv, yw, hvs, hws, hgs, hvy, evy),
        Exq.exp.byte.some(ru, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg), ws, pg, w, ev0))
    case Nt.Exp.op{+o, +x, +y} +hv0 ev0:
      +hv1 = K.and.l(Nt.Op.is_valid(o) && Va.Exp.is_valid(x, nv), Va.Exp.is_valid(y, nv), hv0)
      +hvx = K.and.r(Nt.Op.is_valid(o), Va.Exp.is_valid(x, nv), hv1)
      +hvy = K.and.r(Nt.Op.is_valid(o) && Va.Exp.is_valid(x, nv), Va.Exp.is_valid(y, nv), hv0)
      scrub.exp.run.op(ru, o, x, y, vs, ws, gs, pg, w,
        +xw => evx => scrub.exp.run(ru, x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hvx, evx),
        +yw => evy => scrub.exp.run(ru, y, vs, ws, gs, pg, nv, yw, hvs, hws, hgs, hvy, evy),
        Ex.exp.op.some(o, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg), w, ev0))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +hv0 ev0:
      +hv1 = K.and.l(((Nt.Test.is_valid(o) && Va.Exp.is_valid(x, nv)) && Va.Exp.is_valid(y, nv)) && Va.Exp.is_valid(a, nv), Va.Exp.is_valid(b, nv), hv0)
      +hvb = K.and.r(((Nt.Test.is_valid(o) && Va.Exp.is_valid(x, nv)) && Va.Exp.is_valid(y, nv)) && Va.Exp.is_valid(a, nv), Va.Exp.is_valid(b, nv), hv0)
      +hv2 = K.and.l((Nt.Test.is_valid(o) && Va.Exp.is_valid(x, nv)) && Va.Exp.is_valid(y, nv), Va.Exp.is_valid(a, nv), hv1)
      +hva = K.and.r((Nt.Test.is_valid(o) && Va.Exp.is_valid(x, nv)) && Va.Exp.is_valid(y, nv), Va.Exp.is_valid(a, nv), hv1)
      +hv3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, nv), Va.Exp.is_valid(y, nv), hv2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, nv), Va.Exp.is_valid(y, nv), hv2)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, nv), hv3)
      scrub.exp.run.if(ru, o, x, y, a, b, vs, ws, gs, pg, w,
        +xw => evx => scrub.exp.run(ru, x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hvx, evx),
        +yw => evy => scrub.exp.run(ru, y, vs, ws, gs, pg, nv, yw, hvs, hws, hgs, hvy, evy),
        eva => scrub.exp.run(ru, a, vs, ws, gs, pg, nv, w, hvs, hws, hgs, hva, eva),
        evb => scrub.exp.run(ru, b, vs, ws, gs, pg, nv, w, hvs, hws, hgs, hvb, evb),
        Ex.exp.if.some(o, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg), w, ev0))

def exp.put.of_code(+ru: Qr.Rule, +e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +nv: Nat,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, d, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n),
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n, m, pc, kc),
  +at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  Exq.PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), Ex.Exp.budget(e), c, m, pc, acc, io, most):
  +se = Own.ScrubExp(e)
  +ep = Own.scrub.exp.put(e, d, t, r)
  +eb = Own.scrub.exp.budget(e)
  +ac = Own.inv.all_count_ok(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hi)
  +ac_vs = K.p2.fst(Own.AllCountOk(vs), K.P2(Own.AllCountOk(ws), Own.AllCountOk(gs)), ac)
  +ac_wg = K.p2.snd(Own.AllCountOk(vs), K.P2(Own.AllCountOk(ws), Own.AllCountOk(gs)), ac)
  +ac_ws = K.p2.fst(Own.AllCountOk(ws), Own.AllCountOk(gs), ac_wg)
  +ac_gs = K.p2.snd(Own.AllCountOk(ws), Own.AllCountOk(gs), ac_wg)
  +sr = scrub.exp.run(ru, e, vs, ws, gs, pg, nv, w, ac_vs, ac_ws, ac_gs, hv, ev)
  +ev_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), se, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}, sr)
  +hok = K.p2.fst(Ex.ExpOk(se, n), Own.InstrWordsOk(Ex.Out.xs(r), n), Own.scrub.exp.ok(e, d, t, r, n, nv, hbool, hv, hiw))
  +htop_s : Li.Le(Ex.Out.top(Cd.Exp.put(se, d, t, r)), top) = (%Equal.sym(Cd.Out, Cd.Exp.put(se, d, t, r), Cd.Exp.put(e, d, t, r), ep) : Li.Le(Ex.Out.top(_), top); htop_o)
  +hb_s : Bl.Block(Ex.Out.xs(Cd.Exp.put(se, d, t, r)), n, m, pc, kc) = (%Equal.sym(Cd.Out, Cd.Exp.put(se, d, t, r), Cd.Exp.put(e, d, t, r), ep) : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
  +res = Ewq.exp.put.real(ru, se, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most, nv,
    hgs, hvs_d, hvs_t, ht_top, htop_s, hsp, hbool, hu, Own.scrub.exp.valid(e, nv, hv), hok, ev_s, hi, hb_s, at)
  %ep : Exq.PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, _, Ex.Exp.budget(e), c, m, pc, acc, io, most)
  %eb : Exq.PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(se, d, t, r), _, c, m, pc, acc, io, most)
  res

def exp.need.of_code.pack(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  res: Exq.NeedRes(ru, Own.ScrubExp(e), ok, t, r, n, top, two, s, vs, cs, bank, w, Ex.Exp.budget(Own.ScrubExp(e)), c, m, pc, acc, io, most)) ->
  Exq.NeedRes(ru, e, ok, t, r, n, top, two, s, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, io, most):
  (+k, (+m1, (+kc1, (+el, (+eh, (hk, (s3, (s1, (sr0, (kb, (hi1, (rew, (rm, (rb, (na, (hlv, (htu, (hut, (htr, (hbr, at1)))))))))))))))))))) = res
  +se = Own.ScrubExp(e)
  +en = Own.scrub.exp.need(e, ok, t, r)
  +er = Own.scrub.exp.ref(e, ok, t)
  +eu = Own.scrub.exp.next(e, ok, t)
  +eb = Own.scrub.exp.budget(e)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  (k, (m1, (kc1, (el, (eh,
    ((%eb : L.Le(k, _); hk),
     (s3, (s1, (sr0, (kb, (hi1, (rew,
       ((%er : Exq.RefMatch(ru, _, n, m1, fp, el, eh); rm),
        ((%er : Ex.RefBound(_, Cd.Exp.next(e, ok, t)); %eu : Ex.RefBound(Cd.Exp.ref(se, ok, t), _); rb),
         ((%er : Ex.NotAny(_); na),
          ((%er : Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}); hlv),
           ((%eu : Li.Le(t, _); htu),
            ((%eu : Li.Le(_, top); hut),
             (htr,
              ((%en : Bl.Block(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), kc1); hbr),
               (%en : Sp.At(Sure.Steps(ru, k, c, most), m1, Ex.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io); at1)))))))))))))))))))))

def exp.need.of_code(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +nv: Nat,
  +hgs: St.Regs(gs),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +hok: Ex.ExpOk(Own.ScrubExp(e), n),
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  +at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  Exq.NeedRes(ru, e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, io, most):
  +se = Own.ScrubExp(e)
  +en = Own.scrub.exp.need(e, ok, t, r)
  +ac = Own.inv.all_count_ok(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hi)
  +ac_vs = K.p2.fst(Own.AllCountOk(vs), K.P2(Own.AllCountOk(ws), Own.AllCountOk(gs)), ac)
  +ac_wg = K.p2.snd(Own.AllCountOk(vs), K.P2(Own.AllCountOk(ws), Own.AllCountOk(gs)), ac)
  +ac_ws = K.p2.fst(Own.AllCountOk(ws), Own.AllCountOk(gs), ac_wg)
  +ac_gs = K.p2.snd(Own.AllCountOk(ws), Own.AllCountOk(gs), ac_wg)
  +sr = scrub.exp.run(ru, e, vs, ws, gs, pg, nv, w, ac_vs, ac_ws, ac_gs, hv, ev)
  +ev_s = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), se, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(w) == True{} : Bool}, sr)
  +htop_s : Li.Le(Ex.Out.top(Cd.Exp.need(se, ok, t, r)), top) = (%Equal.sym(Cd.Out, Cd.Exp.need(se, ok, t, r), Cd.Exp.need(e, ok, t, r), en) : Li.Le(Ex.Out.top(_), top); htop_o)
  +hb_s : Bl.Block(Ex.Out.xs(Cd.Exp.need(se, ok, t, r)), n, m, pc, kc) = (%Equal.sym(Cd.Out, Cd.Exp.need(se, ok, t, r), Cd.Exp.need(e, ok, t, r), en) : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
  exp.need.of_code.pack(ru, e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, acc, io, most,
    Ewq.exp.need.real(ru, se, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most, nv,
      hgs, hvs_t, ht_top, htop_s, hsp, hbool, hu, Own.scrub.exp.valid(e, nv, hv), hok, ev_s, hi, hb_s, at))

def ref_val.of_match(+ru: Qr.Rule, +two: U32, r: Cd.Ref, +n: Re.Nums, +top: Nat, +sp: Nat, +bank: Bool,
  +lo: U32, +hi: U32, +m: Mm.Buffers,
  +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nu.n16()),
  +rb: Ex.RefBound(r, top), +rm: Exq.RefMatch(ru, r, n, m, Fr.Fp(sp, top, bank), lo, hi), +na: Ex.NotAny(r)) ->
  Ctq.RefVal(ru, two, r, n, lo, hi, m, Fr.Fp(sp, top, bank)):
  match r rb rm na:
    case Cd.Ref.local{+j} +hj hh _:
      +fp = Fr.Fp(sp, top, bank)
      +hlt : Li.Le(1n+Nat.add(j, fp), Fr.Frame.end(top)) =
        (%K.add.comm(fp, j) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, j, hsp, hj))
      +hf31 = Fr.room.fits(m, top, Nat.add(j, fp), hr, hlt)
      +hge6 = Li.le([j, fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
      (hf31, ((hge6, Ms.local.loads(m, top, two, sp, bank, j, r4, hr, hsp, hj)), hh))
    case Cd.Ref.const{_, _} _ hh _:
      hh
    case Cd.Ref.cell{+j, +k} +hj Tuple{+p, Tuple{+hlt1000, Tuple{hp, htwo}}} _:
      +fp = Fr.Fp(sp, top, bank)
      +hlt : Li.Le(1n+Nat.add(j, fp), Fr.Frame.end(top)) =
        (%K.add.comm(fp, j) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, j, hsp, hj))
      +hf31 = Fr.room.fits(m, top, Nat.add(j, fp), hr, hlt)
      +hge6 = Li.le([j, fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
      +hfk = N.fits.le(Nu.n20(), k, Nu.n1000(), Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n1000()}}], Li.E.v{0n}, Li.E.k{Nu.n1000()}, (K.lt.le(k, Nu.n1000(), hlt1000), Unit{}), {==}), {==})
      (p, (hf31, ((hge6, Ms.local.loads(m, top, two, sp, bank, j, r4, hr, hsp, hj)), (hfk, (hp, htwo)))))
    case Cd.Ref.reg{+ridx} _ Tuple{+k, Tuple{+eridx, Tuple{+hk, hh}}} _:
      +et : {U32.to_nat(ridx) == Nat.add(k, 8n) : Nat} =
        (%Equal.sym(U32, ridx, U32.add(8, U32.from_nat(k)), eridx) : {U32.to_nat(_) == Nat.add(k, 8n) : Nat}; Own.nat.add8.to_nat(k, Va.small(k, hk)))
      +hf31 : {N.fits(Nu.n31(), U32.to_nat(ridx)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(ridx), Nat.add(k, 8n), et) : {N.fits(Nu.n31(), _) == True{} : Bool};
         N.fits.le(Nu.n31(), Nat.add(k, 8n), Nu.n32(), Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{Nu.n32()}, (Va.small(k, hk), Unit{}), {==}), {==}))
      +hge6 : Li.Le(6n, U32.to_nat(ridx)) =
        (%Equal.sym(Nat, U32.to_nat(ridx), Nat.add(k, 8n), et) : Li.Le(6n, _);
         Li.le([k], [], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Unit{}, {==}))
      +hh2 : W.Holds(m, 0, St.At(U32.to_nat(ridx)), lo, hi) =
        (%Equal.sym(Nat, U32.to_nat(ridx), Nat.add(k, 8n), et) : W.Holds(m, 0, St.At(_), lo, hi); hh)
      (hf31, ((hge6, (%Equal.sym(Nat, U32.to_nat(ridx), Nat.add(k, 8n), et) : My.Yes(My.Loads.in(two, St.At(_))); Ms.reg.loads(two, k, hk))), hh2))
    case Cd.Ref.any{} _ _ e:
      Empty.absurd(Ctq.RefVal(ru, two, Cd.Ref.any{}, n, lo, hi, m, Fr.Fp(sp, top, bank)), e)

def ref_holds.of_match(+ru: Qr.Rule, +two: U32, +r: Cd.Ref, +n: Re.Nums, +top: Nat, +sp: Nat, +bank: Bool,
  +w: Nt.Wd, +lo: U32, +hi: U32, +m: Mm.Buffers,
  +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nu.n16()),
  +rb: Ex.RefBound(r, top), rw: Re.Is(n, w, lo, hi), +rm: Exq.RefMatch(ru, r, n, m, Fr.Fp(sp, top, bank), lo, hi), +na: Ex.NotAny(r)) ->
  Ctq.RefHolds(ru, two, r, n, w, m, Fr.Fp(sp, top, bank)):
  (lo, (hi, (rw, ref_val.of_match(ru, two, r, n, top, sp, bank, lo, hi, m, r4, hr, hsp, rb, rm, na))))

# how a hop goes: by its number, or by a word. some: the function gets words, and the last of them goes with the jump, or the goto
type How is Data:
  How.jump{f: Cd.Word32, some: Bool}
  How.goto{w: Nt.Wd, some: Bool}

def How.any(ws: List<&2, Nt.Wd>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def How.code(some: Bool) -> U32:
  match some:
    case True{}:
      66
    case False{}:
      65

# the same way with other words
def How.with(how: How, +some: Bool) -> How:
  match how:
    case How.jump{f, _}:
      How.jump{f, some}
    case How.goto{w, _}:
      How.goto{w, some}

def How.jumps(o: Ma.Op) -> Bool:
  U32.is_lt(U32.sub(Ma.Op.number(o), 62), 3)

# jump without words, and with them jump_one or jump_two
def How.op(+o: Ma.Op, +some: Bool) -> Bool:
  How.jumps(o) && Bool.pick(Bool, some, Bool.not(U32.is_eq(Ma.Op.number(o), 62)), U32.is_eq(Ma.Op.number(o), 62))

# the instruction of the hop
def How.ins(how: How, +n: Re.Nums, +two: U32, +zo: Ck.Rule, -m: Mm.Buffers, +pc: U32, +fp: U32) -> Data:
  match how:
    case How.jump{+f, +some}:
      Sigma<&2, &2, Ma.Op, o => Sigma<&2, &2, U32, e => Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
        K.P2({How.op(o, some) == True{} : Bool}, Mt.Ins(two, zo, m, pc, fp, Ma.Op.number(Re.Op.here(n, o, f)), e, Re.Number(n, f), xl, xh, yl, yh))>>>>>>
    case How.goto{+w, +some}:
      Sigma<&2, &2, U32, op => Sigma<&2, &2, U32, e => Sigma<&2, &2, U32, d => Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
        K.P2(K.P2({U32.is_lt(U32.sub(op, 65), 2) == True{} : Bool}, {op == How.code(some) : U32}), K.P2(Re.Is(n, w, xl, xh), Mt.Ins(two, zo, m, pc, fp, op, e, d, xl, xh, yl, yh)))>>>>>>>

# the place before the last of the k steps: a turn comes, and it is the hop
def Before(+ru: Qr.Rule, how: How, +n: Re.Nums, +two: U32, +top: Nat, +sp: Nat, +bank: Bool, -c: Md.Cfg, +k: Nat, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, U32, pc1 => Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
    K.P2({k == 1n+k0 : Nat},
      K.P2(Aw.Up(Sure.Steps(ru, k0, c, most), m1, left, pc1, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Sp.Rest(ts, io)),
        How.ins(how, n, two, Qr.Rule.zo(ru), m1, pc1, U32.from_nat(Fr.Fp(sp, top, bank)))))>>>>>>

def before.add(+ru: Qr.Rule, +how: How, +n: Re.Nums, +two: U32, +top: Nat, +sp: Nat, +bank: Bool, +c: Md.Cfg, +k1: Nat, +k2: Nat, +acc: U32, +io: Sp.Streams, +most: U32,
  h: Before(ru, how, n, two, top, sp, bank, Sure.Steps(ru, k1, c, most), k2, acc, io, most)) -> Before(ru, how, n, two, top, sp, bank, c, Nat.add(k1, k2), acc, io, most):
  (+k0, (+m1, (+pc1, (+left, (+b, (+ts, (+e, (up, i)))))))) = h
  (Nat.add(k1, k0), (m1, (pc1, (left, (b, (ts,
    (Equal.trans(Nat, Nat.add(k1, k2), Nat.add(k1, 1n+k0), 1n+Nat.add(k1, k0), Equal.cong(Nat, Nat, z => Nat.add(k1, z), k2, 1n+k0, e), K.add.succ(k1, k0)),
      ((%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k0), c, most), Sure.Steps(ru, k0, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k0, c, most)) :
          Aw.Up(_, m1, left, pc1, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Sp.Rest(ts, io)); up), i))))))))

def Nogo(+o: Ma.Op) -> Data:
  {Bool.not(Qr.Hop.goto(Ma.Op.number(o))) == True{} : Bool}

def nogo.jump.mark(z: Bool) -> Nogo(Bg.Op.mark(Ma.Op.jump{}, z)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def nogo.jump.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump{}, p)) -> Nogo(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump{}, z), e) : Nogo(_)
  nogo.jump.mark(z)

def nogo.jump(+n: Re.Nums, +f: Cd.Word32) -> Nogo(Re.Op.here(n, Ma.Op.jump{}, f)):
  nogo.jump.same(Re.Op.here(n, Ma.Op.jump{}, f), Jm.either(f, n, Ma.Op.jump{}, {==}))

def nogo.jump_one.mark(z: Bool) -> Nogo(Bg.Op.mark(Ma.Op.jump_one{}, z)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def nogo.jump_one.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump_one{}, p)) -> Nogo(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump_one{}, z), e) : Nogo(_)
  nogo.jump_one.mark(z)

def nogo.jump_one(+n: Re.Nums, +f: Cd.Word32) -> Nogo(Re.Op.here(n, Ma.Op.jump_one{}, f)):
  nogo.jump_one.same(Re.Op.here(n, Ma.Op.jump_one{}, f), Jm.either(f, n, Ma.Op.jump_one{}, {==}))

def nogo.jump_two.mark(z: Bool) -> Nogo(Bg.Op.mark(Ma.Op.jump_two{}, z)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def nogo.jump_two.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump_two{}, p)) -> Nogo(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump_two{}, z), e) : Nogo(_)
  nogo.jump_two.mark(z)

def nogo.jump_two(+n: Re.Nums, +f: Cd.Word32) -> Nogo(Re.Op.here(n, Ma.Op.jump_two{}, f)):
  nogo.jump_two.same(Re.Op.here(n, Ma.Op.jump_two{}, f), Jm.either(f, n, Ma.Op.jump_two{}, {==}))

def JumpStep5(+ru: Qr.Rule, +jb: Bool, +how: How, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +callee_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(Before(ru, how, n, two, top, sp, bank, c, k, acc, io, most), K.P2(L.Le(1n, k),
      K.P2(L.Le(k, 2n),
        K.P2(Kq.Same3(m, m2),
          K.P2(Ct.Same125(m, m2),
            K.P2(Sp.Inv(n, top, two, s, callee_vs, cs, Bool.not(bank), m2),
              Sp.InFrame(Qr.Last(ru, jb, k, c, most), m2, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io)))))))>>

def CallStep5(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +callee_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k),
      K.P2(L.Le(k, 2n),
        K.P2(Kq.Same3(m, m2),
          K.P2(Ct.Same125(m, m2),
            K.P2(F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
              K.P2(Sp.Inv(n, top, two, s, callee_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2),
                Sp.At(Sure.Steps(ru, k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, io)))))))>>

def RetStep5(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs2_out: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank2: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Kq.Same3(m, m3),
        K.P2(Ct.Same125(m, m3),
          K.P2(Sp.Inv(n, top, two, s, vs2_out, rest_cs, bank2, m3),
            Sp.At(Sure.Steps(ru, k, c, most), m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, io)))))>>

def ArgDestStep5(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs2: List<&2, Nt.Wd>, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Kq.Same3(m, m3),
        K.P2(Ct.Same125(m, m3),
          K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
            K.P2(St.Words(acc_vs2, n, m3, 0, Own.ArgDest.base(d, sp, top, bank)),
              Sp.InFrame(Sure.Steps(ru, k, c, most), m3, U32.add(pc, 4), sp, top, bank, two, acc, io))))))>>

def arg_dest.step1.put(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)), +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hi2: Sp.Inv(n, top, Own.ArgDest.two(d, top), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), Own.ArgDest.two(d, top), acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(Own.ArgDest.two(d, top), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Own.ArgDest.code1(d), ee, U32.from_nat(Nv.Wds.length(acc_vs)), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Own.ArgDest.base(d, Fr.Depth(cs), top, bank), Nv.Wds.length(acc_vs))), xl, xh)) ->
  ArgDestStep5(ru, d, n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, io, most):
  (+yl, (+yh, +ins)) = hins
  (+m3, +hp) = can
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +bs = Own.ArgDest.base(d, sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(Own.ArgDest.to_u32(d, sp, top, bank), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, Own.ArgDest.to_u32(d, sp, top, bank), U32.from_nat(bs), Own.arg_dest.to_u32.eq(d, sp, top, bank, hsp)) : {T.Puts(m2, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
     %St.at.place(bs, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, bs)), xl, xh, m3) = (%K.add.comm(bs, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(Nu.n31(), Nat.add(bs, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(bs, i), hr2, Own.arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc))
  +hf_kc : {N.fits(Nu.n31(), Nat.add(i, bs)) == True{} : Bool} = (%K.add.comm(bs, i) : {N.fits(Nu.n31(), _) == True{} : Bool}; hf_k)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(bs, i), xl, xh, m3, hp, hf_k, Ct.ge6.add.r(bs, i, Own.arg_dest.ge6(d, sp, top, bank))))
  +at3 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    (Qr.fine.calm(ru, Own.ArgDest.code1(d), two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, ins, Qo.dest.one(d)),
      Own.arg_dest.d_one(d, top, pc, sp, bank, acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, m3, Qr.ins.plain(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Own.ArgDest.code1(d), ee, U32.from_nat(i), xl, xh, yl, yh, ins), hp_pl, Own.arg_dest.puts(d, m2, sp, top, bank, i, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, hi2), hr2, hsp, hacc))))
  (1n+k, (m3, (hk,
    (Kq.trans(m3, m2, m, Kq.slot(top, m2, Nat.add(bs, i), xl, xh, m3, hp, hr2, Own.arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc)), s3),
     (s125_3,
      (Own.arg_dest.inv_put(d, n, top, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2),
       (St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, bs, hp_snoc, hf_kc, rwx, hwords2),
        %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
          Sp.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, io);
        at3)))))))

def arg_dest.step1.woke(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)), +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hi: Sp.Inv(n, top, Own.ArgDest.two(d, top), s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hx: Ctq.RefHolds(ru, Own.ArgDest.two(d, top), x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Own.ArgDest.op1(d), x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), Own.ArgDest.two(d, top), acc, io, most)) ->
  ArgDestStep5(ru, d, n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, io, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  +fp = Fr.Fp(sp, top, bank)
  +bs = Own.ArgDest.base(d, sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = Own.arg_dest.sp1(d, sp, hsp)
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, bs, lw, Own.arg_dest.ge6(d, sp, top, bank), Own.arg_dest.words_fits(d, m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ctq.ref.val.low(ru, two, x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hb2 = Kq.block(Con{Cd.Instr{Own.ArgDest.op1(d), x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = H.u32.zero.or(De.Mode.e(Cd.Ref.mode(x, at)))
  +he0 : {N.fits(Nu.n20(), U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), ee_eq) : {N.fits(Nu.n20(), U32.to_nat(_)) == True{} : Bool}; Ctq.cell.fits20(ru, two, x, at, n, xl, xh, m2, fp, hxv))
  +hins0 = Ctq.block.ins.x(ru, two, Own.ArgDest.op1(d), x, 0, Cd.Word32.k{U32.from_nat(i)}, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), x, Cd.Ref.cell{j, k0}, eq)),
    hxv, hb2)
  +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Own.ArgDest.code1(d), U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), xl, xh, yl, yh)>> =
    (%Own.arg_dest.op1_code(d) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), _, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), xl, xh, yl, yh)>>;
     %Ct.number.k(n, U32.from_nat(i)) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Own.ArgDest.op1(d)), U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), _, xl, xh, yl, yh)>>; hins0)
  arg_dest.step1.put(ru, d, n, top, s, vs, cs, bank, acc_vs, wx, xl, xh, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(bs, i), xl, xh, hr2, Own.arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc)))

def arg_dest.step1(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)), +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hi: Sp.Inv(n, top, Own.ArgDest.two(d, top), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hx: Ctq.RefHolds(ru, Own.ArgDest.two(d, top), x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Own.ArgDest.op1(d), x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, Own.ArgDest.two(d, top), acc, io)) ->
  ArgDestStep5(ru, d, n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, io, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +htop = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, Own.arg_dest.sp1(d, sp, hsp), htop)
  arg_dest.step1.woke(ru, d, n, top, s, vs, cs, bank, acc_vs, x, wx, rest, c, m, pc, kc, acc, io, most, hgs, hvs, hsp, hacc, hi, r5, hwords, hx, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), Own.ArgDest.two(d, top), acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at))

def arg_dest.step2.put2(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Kq.Same3(m, m3), +s125_2: Ct.Same125(m, m3),
  +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)), +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hi3: Sp.Inv(n, top, Own.ArgDest.two(d, top), s, vs, cs, bank, m3),
  hwords3: St.Words(Nt.Wds.snoc(acc_vs, wx), n, m3, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), Own.ArgDest.two(d, top), acc, b, Sp.Rest(ts, io)),
  +ins: Mt.Ins(Own.ArgDest.two(d, top), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Own.ArgDest.code2(d), ee, U32.from_nat(Nv.Wds.length(acc_vs)), xl, xh, yl, yh),
  +hp1_pl: {T.Puts(m2, 0, S.Place(Own.ArgDest.to_u32(d, Fr.Depth(cs), top, bank), U32.from_nat(Nv.Wds.length(acc_vs))), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Own.ArgDest.base(d, Fr.Depth(cs), top, bank), 1n+Nv.Wds.length(acc_vs))), yl, yh)) ->
  ArgDestStep5(ru, d, n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, io, most):
  (+m4, +hp2) = can2
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +bs = Own.ArgDest.base(d, sp, top, bank)
  +tu = Own.ArgDest.to_u32(d, sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +hr3 = Sp.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +eaddr2 : {U32.add(S.Place(tu, U32.from_nat(i)), 2) == St.At(Nat.add(bs, 1n+i)) : U32} =
    (%Equal.sym(U32, tu, U32.from_nat(bs), Own.arg_dest.to_u32.eq(d, sp, top, bank, hsp)) : {U32.add(S.Place(_, U32.from_nat(i)), 2) == St.At(Nat.add(bs, 1n+i)) : U32};
     %St.at.place(bs, i) : {U32.add(_, 2) == St.At(Nat.add(bs, 1n+i)) : U32};
     %Equal.sym(Nat, Nat.add(bs, 1n+i), 1n+Nat.add(bs, i), K.add.succ(bs, i)) : {U32.add(St.At(Nat.add(bs, i)), 2) == St.At(_) : U32};
     Ct.at.add2(Nat.add(bs, i)))
  +hp2_pl : {T.Puts(m3, 0, U32.add(S.Place(tu, U32.from_nat(i)), 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(S.Place(tu, U32.from_nat(i)), 2), St.At(Nat.add(bs, 1n+i)), eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +elen1 : {Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), bs) == Nat.add(bs, 1n+i) : Nat} =
    (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)) : {Nat.add(_, bs) == Nat.add(bs, 1n+i) : Nat}; K.add.comm(1n+i, bs))
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), bs)), yl, yh, m4) =
    (%Equal.sym(Nat, Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), bs), Nat.add(bs, 1n+i), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2)
  +hf_k2 : {N.fits(Nu.n31(), Nat.add(bs, 1n+i)) == True{} : Bool} = Fr.room.fits(m3, top, Nat.add(bs, 1n+i), hr3, Own.arg_dest.lt_end(d, sp, top, bank, 1n+i, hsp, hacc))
  +hf_k2c : {N.fits(Nu.n31(), Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), bs)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), bs), Nat.add(bs, 1n+i), elen1) : {N.fits(Nu.n31(), _) == True{} : Bool}; hf_k2)
  +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(bs, 1n+i), yl, yh, m4, hp2, hf_k2, Ct.ge6.add.r(bs, 1n+i, Own.arg_dest.ge6(d, sp, top, bank))))
  +at4 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m4, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    (Qr.fine.calm(ru, Own.ArgDest.code2(d), two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, ins, Qo.dest.two(d)),
      Own.arg_dest.d_both(d, top, pc, sp, bank, acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, m3, m4, Qr.ins.plain(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Own.ArgDest.code2(d), ee, U32.from_nat(i), xl, xh, yl, yh, ins), hp1_pl, hp2_pl,
      Own.arg_dest.puts(d, m3, sp, top, bank, i, Sp.inv.r4(n, top, two, s, vs, cs, bank, m3, hi3), hr3, hsp, K.le.trans(1n+i, 2n+i, top, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hacc)), Own.arg_dest.puts2(d, m3, sp, top, bank, i, Sp.inv.r4(n, top, two, s, vs, cs, bank, m3, hi3), hr3, hsp, hacc))))
  (1n+k, (m4, (hk,
    (Kq.trans(m4, m3, m, Kq.slot(top, m3, Nat.add(bs, 1n+i), yl, yh, m4, hp2, hr3, Own.arg_dest.lt_end(d, sp, top, bank, 1n+i, hsp, hacc)), s3_2),
     (s125_4,
      (Own.arg_dest.inv_put(d, n, top, s, vs, cs, bank, m3, m4, 1n+i, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3),
       (St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, bs, hp2_snoc, hf_k2c, rwy, hwords3),
        %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
          Sp.At(_, m4, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, io);
        at4)))))))

def arg_dest.step2.put1(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)), +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hi2: Sp.Inv(n, top, Own.ArgDest.two(d, top), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), Own.ArgDest.two(d, top), acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, ee => Mt.Ins(Own.ArgDest.two(d, top), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Own.ArgDest.code2(d), ee, U32.from_nat(Nv.Wds.length(acc_vs)), xl, xh, yl, yh)>,
  can1: W.Can.two(m2, 0, St.At(Nat.add(Own.ArgDest.base(d, Fr.Depth(cs), top, bank), Nv.Wds.length(acc_vs))), xl, xh)) ->
  ArgDestStep5(ru, d, n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, io, most):
  (+ee, ins) = hins
  (+m3, +hp1) = can1
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  +bs = Own.ArgDest.base(d, sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp1_pl : {T.Puts(m2, 0, S.Place(Own.ArgDest.to_u32(d, sp, top, bank), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, Own.ArgDest.to_u32(d, sp, top, bank), U32.from_nat(bs), Own.arg_dest.to_u32.eq(d, sp, top, bank, hsp)) : {T.Puts(m2, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
     %St.at.place(bs, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, bs)), xl, xh, m3) = (%K.add.comm(bs, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : {N.fits(Nu.n31(), Nat.add(bs, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(bs, i), hr2, Own.arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc1))
  +hf_k1c : {N.fits(Nu.n31(), Nat.add(i, bs)) == True{} : Bool} = (%K.add.comm(bs, i) : {N.fits(Nu.n31(), _) == True{} : Bool}; hf_k1)
  +hi3 = Own.arg_dest.inv_put(d, n, top, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, bs, hp1_snoc, hf_k1c, rwx, hwords2)
  +s3_2 = Kq.trans(m3, m2, m, Kq.slot(top, m2, Nat.add(bs, i), xl, xh, m3, hp1, hr2, Own.arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc1)), s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(bs, i), xl, xh, m3, hp1, hf_k1, Ct.ge6.add.r(bs, i, Own.arg_dest.ge6(d, sp, top, bank))))
  +hr3 = Sp.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  arg_dest.step2.put2(ru, d, n, top, s, vs, cs, bank, acc_vs, wx, wy, xl, xh, yl, yh, ee, c, k, m, m2, m3, pc, acc, left, b, ts, io, most,
    hk, s3_2, s125_2, hgs, hvs, hsp, hacc, hi3, hwords3, rwy, up, ins, hp1_pl,
    Fr.room.can(m3, top, Nat.add(bs, 1n+i), yl, yh, hr3, Own.arg_dest.lt_end(d, sp, top, bank, 1n+i, hsp, hacc)))

def arg_dest.step2.woke(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)), +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> Ct.NonCell(y),
  +hi: Sp.Inv(n, top, Own.ArgDest.two(d, top), s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hx: Ctq.RefHolds(ru, Own.ArgDest.two(d, top), x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hy: Ctq.RefHolds(ru, Own.ArgDest.two(d, top), y, n, wy, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Own.ArgDest.op2(d), x, y, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), Own.ArgDest.two(d, top), acc, io, most)) ->
  ArgDestStep5(ru, d, n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, io, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+yl, (+yh, (rwy, hyv0))) = hy
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  +fp = Fr.Fp(sp, top, bank)
  +bs = Own.ArgDest.base(d, sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = Own.arg_dest.sp1(d, sp, hsp)
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, bs, lw, Own.arg_dest.ge6(d, sp, top, bank), Own.arg_dest.words_fits(d, m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ctq.ref.val.low(ru, two, x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hyv = Ctq.ref.val.low(ru, two, y, ws, n, yl, yh, m, m2, fp, lw, hyv0)
  +hb2 = Kq.block(Con{Cd.Instr{Own.ArgDest.op2(d), x, y, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +hins0 = Ctq.block.ins.xy.e0(ru, two, Own.ArgDest.op2(d), x, y, Cd.Word32.k{U32.from_nat(i)}, rest, n, m2, pc, kc, fp, xl, xh, yl, yh, hy_if, hxv, hyv, hb2)
  +hins : Sigma<&2, &2, U32, ee => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Own.ArgDest.code2(d), ee, U32.from_nat(i), xl, xh, yl, yh)> =
    (%Own.arg_dest.op2_code(d) : Sigma<&2, &2, U32, ee => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), _, ee, U32.from_nat(i), xl, xh, yl, yh)>;
     %Ct.number.k(n, U32.from_nat(i)) : Sigma<&2, &2, U32, ee => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Own.ArgDest.op2(d)), ee, _, xl, xh, yl, yh)>; hins0)
  arg_dest.step2.put1(ru, d, n, top, s, vs, cs, bank, acc_vs, wx, wy, xl, xh, yl, yh, c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, rwy, up, hins,
    Fr.room.can(m2, top, Nat.add(bs, i), xl, xh, hr2, Own.arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc1)))

def arg_dest.step2(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)), +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> Ct.NonCell(y),
  +hi: Sp.Inv(n, top, Own.ArgDest.two(d, top), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hx: Ctq.RefHolds(ru, Own.ArgDest.two(d, top), x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hy: Ctq.RefHolds(ru, Own.ArgDest.two(d, top), y, n, wy, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Own.ArgDest.op2(d), x, y, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, Own.ArgDest.two(d, top), acc, io)) ->
  ArgDestStep5(ru, d, n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, io, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +htop = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, Own.arg_dest.sp1(d, sp, hsp), htop)
  arg_dest.step2.woke(ru, d, n, top, s, vs, cs, bank, acc_vs, x, y, wx, wy, rest, c, m, pc, kc, acc, io, most, hgs, hvs, hsp, hacc, hy_if, hi, r5, hwords, hx, hy, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), Own.ArgDest.two(d, top), acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at))

def jump.step5.exec(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  +up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ma.Op.number(Re.Op.here(n, Ma.Op.jump{}, f)), 0, Re.Number(n, f), xl, xh, yl, yh)>>>>, +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, False{}}, n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+xl, (+xh, (+yl, (+yh, +ins)))) = hins
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +place = Re.Number(n, f)
  +at2 = Qr.going(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    (Qr.fine.hop(Qr.Rule.with(ru, jb), Ma.Op.number(Re.Op.here(n, Ma.Op.jump{}, f)), two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, place, xl, xh, yl, yh, m2, ins, Qr.hop.in(Qr.Rule.with(ru, jb), Ma.Op.number(Re.Op.here(n, Ma.Op.jump{}, f)), U32.from_nat(sp), hq, nogo.jump(n, f)), Qo.jump(n, f)),
      Jm.jump(n, f, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, place, xl, xh, yl, yh, m2, Qr.ins.plain(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, Ma.Op.jump{}, f)), 0, place, xl, xh, yl, yh, ins))))
  (1n+k, (m2, ((k, (m2, (pc, (left, (b, (ts, ({==}, (up, (Ma.Op.jump{}, (0, (xl, (xh, (yl, (yh, ({==}, ins))))))))))))))),
    (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk, (s3, (s125, (Ct.inv.swap(n, top, two, s, vs, acc_vs, cs, bank, m2, hi2, hwords2),
    %Equal.sym(Md.Cfg, Qr.Last(ru, jb, 1n+k, c, most), Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), {==}) :
      Sp.InFrame(_, m2, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io);
    %Ct.fp.swap(sp, top, bank) :
      Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m2, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, io);
    %Ct.alt.swap(sp, top, bank) :
      Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, io);
    at2))))))))

def jump.step5.woke(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, False{}}, n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc), hwords)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, m2, pc, kc, s3, hb)
  jump.step5.exec(ru, jb, n, top, two, s, vs, acc_vs, cs, bank, f, c, k, m, m2, pc, acc, left, b, ts, io, most, hk, s3, s125, hi2, hwords2, up,
    Ctq.block.ins.none(ru, two, Ma.Op.jump{}, 0, f, rest, n, m2, pc, kc, fp, {==}, hb2), hq)

def jump.step5(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, False{}}, n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump.step5.woke(ru, jb, n, top, two, s, vs, acc_vs, cs, bank, f, rest, c, m, pc, kc, acc, io, most, hgs, hvs, hacc, hsp, hi, r5, hwords, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at), hq)

def jump_one.step5.put(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh),
  +up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), U32.from_nat(Nv.Wds.length(acc_vs)), Re.Number(n, f), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(Fr.Depth(cs), top, bank), Nv.Wds.length(acc_vs))), xl, xh), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, True{}}, n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+yl, (+yh, +ins)) = hins
  (+m3, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +place = Re.Number(n, f)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(Nu.n31(), Nat.add(alt, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc))
  +hf_kc : {N.fits(Nu.n31(), Nat.add(i, alt)) == True{} : Bool} = (%K.add.comm(alt, i) : {N.fits(Nu.n31(), _) == True{} : Bool}; hf_k)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp_snoc, hf_kc, rwx, hwords2)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), xl, xh, m3, hp, hf_k, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +at3 = Qr.going(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    (Qr.fine.hop(Qr.Rule.with(ru, jb), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, ins, Qr.hop.in(Qr.Rule.with(ru, jb), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), U32.from_nat(sp), hq, nogo.jump_one(n, f)), Qo.jump_one(n, f)),
      Jm.jump_one(n, f, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, m3, hp_pl, Ms.alt.puts(m2, top, two, sp, bank, i, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, hi2), hr2, hsp, hacc), Qr.ins.plain(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), U32.from_nat(i), place, xl, xh, yl, yh, ins))))
  (1n+k, (m3, ((k, (m2, (pc, (left, (b, (ts, ({==}, (up, (Ma.Op.jump_one{}, (U32.from_nat(i), (xl, (xh, (yl, (yh, ({==}, ins))))))))))))))),
    (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Kq.trans(m3, m2, m, Kq.slot(top, m2, Nat.add(alt, i), xl, xh, m3, hp, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)), s3),
     (s125_3,
      (Ct.inv.swap(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, m3, hi3, hwords3),
       %Equal.sym(Md.Cfg, Qr.Last(ru, jb, 1n+k, c, most), Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), {==}) :
         Sp.InFrame(_, m3, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io);
       %Ct.fp.swap(sp, top, bank) :
         Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m3, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, io);
       %Ct.alt.swap(sp, top, bank) :
         Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m3, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, io);
       at3))))))))

def jump_one.step5.woke(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hx: Ctq.RefHolds(ru, two, x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(Nv.Wds.length(acc_vs)), f}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, True{}}, n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ctq.ref.val.low(ru, two, x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(i), f}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ex = Ct.mode.e.noncell(x, at, hx_nc)
  +ee_eq : {U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))) == U32.from_nat(i) : U32} =
    (%Equal.sym(U32, De.Mode.e(Cd.Ref.mode(x, at)), 0, ex) : {U32.or(U32.from_nat(i), _) == U32.from_nat(i) : U32}; H.u32.or.zero(U32.from_nat(i)))
  +he0 : {N.fits(Nu.n20(), U32.to_nat(U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), ee_eq) : {N.fits(Nu.n20(), U32.to_nat(_)) == True{} : Bool}; Ct.fits20.from_nat(i, hfi))
  +hins0 = Ctq.block.ins.x(ru, two, Ma.Op.jump_one{}, x, U32.from_nat(i), f, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Ct.noncell.absurd({U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))) == U32.from_nat(k0) : U32}, x, j, k0, hx_nc, eq), hxv, hb2)
  +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), U32.from_nat(i), Re.Number(n, f), xl, xh, yl, yh)>> =
    (%ee_eq : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), _, Re.Number(n, f), xl, xh, yl, yh)>>; hins0)
  jump_one.step5.put(ru, jb, n, top, two, s, vs, acc_vs, cs, bank, f, wx, xl, xh, c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s125, (hgs, (hvs, hsp)), hacc, hi2, hwords2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)), hq)

def jump_one.step5(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hx: Ctq.RefHolds(ru, two, x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(Nv.Wds.length(acc_vs)), f}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, True{}}, n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +htop = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump_one.step5.woke(ru, jb, n, top, two, s, vs, acc_vs, cs, bank, f, x, wx, rest, c, m, pc, kc, acc, io, most, (hgs, (hvs, hsp)), hacc, hfi, hx_nc, hi, r5, hwords, hx, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at), hq)

def jump_two.step5.put2(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Kq.Same3(m, m3), +s125_2: Ct.Same125(m, m3),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hi3: Sp.Inv(n, top, two, s, vs, cs, bank, m3),
  hwords3: St.Words(Nt.Wds.snoc(acc_vs, wx), n, m3, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  +up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  +ins: Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f)), U32.from_nat(Nv.Wds.length(acc_vs)), Re.Number(n, f), xl, xh, yl, yh),
  +hp1_pl: {T.Puts(m2, 0, S.Place(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Nv.Wds.length(acc_vs))), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Alt(Fr.Depth(cs), top, bank), 1n+Nv.Wds.length(acc_vs))), yl, yh), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, True{}}, n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+m4, +hp2) = can2
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +place = Re.Number(n, f)
  +hr3 = Sp.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +eaddr2 : {U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2) == St.At(Nat.add(alt, 1n+i)) : U32} =
    (%St.at.place(alt, i) : {U32.add(_, 2) == St.At(Nat.add(alt, 1n+i)) : U32};
     %Equal.sym(Nat, Nat.add(alt, 1n+i), 1n+Nat.add(alt, i), K.add.succ(alt, i)) : {U32.add(St.At(Nat.add(alt, i)), 2) == St.At(_) : U32};
     Ct.at.add2(Nat.add(alt, i)))
  +hp2_pl : {T.Puts(m3, 0, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), St.At(Nat.add(alt, 1n+i)), eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +elen1 : {Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), alt) == Nat.add(alt, 1n+i) : Nat} =
    (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)) : {Nat.add(_, alt) == Nat.add(alt, 1n+i) : Nat}; K.add.comm(1n+i, alt))
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), alt)), yl, yh, m4) =
    (%Equal.sym(Nat, Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), alt), Nat.add(alt, 1n+i), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2)
  +hf_k2 : {N.fits(Nu.n31(), Nat.add(alt, 1n+i)) == True{} : Bool} = Fr.room.fits(m3, top, Nat.add(alt, 1n+i), hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc))
  +hf_k2c : {N.fits(Nu.n31(), Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), alt)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), alt), Nat.add(alt, 1n+i), elen1) : {N.fits(Nu.n31(), _) == True{} : Bool}; hf_k2)
  +hi4 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m3, m4, 1n+i, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3)
  +hwords4 = St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, alt, hp2_snoc, hf_k2c, rwy, hwords3)
  +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(alt, 1n+i), yl, yh, m4, hp2, hf_k2, Ct.ge6.add.r(alt, 1n+i, Ct.alt.ge6(sp, top, bank))))
  +at4 = Qr.going(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m4, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    (Qr.fine.hop(Qr.Rule.with(ru, jb), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f)), two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, ins, Qr.hop.in(Qr.Rule.with(ru, jb), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f)), U32.from_nat(sp), hq, nogo.jump_two(n, f)), Qo.jump_two(n, f)),
      Jm.jump_two(n, f, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, m3, m4, hp1_pl, hp2_pl, Ct.add2.add1(S.Place(U32.from_nat(alt), U32.from_nat(i))),
      Ms.alt.puts(m3, top, two, sp, bank, i, Sp.inv.r4(n, top, two, s, vs, cs, bank, m3, hi3), hr3, hsp, K.le.trans(1n+i, 2n+i, top, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hacc)),
      (%Equal.sym(U32, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), S.Place(U32.from_nat(alt), U32.from_nat(1n+i)), Ms.second(alt, i)) : My.Yes(My.Puts(two, _)); Ms.alt.puts(m3, top, two, sp, bank, 1n+i, Sp.inv.r4(n, top, two, s, vs, cs, bank, m3, hi3), hr3, hsp, hacc)),
      Qr.ins.plain(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f)), U32.from_nat(i), place, xl, xh, yl, yh, ins))))
  (1n+k, (m4, ((k, (m2, (pc, (left, (b, (ts, ({==}, (up, (Ma.Op.jump_two{}, (U32.from_nat(i), (xl, (xh, (yl, (yh, ({==}, ins))))))))))))))),
    (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Kq.trans(m4, m3, m, Kq.slot(top, m3, Nat.add(alt, 1n+i), yl, yh, m4, hp2, hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)), s3_2),
     (s125_4,
      (Ct.inv.swap(n, top, two, s, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, m4, hi4, hwords4),
       %Equal.sym(Md.Cfg, Qr.Last(ru, jb, 1n+k, c, most), Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), {==}) :
         Sp.InFrame(_, m4, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io);
       %Ct.fp.swap(sp, top, bank) :
         Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m4, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, io);
       %Ct.alt.swap(sp, top, bank) :
         Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m4, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, io);
       at4))))))))

def jump_two.step5.put1(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f)), U32.from_nat(Nv.Wds.length(acc_vs)), Re.Number(n, f), xl, xh, yl, yh),
  can1: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(Fr.Depth(cs), top, bank), Nv.Wds.length(acc_vs))), xl, xh), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, True{}}, n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+m3, +hp1) = can1
  +sp = Fr.Depth(cs)
  +alt = Fr.Alt(sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp1_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : {N.fits(Nu.n31(), Nat.add(alt, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1))
  +hf_k1c : {N.fits(Nu.n31(), Nat.add(i, alt)) == True{} : Bool} = (%K.add.comm(alt, i) : {N.fits(Nu.n31(), _) == True{} : Bool}; hf_k1)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp1_snoc, hf_k1c, rwx, hwords2)
  +s3_2 = Kq.trans(m3, m2, m, Kq.slot(top, m2, Nat.add(alt, i), xl, xh, m3, hp1, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1)), s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), xl, xh, m3, hp1, hf_k1, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +hr3 = Sp.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  jump_two.step5.put2(ru, jb, n, top, two, s, vs, acc_vs, cs, bank, f, wx, wy, xl, xh, yl, yh, c, k, m, m2, m3, pc, acc, left, b, ts, io, most,
    hk, s3_2, s125_2, (hgs, (hvs, hsp)), hacc, hi3, hwords3, rwy, up, ins, hp1_pl,
    Fr.room.can(m3, top, Nat.add(alt, 1n+i), yl, yh, hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)), hq)

def jump_two.step5.woke(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hx: Ctq.RefHolds(ru, two, x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hy: Ctq.RefHolds(ru, two, y, n, wy, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(Nv.Wds.length(acc_vs)), f}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, True{}}, n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+yl, (+yh, (rwy, hyv0))) = hy
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ctq.ref.val.low(ru, two, x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hyv = Ctq.ref.val.low(ru, two, y, ws, n, yl, yh, m, m2, fp, lw, hyv0)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(i), f}, rest}, n, m, m2, pc, kc, s3, hb)
  +ins = Ctq.block.ins.xy.nc(ru, two, Ma.Op.jump_two{}, x, y, U32.from_nat(i), f, rest, n, m2, pc, kc, fp, xl, xh, yl, yh, hx_nc, hy_nc, Ct.fits20.from_nat(i, hfi), hxv, hyv, hb2)
  jump_two.step5.put1(ru, jb, n, top, two, s, vs, acc_vs, cs, bank, f, wx, wy, xl, xh, yl, yh, c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s125, (hgs, (hvs, hsp)), hacc, hi2, hwords2, rwx, rwy, up, ins,
    Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1)), hq)

def jump_two.step5(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hx: Ctq.RefHolds(ru, two, x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hy: Ctq.RefHolds(ru, two, y, n, wy, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(Nv.Wds.length(acc_vs)), f}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpStep5(ru, jb, How.jump{f, True{}}, n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +htop = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump_two.step5.woke(ru, jb, n, top, two, s, vs, acc_vs, cs, bank, f, x, y, wx, wy, rest, c, m, pc, kc, acc, io, most, (hgs, (hvs, hsp)), hacc, hfi, hx_nc, hy_nc, hi, r5, hwords, hx, hy, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at), hq)

def goto.step5.exec(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hat2: F.At(m2, 3, place, arity),
  +up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 65, ee, arity, place, gh, yl, yh)>>, +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  JumpStep5(ru, jb, How.goto{wg, False{}}, n, top, two, s, acc_vs, cs, bank, place, c, m, acc, io, most):
  (+yl, (+yh, +ins)) = hins
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +at2 = Qr.going(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none.hop(Qr.Rule.with(ru, jb), 65, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, ee, yl, yh, U32.from_nat(alt), m2,
      ins, Ch.goto(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, hat2), ({==}, {==}), Qr.hop.let(Qr.Rule.with(ru, jb), 65, U32.from_nat(sp), hq), ({==}, {==})))
  (1n+k, (m2, ((k, (m2, (pc, (left, (b, (ts, ({==}, (up, (65, (ee, (arity, (place, (gh, (yl, (yh, (({==}, {==}), (rwg, ins))))))))))))))))),
    (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk, (s3, (s125, (Ct.inv.swap(n, top, two, s, vs, acc_vs, cs, bank, m2, hi2, hwords2),
    %Equal.sym(Md.Cfg, Qr.Last(ru, jb, 1n+k, c, most), Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), {==}) :
      Sp.InFrame(_, m2, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io);
    %Ct.fp.swap(sp, top, bank) :
      Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m2, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, io);
    %Ct.alt.swap(sp, top, bank) :
      Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, io);
    at2))))))))

def goto.step5.woke(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hg: Ctq.RefVal(ru, two, g, n, place, gh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most), +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  JumpStep5(ru, jb, How.goto{wg, False{}}, n, top, two, s, acc_vs, cs, bank, place, c, m, acc, io, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc), hwords)
  +hg2 = Ctq.ref.val.low(ru, two, g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Kq.read(m, m2, place, s3), hat)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = H.u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at)))
  +he0 : {N.fits(Nu.n20(), U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), ee_eq) : {N.fits(Nu.n20(), U32.to_nat(_)) == True{} : Bool}; Ctq.cell.fits20(ru, two, g, at, n, place, gh, m2, fp, hg2))
  +hins0 = Ctq.block.ins.x(ru, two, Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), g, Cd.Ref.cell{j, k0}, eq)),
    hg2, hb2)
  +en = Ct.number.k(n, arity)
  +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), arity, place, gh, yl, yh)>> =
    (%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), _, place, gh, yl, yh)>>; hins0)
  goto.step5.exec(ru, jb, wg, n, top, two, s, vs, acc_vs, cs, bank, place, gh, arity, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), c, k, m, m2, pc, acc, left, b, ts, io, most, hk, s3, s125, hi2, hwords2, hat2, up, hins, rwg, hq)

def goto.step5(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hg: Ctq.RefVal(ru, two, g, n, place, gh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io), +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  JumpStep5(ru, jb, How.goto{wg, False{}}, n, top, two, s, acc_vs, cs, bank, place, c, m, acc, io, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto.step5.woke(ru, jb, wg, n, top, two, s, vs, acc_vs, cs, bank, g, place, gh, arity, rest, c, m, pc, kc, acc, io, most, hgs, hvs, hacc, hsp, hi, r5, hwords, hg, hat, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at), rwg, hq)

def goto_one.step5.put(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  hat2: F.At(m2, 3, place, arity),
  +up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  +ins: Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 66, U32.from_nat(Nv.Wds.length(acc_vs)), arity, place, gh, yl, yh),
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(Fr.Depth(cs), top, bank), Nv.Wds.length(acc_vs))), yl, yh), +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  JumpStep5(ru, jb, How.goto{wg, True{}}, n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+m3, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), yl, yh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), yl, yh, m3); hp)
  +hf_k : {N.fits(Nu.n31(), Nat.add(alt, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc))
  +hf_kc : {N.fits(Nu.n31(), Nat.add(i, alt)) == True{} : Bool} = (%K.add.comm(alt, i) : {N.fits(Nu.n31(), _) == True{} : Bool}; hf_k)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, yl, yh, hp, hsp, hgs, hvs, hacc, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, yl, yh, m3, n, wy, alt, hp_snoc, hf_kc, rwy, hwords2)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), yl, yh, m3, hp, hf_k, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +at3 = Qr.going(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.one.hop(Qr.Rule.with(ru, jb), 66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), yl, yh, U32.from_nat(alt), m2, m3,
      ins, Ch.goto_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, hat2), ({==}, {==}), hp_pl, Ms.alt.puts(m2, top, two, sp, bank, i, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, hi2), hr2, hsp, hacc), Qr.hop.let(Qr.Rule.with(ru, jb), 66, U32.from_nat(sp), hq), ({==}, {==})))
  (1n+k, (m3, ((k, (m2, (pc, (left, (b, (ts, ({==}, (up, (66, (U32.from_nat(i), (arity, (place, (gh, (yl, (yh, (({==}, {==}), (rwg, ins))))))))))))))))),
    (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Kq.trans(m3, m2, m, Kq.slot(top, m2, Nat.add(alt, i), yl, yh, m3, hp, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)), s3),
     (s125_3,
      (Ct.inv.swap(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wy), cs, bank, m3, hi3, hwords3),
       %Equal.sym(Md.Cfg, Qr.Last(ru, jb, 1n+k, c, most), Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), {==}) :
         Sp.InFrame(_, m3, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io);
       %Ct.fp.swap(sp, top, bank) :
         Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m3, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, io);
       %Ct.alt.swap(sp, top, bank) :
         Sp.At(Sure.Step(Qr.Rule.with(ru, jb), Sure.Steps(ru, k, c, most), most), m3, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, io);
       at3))))))))

def goto_one.step5.woke(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hg_nc: Ct.NonCell(g), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hg: Ctq.RefVal(ru, two, g, n, place, gh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hy: Ctq.RefHolds(ru, two, y, n, wy, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most), +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  JumpStep5(ru, jb, How.goto{wg, True{}}, n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+yl, (+yh, (rwy, hyv0))) = hy
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Nv.Wds.length(acc_vs)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hg2 = Ctq.ref.val.low(ru, two, g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hyv = Ctq.ref.val.low(ru, two, y, ws, n, yl, yh, m, m2, fp, lw, hyv0)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Kq.read(m, m2, place, s3), hat)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +ins0 = Ctq.block.ins.xy.nc(ru, two, Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, Ct.fits20.from_nat(i, hfi), hg2, hyv, hb2)
  +en = Ct.number.k(n, arity)
  +ins : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh) =
    (%en : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0)
  goto_one.step5.put(ru, jb, wg, n, top, two, s, vs, acc_vs, cs, bank, place, gh, arity, wy, yl, yh, c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s125, (hgs, (hvs, hsp)), hacc, hi2, hwords2, rwy, hat2, up, ins,
    Fr.room.can(m2, top, Nat.add(alt, i), yl, yh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)), rwg, hq)

def goto_one.step5(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hg_nc: Ct.NonCell(g), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hg: Ctq.RefVal(ru, two, g, n, place, gh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hy: Ctq.RefHolds(ru, two, y, n, wy, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io), +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  JumpStep5(ru, jb, How.goto{wg, True{}}, n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +htop = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto_one.step5.woke(ru, jb, wg, n, top, two, s, vs, acc_vs, cs, bank, g, y, place, gh, arity, wy, rest, c, m, pc, kc, acc, io, most, (hgs, (hvs, hsp)), hacc, hfi, hg_nc, hy_nc, hi, r5, hwords, hg, hy, hat, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at), rwg, hq)

def call.step5.exec(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +place: U32, +fh: U32, +d: Nat, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+Fr.Depth(cs), top)),
  hdat2: F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 67, ee, U32.from_nat(d), xl, xh, place, fh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Nu.n32(), Fr.Depth(cs))), pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))) ->
  CallStep5(ru, n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, io, most):
  (+xl, (+xh, ins)) = hins
  (+m3, +hp) = can
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +htopf = Ct.room.fits.top(m2, top, hr2)
  +ebase = Ct.call.base.eq(sp, top, hsp1)
  +ealt = Ct.call.alt.eq(sp, top, hsp1, htopf)
  +esp = Ct.u32.add1.succ(sp)
  +hp_save : {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(sp), 1n), 64), pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Left(U32.from_nat(sp), 1n), 64), St.At(Nat.add(Nu.n32(), sp)), Ct.call.save.addr(sp)) :
      {T.Puts(m2, 0, _, pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +s3_23 = Kq.save(top, m2, sp, pc, U32.from_nat(fp), m3, hp, hr2, hsp1)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(Nu.n32(), sp), pc, U32.from_nat(fp), m3, hp, Own.save.fits31(sp, hsp1), Own.save.ge6(sp)))
  +at3 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none(ru, 67, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(d), xl, xh, place, fh, m2, False{},
      U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, ee, xl, xh, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), m3,
      ins, Ch.call(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(d), xl, xh, place, fh, m2, m3, hp_save, (%Equal.sym(U32, U32.add(O.Left(U32.from_nat(sp), 1n), 64), St.At(Nat.add(Nu.n32(), sp)), Ct.call.save.addr(sp)) : My.Yes(My.Puts(two, _)); Ms.saved.puts(two, sp, h1, hsp1))), ({==}, {==}), ({==}, {==})))
  (1n+k, (m3, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Kq.trans(m3, m2, m, s3_23, s3),
     (s125_3,
      (Equal.trans(Maybe<&2, U32>, Me.Read(m3, 3, U32.add(pc, 3)), Me.Read(m2, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Kq.read(m2, m3, U32.add(pc, 3), s3_23), hdat2),
       (Ct.inv.enter.call(n, top, s, vs, acc_vs, cs, bank, pc, m2, m3, hp, hsp, hgs, hvs, hacc, hi2, hwords2),
        %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
          Sp.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, io);
        %ebase : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m3, U32.add(place, 1), _, U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, io);
        %ealt : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m3, U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), _, U32.from_nat(1n+sp), two, acc, io);
        %esp : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m3, U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), _, two, acc, io);
        at3))))))))

def call.step5.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+Fr.Depth(cs), top)),
  hf: Ctq.RefVal(ru, U32.from_nat(Nat.double(top)), f, n, place, fh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, io, most)) ->
  CallStep5(ru, n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, io, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, Ct.next.ge6(sp, top), Ct.next.fits(m, sp, top, acc_vs, hr, hsp, hacc), hwords)
  +hf2 = Ctq.ref.val.low(ru, two, f, ws, n, place, fh, m, m2, fp, lw, hf)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +en = Ct.number.k(n, U32.from_nat(d))
  +hdat2 : F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)) =
    (%en : F.At(m2, 3, U32.add(pc, 3), _); Ct.block.d.at(Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, hb2))
  +hins0 = Ctq.block.ins.y(ru, two, Ma.Op.call{}, f, 0, Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, fp, place, fh, hf_nc, {==}, hf2, hb2)
  +hins : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 67, 0, U32.from_nat(d), xl, xh, place, fh)>> =
    (%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 67, 0, _, xl, xh, place, fh)>>; hins0)
  call.step5.exec(ru, n, top, s, vs, acc_vs, cs, bank, h1, place, fh, d, 0, c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s125, hgs, hvs, hacc, hsp, hi2, hwords2, hdat2, up, hins,
    Fr.room.can(m2, top, Nat.add(Nu.n32(), sp), pc, U32.from_nat(fp), hr2, Ct.save.lt.end(sp, top, hsp1)))

def call.step5(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+Fr.Depth(cs), top)),
  hf: Ctq.RefVal(ru, U32.from_nat(Nat.double(top)), f, n, place, fh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), acc, io)) ->
  CallStep5(ru, n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, io, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  call.step5.woke(ru, n, top, s, vs, acc_vs, cs, bank, h1, f, place, fh, d, rest, c, m, pc, kc, acc, io, most, hgs, hvs, hacc, hsp, hf_nc, hi, r5, hwords, hf, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at))

def call_one.step5.put2(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Kq.Same3(m, m3), +s125_2: Ct.Same125(m, m3),
  +hgs: St.Regs(St.State.regs(s)),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hi3: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3),
  hdat3: F.At(m3, 3, U32.add(pc, 3), U32.from_nat(d)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, b, Sp.Rest(ts, io)),
  ins: Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 68, U32.from_nat(Nv.Wds.length(acc_vs)), U32.from_nat(d), xl, xh, place, fh),
  +hp_save: {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(Fr.Depth(cs)), 1n), 64), pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Base(1n+Fr.Depth(cs), top), Nv.Wds.length(acc_vs))), xl, xh)) ->
  CallStep5(ru, n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, io, most):
  (+m4, +hp2) = can2
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = Nv.Wds.length(acc_vs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +hr3 = Sp.inv.room(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3, hi3)
  +htopf = Ct.room.fits.top(m3, top, hr3)
  +ebase = Ct.call.base.eq(sp, top, hsp1)
  +ealt = Ct.call.alt.eq(sp, top, hsp1, htopf)
  +esp = Ct.u32.add1.succ(sp)
  +to_u32 = U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two))
  +hp2_pl : {T.Puts(m3, 0, S.Place(to_u32, U32.from_nat(i)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, to_u32, U32.from_nat(nb), ebase) : {T.Puts(m3, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>};
     %St.at.place(nb, i) : {T.Puts(m3, 0, _, xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(i, nb)), xl, xh, m4) = (%K.add.comm(nb, i) : W.Put(m3, 0, St.At(_), xl, xh, m4); hp2)
  +hf_k2 : {N.fits(Nu.n31(), Nat.add(nb, i)) == True{} : Bool} = Fr.room.fits(m3, top, Nat.add(nb, i), hr3, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc))
  +s3_34 = Kq.slot(top, m3, Nat.add(nb, i), xl, xh, m4, hp2, hr3, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc))
  +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(nb, i), xl, xh, m4, hp2, hf_k2, Ct.ge6.add.r(nb, i, Ct.next.ge6(sp, top))))
  +at4 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, m4, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.one(ru, 68, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh, m2, False{},
      U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, U32.from_nat(i), xl, xh, to_u32, m3, m4,
      ins, Ch.call_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh, m2, m3, hp_save, (%Equal.sym(U32, U32.add(O.Left(U32.from_nat(sp), 1n), 64), St.At(Nat.add(Nu.n32(), sp)), Ct.call.save.addr(sp)) : My.Yes(My.Puts(two, _)); Ms.saved.puts(two, sp, h1, hsp1))), ({==}, {==}), hp2_pl,
      (%Equal.sym(U32, to_u32, U32.from_nat(nb), ebase) : My.Yes(My.Puts(two, S.Place(_, U32.from_nat(i)))); Ms.local.puts(m3, top, two, 1n+sp, False{}, i, K.p2.snd(Fr.Space(m3, 0, Fr.Frame.end(top)), F.At(m3, 3, 4, two), hr3), hr3, hsp, hacc)), ({==}, {==})))
  (1n+k, (m4, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Kq.trans(m4, m3, m, s3_34, s3_2),
     (s125_4,
      (Equal.trans(Maybe<&2, U32>, Me.Read(m4, 3, U32.add(pc, 3)), Me.Read(m3, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Kq.read(m3, m4, U32.add(pc, 3), s3_34), hdat3),
       (Sp.inv.put.snoc(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, wx, xl, xh, m3, m4, hgs, hacc, hsp, hp2_snoc, rwx, hi3),
        %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
          Sp.At(_, m4, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, io);
        %ebase : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m4, U32.add(place, 1), _, U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, io);
        %ealt : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m4, U32.add(place, 1), to_u32, _, U32.from_nat(1n+sp), two, acc, io);
        %esp : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m4, U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), _, two, acc, io);
        at4))))))))

def call_one.step5.put1(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+Fr.Depth(cs), top)),
  hdat2: F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, b, Sp.Rest(ts, io)),
  ins: Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 68, U32.from_nat(Nv.Wds.length(acc_vs)), U32.from_nat(d), xl, xh, place, fh),
  can1: W.Can.two(m2, 0, St.At(Nat.add(Nu.n32(), Fr.Depth(cs))), pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))) ->
  CallStep5(ru, n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, io, most):
  (+m3, +hp1) = can1
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = Nv.Wds.length(acc_vs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hi3 = Ct.inv.enter.call(n, top, s, vs, acc_vs, cs, bank, pc, m2, m3, hp1, hsp, hgs, hvs, hacc_le, hi2, hwords2)
  +hr3 = Sp.inv.room(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3, hi3)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +s3_23 = Kq.save(top, m2, sp, pc, U32.from_nat(fp), m3, hp1, hr2, hsp1)
  +s3_2 = Kq.trans(m3, m2, m, s3_23, s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(Nu.n32(), sp), pc, U32.from_nat(fp), m3, hp1, Own.save.fits31(sp, hsp1), Own.save.ge6(sp)))
  +hdat3 = Equal.trans(Maybe<&2, U32>, Me.Read(m3, 3, U32.add(pc, 3)), Me.Read(m2, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Kq.read(m2, m3, U32.add(pc, 3), s3_23), hdat2)
  +hp_save : {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(sp), 1n), 64), pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Left(U32.from_nat(sp), 1n), 64), St.At(Nat.add(Nu.n32(), sp)), Ct.call.save.addr(sp)) :
      {T.Puts(m2, 0, _, pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  call_one.step5.put2(ru, n, top, s, vs, acc_vs, cs, bank, h1, place, fh, d, wx, xl, xh, c, k, m, m2, m3, pc, acc, left, b, ts, io, most,
    hk, s3_2, s125_2, hgs, hacc, hsp, hi3, hdat3, rwx, up, ins, hp_save,
    Fr.room.can(m3, top, Nat.add(nb, i), xl, xh, hr3, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc)))

def call_one.step5.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +x: Cd.Ref, +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x), +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+Fr.Depth(cs), top)),
  hx: Ctq.RefHolds(ru, U32.from_nat(Nat.double(top)), x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hf: Ctq.RefVal(ru, U32.from_nat(Nat.double(top)), f, n, place, fh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, io, most)) ->
  CallStep5(ru, n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, io, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = Nv.Wds.length(acc_vs)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, Ct.next.ge6(sp, top), Ct.next.fits(m, sp, top, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ctq.ref.val.low(ru, two, x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hf2 = Ctq.ref.val.low(ru, two, f, ws, n, place, fh, m, m2, fp, lw, hf)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +en = Ct.number.k(n, U32.from_nat(d))
  +hdat2 : F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)) =
    (%en : F.At(m2, 3, U32.add(pc, 3), _); Ct.block.d.at(Ma.Op.call_one{}, x, f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, hb2))
  +ins0 = Ctq.block.ins.xy.nc(ru, two, Ma.Op.call_one{}, x, f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, fp, xl, xh, place, fh, hx_nc, hf_nc, Ct.fits20.from_nat(i, hfi), hxv, hf2, hb2)
  +ins : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 68, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh) =
    (%en : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 68, U32.from_nat(i), _, xl, xh, place, fh); ins0)
  call_one.step5.put1(ru, n, top, s, vs, acc_vs, cs, bank, h1, place, fh, d, wx, xl, xh, c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s125, hgs, hvs, hacc, hsp, hi2, hwords2, hdat2, rwx, up, ins,
    Fr.room.can(m2, top, Nat.add(Nu.n32(), sp), pc, U32.from_nat(fp), hr2, Ct.save.lt.end(sp, top, hsp1)))

def call_one.step5(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +x: Cd.Ref, +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x), +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+Fr.Depth(cs), top)),
  hx: Ctq.RefHolds(ru, U32.from_nat(Nat.double(top)), x, n, wx, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hf: Ctq.RefVal(ru, U32.from_nat(Nat.double(top)), f, n, place, fh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), acc, io)) ->
  CallStep5(ru, n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, io, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +htop = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  call_one.step5.woke(ru, n, top, s, vs, acc_vs, cs, bank, h1, x, f, place, fh, d, wx, rest, c, m, pc, kc, acc, io, most, hgs, hvs, hacc, hsp, hfi, hx_nc, hf_nc, hi, r5, hwords, hx, hf, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at))

def return.step5.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +d2: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32, +d0: Cd.Word32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.Regs(St.State.regs(s)),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), Nu.n16()),
  hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2),
  hdat2: F.At(m2, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), 69, ee, Re.Number(n, d0), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Fp(List.length(&2, Fr.Saved, rest_cs), top, bank2), d2)), xl, xh)) ->
  RetStep5(ru, n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, io, most):
  (calm2, (+hr2, (his2, (_, ((+hvs2_le, (+hh_save, hwords_vs2)), hcalls_rest))))) = hi2
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +fp2 = Fr.Fp(sp_prev, top, bank2)
  +alt2 = Fr.Alt(sp_prev, top, bank2)
  +hg_at = K.p2.fst({Me.Read(m2, 0, St.At(Nat.add(Nu.n32(), sp_prev))) == Some{pc2} : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(Nat.add(Nu.n32(), sp_prev)), 1)) == Some{U32.from_nat(fp2)} : Maybe<&2, U32>}, hh_save)
  +hq_at = K.p2.snd({Me.Read(m2, 0, St.At(Nat.add(Nu.n32(), sp_prev))) == Some{pc2} : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(Nat.add(Nu.n32(), sp_prev)), 1)) == Some{U32.from_nat(fp2)} : Maybe<&2, U32>}, hh_save)
  +hsp1 = Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +hspf = N.fits.le(Nu.n32(), sp_prev, Nu.n16(), Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.v{0n}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==}), {==})
  +htopf = Ct.room.fits.top(m2, top, hr2)
  +esub = Ct.u32.sub1.succ(sp_prev)
  +eaddr : {U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64) == St.At(Nat.add(Nu.n32(), sp_prev)) : U32} =
    (%Equal.sym(U32, U32.sub(U32.from_nat(sp), 1), U32.from_nat(sp_prev), esub) : {U32.add(O.Left(_, 1n), 64) == St.At(Nat.add(Nu.n32(), sp_prev)) : U32}; Ct.call.save.addr(sp_prev))
  +hg_ret : F.At(m2, 0, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), pc2) =
    (%Equal.sym(U32, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), St.At(Nat.add(Nu.n32(), sp_prev)), eaddr) : F.At(m2, 0, _, pc2); hg_at)
  +hq_ret : F.At(m2, 0, U32.add(U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), 1), U32.from_nat(fp2)) =
    (%Equal.sym(U32, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), St.At(Nat.add(Nu.n32(), sp_prev)), eaddr) : F.At(m2, 0, U32.add(_, 1), U32.from_nat(fp2)); hq_at)
  +ealt2 : {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)) == U32.from_nat(alt2) : U32} =
    (%Equal.sym(U32, U32.sub(U32.from_nat(sp), 1), U32.from_nat(sp_prev), esub) :
      {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(_, two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)) == U32.from_nat(alt2) : U32};
     Wr.return.alt(sp_prev, top, bank2, hspf, htopf))
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(fp2), U32.from_nat(d2)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(fp2, d2) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_comm : W.Put(m2, 0, St.At(Nat.add(d2, fp2)), xl, xh, m3) = (%K.add.comm(fp2, d2) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(Nu.n31(), Nat.add(fp2, d2)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(fp2, d2), hr2, Fr.local.lt.end(sp_prev, top, bank2, d2, hsp1, hd2))
  +hge6_k : Li.Le(6n, Nat.add(fp2, d2)) = Li.le([fp2, d2], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp_prev, top, bank2), Unit{}), {==})
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(fp2, d2), xl, xh, m3, hp, hf_k, hge6_k))
  +hi_caller : Sp.Inv(n, top, two, s, vs2, rest_cs, bank2, m2) = (calm2, (hr2, (his2, (hwords_vs2, hcalls_rest))))
  +hi3 = Ct.inv.put.set(n, top, two, s, vs2, rest_cs, bank2, d2, wx, xl, xh, m2, m3, hgs, hvs2_le, hd2, hsp1, hp_comm, rwx, hi_caller)
  +at3 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), U32.sub(U32.from_nat(sp), 1), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.one(ru, 69, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, Re.Number(n, d0), xl, xh, yl, yh, m2, False{},
      U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), U32.sub(U32.from_nat(sp), 1), acc, U32.from_nat(d2), xl, xh, U32.from_nat(fp2), m2, m3,
      ins, Ch.returns(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, Re.Number(n, d0), xl, xh, yl, yh, m2, pc2, U32.from_nat(fp2), U32.from_nat(d2), hg_ret, hq_ret, hdat2,
        (%Equal.sym(U32, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), St.At(Nat.add(Nu.n32(), sp_prev)), eaddr) : My.Yes(My.Loads.in(two, _)); Ms.saved.loads(two, sp_prev, hsp1))), ({==}, {==}), hp_pl,
      Ms.local.puts(m2, top, two, sp_prev, bank2, d2, K.p2.snd(Fr.Space(m2, 0, Fr.Frame.end(top)), F.At(m2, 3, 4, two), hr2), hr2, hsp1, hd2), ({==}, {==})))
  (1n+k, (m3, (hk,
    (Kq.trans(m3, m2, m, Kq.slot(top, m2, Nat.add(fp2, d2), xl, xh, m3, hp, hr2, Fr.local.lt.end(sp_prev, top, bank2, d2, hsp1, hd2)), s3),
     (s125_3,
      (hi3,
       %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
         Sp.At(_, m3, U32.add(pc2, 4), U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp_prev), two, acc, io);
       %ealt2 : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m3, U32.add(pc2, 4), U32.from_nat(fp2), _, U32.from_nat(sp_prev), two, acc, io);
       %esub : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m3, U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), _, two, acc, io);
       at3))))))

def return.step5.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +d2: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), Nu.n16()),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hx: Ctq.RefHolds(ru, U32.from_nat(Nat.double(top)), x, n, wx, m, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, pc, kc),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, io, most)) ->
  RetStep5(ru, n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, io, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +fp2 = Fr.Fp(sp_prev, top, bank2)
  +s3 = Kq.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, Own.r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +hi2 = Sp.inv.low(n, top, two, s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2, hi2)
  +hxv = Ctq.ref.val.low(ru, two, x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hdat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{U32.from_nat(d2)}, Kq.read(m, m2, U32.add(pc2, 3), s3), hdat)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = H.u32.zero.or(De.Mode.e(Cd.Ref.mode(x, at)))
  +he0 : {N.fits(Nu.n20(), U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), ee_eq) : {N.fits(Nu.n20(), U32.to_nat(_)) == True{} : Bool}; Ctq.cell.fits20(ru, two, x, at, n, xl, xh, m2, fp, hxv))
  +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Ma.Op.return{}), U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), Re.Number(n, d0), xl, xh, yl, yh)>> =
    (%Bl.op.same(d0, Ma.Op.return{}, Re.Marks.on(Re.Nums.marks(n)), {==}) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(_), U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), Re.Number(n, d0), xl, xh, yl, yh)>>;
      Ctq.block.ins.x(ru, two, Ma.Op.return{}, x, 0, d0, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), x, Cd.Ref.cell{j, k0}, eq)),
    hxv, hb2))
  return.step5.put(ru, n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, d2, wx, xl, xh, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), d0, c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s125, hgs, hd2, hsp, hi2, hdat2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(fp2, d2), xl, xh, hr2, Fr.local.lt.end(sp_prev, top, bank2, d2, hsp1, hd2)))

def return.step5(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hvs2: Li.Le(1n+Nv.Wds.length(vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), Nu.n16()),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hx: Ctq.RefHolds(ru, U32.from_nat(Nat.double(top)), x, n, wx, m, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(Nv.Wds.length(vs2))),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, pc, kc),
  at: Sp.At(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, io)) ->
  RetStep5(ru, n, top, s, Nt.Wds.snoc(vs2, wx), rest_cs, bank2, pc2, c, m, acc, io, most):
  (calm, (hr, _)) = hi
  +sp : Nat = 1n+List.length(&2, Fr.Saved, rest_cs)
  +htop = Li.le([Nv.Wds.length(vs2), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs2, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  %Ct.wds.set.len(vs2, wx) : RetStep5(ru, n, top, s, _, rest_cs, bank2, pc2, c, m, acc, io, most)
  return.step5.woke(ru, n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, x, d0, Nv.Wds.length(vs2), wx, rest, c, m, pc, kc, acc, io, most,
    hgs, hvs, hvs2, hsp, hi, r5, hx, hdat, hb,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, calm, r5, nz, at))

def ExpsEval(+ru: Qr.Rule, es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat) -> Data:
  match es ws:
    case Nil{} Nil{}:
      Unit
    case Con{e, er} Con{w, wr}:
      K.P2({Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws_m, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>}, ExpsEval(ru, er, wr, vs, ws_m, gs_r, pg))
    case _ _:
      Empty

def exps.runs.eval.cons.of(+ru: Qr.Rule, +e: Nt.Exp, +er: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws: List<&2, Nt.Wd>,
  +w: Nt.Wd, +wr: List<&2, Nt.Wd>,
  ew: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws_m, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  ews: {ws == Con{w, wr} : List<&2, Nt.Wd>},
  hr: K.P2({Nv.Wds.length(wr) == List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(ru, er, wr, vs, ws_m, gs_r, pg))) ->
  K.P2({Nv.Wds.length(ws) == 1n+List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(ru, Con{e, er}, ws, vs, ws_m, gs_r, pg)):
  (elen, hev) = hr
  %Equal.sym(List<&2, Nt.Wd>, ws, Con{w, wr}, ews) :
    K.P2({Nv.Wds.length(_) == 1n+List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(ru, Con{e, er}, _, vs, ws_m, gs_r, pg))
  (Equal.cong(Nat, Nat, k => 1n+k, Nv.Wds.length(wr), List.length(&2, Nt.Exp, er), elen), (ew, hev))

def exps.runs.eval.cons(+ru: Qr.Rule, +e: Nt.Exp, +er: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws: List<&2, Nt.Wd>,
  sp: Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, List<&2, Nt.Wd>, wr =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws_m, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
      K.P2({Ck.Exp.runs(Qr.Rule.zo(ru), er, vs, ws_m, gs_r, pg) == Some{wr} : Maybe<&2, List<&2, Nt.Wd>>},
        {ws == Con{w, wr} : List<&2, Nt.Wd>}))>>,
  rec: @+wr: List<&2, Nt.Wd> -> {Ck.Exp.runs(Qr.Rule.zo(ru), er, vs, ws_m, gs_r, pg) == Some{wr} : Maybe<&2, List<&2, Nt.Wd>>} ->
    K.P2({Nv.Wds.length(wr) == List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(ru, er, wr, vs, ws_m, gs_r, pg))) ->
  K.P2({Nv.Wds.length(ws) == 1n+List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(ru, Con{e, er}, ws, vs, ws_m, gs_r, pg)):
  (+w, (+wr, (ew, (ewr, ews)))) = sp
  exps.runs.eval.cons.of(ru, e, er, vs, ws_m, gs_r, pg, ws, w, wr, ew, ews, rec(wr)(ewr))

def exps.runs.eval(+ru: Qr.Rule, es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws: List<&2, Nt.Wd>,
  h: {Ck.Exp.runs(Qr.Rule.zo(ru), es, vs, ws_m, gs_r, pg) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  K.P2({Nv.Wds.length(ws) == List.length(&2, Nt.Exp, es) : Nat}, ExpsEval(ru, es, ws, vs, ws_m, gs_r, pg)):
  match es h:
    case Nil{} h0:
      +ews = Equal.sym(List<&2, Nt.Wd>, Nil{}, ws, K.some.inj(List<&2, Nt.Wd>, Nil{}, ws, h0))
      %Equal.sym(List<&2, Nt.Wd>, ws, Nil{}, ews) :
        K.P2({Nv.Wds.length(_) == 0n : Nat}, ExpsEval(ru, Nil{}, _, vs, ws_m, gs_r, pg))
      ({==}, Unit{})
    case Con{+e, +er} h0:
      exps.runs.eval.cons(ru, e, er, vs, ws_m, gs_r, pg, ws,
        Own.wds.cons.some(Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws_m, gs_r, pg), Ck.Exp.runs(Qr.Rule.zo(ru), er, vs, ws_m, gs_r, pg), ws, h0),
        +wr => hwr => exps.runs.eval(ru, er, vs, ws_m, gs_r, pg, wr, hwr))

def ArgsRes(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +dest: Nat, +r: Cd.Out, +bound: Nat, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -io: Sp.Streams, +most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, bound),
      K.P2(Kq.Same3(m, m2),
        K.P2(Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most),
          K.P2(St.Words(acc_out, n, m2, 0, dest),
            K.P2(Bl.Block(Ex.Out.xs(r), n, m2, pc2, kc2),
              Sp.InFrame(Sure.Steps(ru, k, c, most), m2, pc2, sp, top, bank, two, acc, io))))))>>>>

def args.step5.fin(+ru: Qr.Rule, +b1: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +dest: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc2: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  +hsi1: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc1, 4), kc2),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n),
      K.P2(Kq.Same3(m1, m2),
        K.P2(Ct.Same125(m1, m2),
          K.P2(Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2),
            K.P2(St.Words(acc_out, n, m2, 0, dest),
              Sp.InFrame(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, U32.add(pc1, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>) ->
  ArgsRes(ru, n, top, two, ws_m, gs_r, pg, vs, acc_out, cs, bank, dest, r, Nat.add(b1, 2n), c, m, acc, io, most):
  (+k2, (+m2, (+hk2, (+s3_2, (+s125_2, (hi2, (hwords2, at2))))))) = hs
  +sp = Fr.Depth(cs)
  (Nat.add(k1, k2), (m2, (U32.add(pc1, 4), (kc2,
    (Ct.le.add(k1, b1, k2, 2n, hk1, hk2),
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, cs, bank, bank, m1, m2, most, s125_2, hi2, hsi1),
       (hwords2,
        (Kq.block(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 4), kc2, s3_2, hbr1),
         %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
           Sp.InFrame(_, m2, U32.add(pc1, 4), sp, top, bank, two, acc, io);
         at2)))))))))

def args_one.dest5.step(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hvs: Li.Le(Nv.Wds.length(vs), top), +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)),
  +hsi: Ic.StateInv(n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hn: Exq.NeedRes(ru, x, True{}, t, Cd.Put(Own.ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, Nv.Wds.length(acc_vs), r),
    n, top, Own.ArgDest.two(d, top), Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, io, most)) ->
  ArgsRes(ru, n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Own.ArgDest.base(d, Fr.Depth(cs), top, bank), r, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  +hsp1 = Own.arg_dest.sp1(d, sp, hsp)
  +r1 = Cd.Put(Own.ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, Nv.Wds.length(acc_vs), r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Own.ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = Own.arg_dest.words_same_mem(d, acc_vs, n, sp, top, bank, m, m1, hsp, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(ru, two, Cd.Exp.ref(x, True{}, t), n, top, sp, bank, wx, xl, xh, m1, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1, hi1), Sp.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1, hi1), hsp1, Own.ref_bound.mono(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t), top, hut, rbx), rwx, rmx, nax)
  +hbr1 = Own.block.tail(Own.ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Cd.Ref.mode(Cd.Exp.ref(x, True{}, t), U32.sub(kc1, pc1)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Cd.Ref.mode(Cd.Exp.ref(x, True{}, t), U32.sub(kc1, pc1)))))))
  args.step5.fin(ru, Ex.Exp.budget(x), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Own.ArgDest.base(d, sp, top, bank), r, c, k1, m, m1, pc1, kc2, acc, io, most, hk1, s3_1, hsi1, hbr1,
    arg_dest.step1(ru, d, n, top, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, acc_vs, Cd.Exp.ref(x, True{}, t), wx, Ex.Out.xs(r),
      Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs, hsp, hacc, hi1, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), hwords1, hx1, hb1a, at1))

def args_one.dest5(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Args.one(Own.ArgDest.op1(d), x, Nv.Wds.length(acc_vs), t, r)), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +ev: {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws_m, gs_r, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Args.one(Own.ArgDest.op1(d), x, Nv.Wds.length(acc_vs), t, r)), n),
  +hsi: Ic.StateInv(n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Args.one(Own.ArgDest.op1(d), x, Nv.Wds.length(acc_vs), t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, Own.ArgDest.two(d, top), acc, io)) ->
  ArgsRes(ru, n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Own.ArgDest.base(d, Fr.Depth(cs), top, bank), r, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, io, most):
  +two = Own.ArgDest.two(d, top)
  +hsp1 = Own.arg_dest.sp1(d, Fr.Depth(cs), hsp)
  +r1 = Cd.Put(Own.ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, Nv.Wds.length(acc_vs), r)
  +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
  +hok = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(r), n),
    Own.need.ok.one(x, True{}, t, Own.ArgDest.op1(d), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}, r, n, nv, hbool, hv, hiw))
  args_one.dest5.step(ru, d, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r, c, m, pc, acc, io, most, hvs, hacc, hsp, hsi, hwords,
    exp.need.of_code(ru, x, True{}, t, r1, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, io, most, nv,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, htop_o, hsp1, hbool, hu, hv, hok, ev,
      Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb, at))

def args_two.dest5.step2(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Kq.Same3(m, m1),
  +hvs: Li.Le(Nv.Wds.length(vs), top), +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t)), +nax: Ex.NotAny(Cd.Exp.ref(x, True{}, t)),
  rwx: Re.Is(n, wx, xl, xh), rmx1: Exq.RefMatch(ru, Cd.Exp.ref(x, True{}, t), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +hsi1: Ic.StateInv(n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hn2: Exq.NeedRes(ru, y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
    Cd.Put(Own.ArgDest.op2(d), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), Nv.Wds.length(acc_vs), r),
    n, top, Own.ArgDest.two(d, top), Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most)) ->
  ArgsRes(ru, n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Own.ArgDest.base(d, Fr.Depth(cs), top, bank), r, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, io, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  +hsp1 = Own.arg_dest.sp1(d, sp, hsp)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +r2 = Cd.Put(Own.ArgDest.op2(d), rx, ry, Nv.Wds.length(acc_vs), r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, ok2, u, r2)), Cd.Out.count(r2))
  +ins0 : Cd.Instr = Cd.Instr{Own.ArgDest.op2(d), rx, ry, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords2 = Own.arg_dest.words_same_mem(d, acc_vs, n, sp, top, bank, m1, m2, hsp, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, ok2, u), top, huv, hvt)
  +rmx2 = Exq.ref.match.keep_below(ru, rx, n, m1, m2, Fr.Fp(sp, top, bank), u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +hr2 = Sp.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2)
  +hx2 = ref_holds.of_match(ru, two, rx, n, top, sp, bank, wx, xl, xh, m2, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp1, Own.ref_bound.mono(rx, u, top, hu_top, rbx), rwx, rmx2, nax)
  +hy2 = ref_holds.of_match(ru, two, ry, n, top, sp, bank, wy, yl, yh, m2, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp1, Own.ref_bound.mono(ry, Cd.Exp.next(y, ok2, u), top, hvt, rby), rwy, rmy, nay)
  +hbr2 = Own.block.tail(Own.ArgDest.op2(d), rx, ry, 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a)
  +kc3 = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(rx, U32.sub(kc2, pc2)), Cd.Ref.mode(ry, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(rx, U32.sub(kc2, pc2)))))))
  %K.add.assoc(Ex.Exp.budget(x), Ex.Exp.budget(y), 2n) :
    ArgsRes(ru, n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Own.ArgDest.base(d, sp, top, bank), r, _, c, m, acc, io, most)
  args.step5.fin(ru, Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Own.ArgDest.base(d, sp, top, bank), r, c, Nat.add(k1, k2), m, m2, pc2, kc3, acc, io, most,
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2),
    Kq.trans(m2, m1, m, s3_2, s3_1), hsi2, hbr2,
    arg_dest.step2(ru, d, n, top, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, acc_vs, rx, ry, wx, wy, Ex.Out.xs(r),
      Sure.Steps(ru, Nat.add(k1, k2), c, most), m2, pc2, kc2, acc, io, most,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), hvs, hsp, hacc,
      hf => Own.exp.ok2.noncell(x, t, y, u, hlvy, hf), hi2, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), hwords2, hx2, hy2, hb2a,
      (%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
        Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc, io); at2)))

def args_two.dest5.step1(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top), +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool}, +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hoky: Ex.ExpOk(Own.ScrubExp(y), n),
  +hsi: Ic.StateInv(n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hn1: Exq.NeedRes(ru, x, True{}, t,
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
      Cd.Put(Own.ArgDest.op2(d), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), Nv.Wds.length(acc_vs), r)),
    n, top, Own.ArgDest.two(d, top), Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, io, most)) ->
  ArgsRes(ru, n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Own.ArgDest.base(d, Fr.Depth(cs), top, bank), r, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx1, (rbx, (nax, (_, (+htu, (+hut, (+htr1, (hb1, at1)))))))))))))))))))) = hn1
  +sp = Fr.Depth(cs)
  +two = Own.ArgDest.two(d, top)
  +hsp1 = Own.arg_dest.sp1(d, sp, hsp)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +r2 = Cd.Put(Own.ArgDest.op2(d), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), Nv.Wds.length(acc_vs), r)
  +r1 = Cd.Exp.need(y, ok2, u, r2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
  +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
  +hvs_u = K.le.trans(Nv.Wds.length(vs), t, u, hvs_t, htu)
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = Own.arg_dest.words_same_mem(d, acc_vs, n, sp, top, bank, m, m1, hsp, hacc_le, sm1, hwords)
  args_two.dest5.step2(ru, d, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, xl, xh, t, r, c, k1, m, m1, pc1, acc, io, most,
    hk1, s3_1, hvs, hacc, hsp, rbx, nax, rwx, rmx1, hsi1, hwords1,
    exp.need.of_code(ru, y, ok2, u, r2, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wy, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, nv,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_u, hut, htr1, hsp1, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

def args_two.dest5(+ru: Qr.Rule, +d: Own.ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Args.two(Own.ArgDest.op2(d), x, y, Nv.Wds.length(acc_vs), t, r)), top),
  +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top), +hsp: Own.ArgDest.SpOk(d, Fr.Depth(cs)),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws_m, gs_r, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Args.two(Own.ArgDest.op2(d), x, y, Nv.Wds.length(acc_vs), t, r)), n),
  +hsi: Ic.StateInv(n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Own.ArgDest.base(d, Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Args.two(Own.ArgDest.op2(d), x, y, Nv.Wds.length(acc_vs), t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, Own.ArgDest.two(d, top), acc, io)) ->
  ArgsRes(ru, n, top, Own.ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Own.ArgDest.base(d, Fr.Depth(cs), top, bank), r, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, io, most):
  +two = Own.ArgDest.two(d, top)
  +hsp1 = Own.arg_dest.sp1(d, Fr.Depth(cs), hsp)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +r2 = Cd.Put(Own.ArgDest.op2(d), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), Nv.Wds.length(acc_vs), r)
  +r1 = Cd.Exp.need(y, ok2, u, r2)
  +sx = Own.need.ok.two(x, True{}, t, y, ok2, u, Own.ArgDest.op2(d), 0, Cd.Word32.k{U32.from_nat(Nv.Wds.length(acc_vs))}, r, n, nv, hbool, hvx, hvy, hiw)
  +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sx)
  +hoky = K.p2.fst(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sx))
  args_two.dest5.step1(ru, d, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r, c, m, pc, acc, io, most, nv,
    hvs_t, ht_top, hacc, hsp, hbool, hu, hvy, evy, hoky, hsi, hwords,
    exp.need.of_code(ru, x, True{}, t, r1, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, io, most, nv,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, htop_o, hsp1, hbool, hu, hvx, hokx, evx,
      Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb, at))

# the last step is the jump, and jb says whether it may come from the depth 1
def JumpLast5(+ru: Qr.Rule, +jb: Bool, +how: How, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, +most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(Before(ru, how, n, two, top, sp, bank, c, k, acc, io, most), K.P2(L.Le(1n, k),
      K.P2(L.Le(k, bound),
        K.P2(Kq.Same3(m, m2),
          K.P2(Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), ws_out, cs, Bool.not(bank), m2, most),
            Sp.InFrame(Qr.Last(ru, jb, k, c, most), m2, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io))))))>>

# the same with the same rule in the last step
def JumpOut5(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, +most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k),
      K.P2(L.Le(k, bound),
        K.P2(Kq.Same3(m, m2),
          K.P2(Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), ws_out, cs, Bool.not(bank), m2, most),
            Sp.InFrame(Sure.Steps(ru, k, c, most), m2, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io)))))>>

# LEMMA
def jump.last.same(+fs: Maybe<&2, List<&2, U32>>, +zo: Ck.Rule, +jb: Bool, +how: How, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, h: JumpLast5(Qr.Rule{fs, zo, jb}, jb, how, bound, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, io, most)) ->
  JumpOut5(Qr.Rule{fs, zo, jb}, bound, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, io, most):
  (+k, (+m2, (_, (hge, (hk, (s3, (si, at))))))) = h
  (k, (m2, (hge, (hk, (s3, (si, (%Qr.last.same(fs, zo, jb, k, c, most) : Sp.InFrame(_, m2, U32.add(place, 1), Fr.Depth(cs), top, Bool.not(bank), two, acc, io); at)))))))

def jump.out5.chain(+ru: Qr.Rule, +jb: Bool, +how: How, +b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  h2: JumpLast5(ru, jb, how, b2, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  JumpLast5(ru, jb, how, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, io, most):
  (+k2, (+m2, (bf, (+hge2, (+hk2, (+s3_2, (hsi2, at2))))))) = h2
  +sp = Fr.Depth(cs)
  (Nat.add(k1, k2), (m2, (before.add(ru, how, n, two, top, sp, bank, c, k1, k2, acc, io, most, bf),
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge2, Unit{}), {==}),
     (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
      (Kq.trans(m2, m1, m, s3_2, s3_1),
       (hsi2,
        %Equal.sym(Md.Cfg, Qr.Last(ru, jb, Nat.add(k1, k2), c, most), Qr.Last(ru, jb, k2, Sure.Steps(ru, k1, c, most), most), Qr.last.add(ru, jb, k1, k2, c, most, hge2)) :
          Sp.InFrame(_, m2, U32.add(place, 1), sp, top, Bool.not(bank), two, acc, io);
        at2)))))))

def jump.step5.fin(+ru: Qr.Rule, +jb: Bool, +how: How, +b1: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle: L.Le(Nat.add(b1, 2n), bt), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  +hsi1: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(Before(ru, how, n, two, top, Fr.Depth(cs), bank, Sure.Steps(ru, k1, c, most), k2, acc, io, most), K.P2(L.Le(1n, k2),
      K.P2(L.Le(k2, 2n),
        K.P2(Kq.Same3(m1, m2),
          K.P2(Ct.Same125(m1, m2),
            K.P2(Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, ws_out, cs, Bool.not(bank), m2),
              Sp.InFrame(Qr.Last(ru, jb, k2, Sure.Steps(ru, k1, c, most), most), m2, U32.add(place, 1), Fr.Depth(cs), top, Bool.not(bank), two, acc, io)))))))>>) ->
  JumpLast5(ru, jb, how, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, io, most):
  (+k2, (+m2, (bf, (+hge2, (+hk2, (+s3_2, (+s125_2, (hi2, at2)))))))) = hs
  jump.out5.chain(ru, jb, how, b1, 2n, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, k1, m, m1, acc, io, most, hle, hk1, s3_1,
    (k2, (m2, (bf, (hge2, (hk2, (s3_2, (Own.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, ws_out, cs, cs, bank, Bool.not(bank), m1, m2, most, s125_2, hi2, hsi1), at2))))))))

def jump.put5.one(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hlim: Li.Le(1n+Nv.Wds.length(acc_vs), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hsi: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hn: Exq.NeedRes(ru, x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, Nv.Wds.length(acc_vs), f, r),
    n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, io, most), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (hlvx, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = Fr.Depth(cs)
  +r1 = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, Nv.Wds.length(acc_vs), f, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, U32.from_nat(Nv.Wds.length(acc_vs)), f}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = Own.words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(ru, two, Cd.Exp.ref(x, False{}, t), n, top, sp, bank, wx, xl, xh, m1, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1, hi1), Sp.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1, hi1), hsp, Own.ref_bound.mono(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t), top, hut, rbx), rwx, rmx, nax)
  +hfi = Own.fits20.of_limit(Nv.Wds.length(acc_vs), Li.le([Nv.Wds.length(acc_vs)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (hlim, Unit{}), {==}))
  jump.step5.fin(ru, jb, How.jump{f, True{}}, Ex.Exp.budget(x), Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, k1, m, m1, acc, io, most,
    Li.le([Ex.Exp.budget(x)], [], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}}, Unit{}, {==}), hk1, s3_1, hsi1,
    jump_one.step5(ru, jb, n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, acc_vs, cs, bank, f, Cd.Exp.ref(x, False{}, t), wx, Ex.Out.xs(r),
      Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, (Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), (hvs, hsp)), hacc, hfi, Own.noncell.of_leaves(Cd.Exp.ref(x, False{}, t), hlvx), hi1, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), hwords1, hx1, hb1a, at1, hq))

def jump.put5.two.step2(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Kq.Same3(m, m1),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hlim: Li.Le(2n+Nv.Wds.length(acc_vs), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t)),
  +nax: Ex.NotAny(Cd.Exp.ref(x, False{}, t)),
  +hx_nc: Ct.NonCell(Cd.Exp.ref(x, False{}, t)),
  rwx: Re.Is(n, wx, xl, xh),
  rmx1: Exq.RefMatch(ru, Cd.Exp.ref(x, False{}, t), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +hsi1: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hn2: Exq.NeedRes(ru, y, False{}, Cd.Exp.next(x, False{}, t),
    Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), Nv.Wds.length(acc_vs), f, r),
    n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +sp = Fr.Depth(cs)
  +u = Cd.Exp.next(x, False{}, t)
  +rx = Cd.Exp.ref(x, False{}, t)
  +ry = Cd.Exp.ref(y, False{}, u)
  +r2 = Cd.Last(Ma.Op.jump_two{}, rx, ry, Nv.Wds.length(acc_vs), f, r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, False{}, u, r2)), Cd.Out.count(r2))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump_two{}, rx, ry, U32.from_nat(Nv.Wds.length(acc_vs)), f}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords2 = Own.words.same_mem.alt(acc_vs, n, sp, top, bank, m1, m2, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, False{}, u), top, huv, hvt)
  +rmx2 = Exq.ref.match.keep_below(ru, rx, n, m1, m2, Fr.Fp(sp, top, bank), u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +hr2 = Sp.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2)
  +hx2 = ref_holds.of_match(ru, two, rx, n, top, sp, bank, wx, xl, xh, m2, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, Own.ref_bound.mono(rx, u, top, hu_top, rbx), rwx, rmx2, nax)
  +hy2 = ref_holds.of_match(ru, two, ry, n, top, sp, bank, wy, yl, yh, m2, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, Own.ref_bound.mono(ry, Cd.Exp.next(y, False{}, u), top, hvt, rby), rwy, rmy, nay)
  +hfi = Own.fits20.of_limit(Nv.Wds.length(acc_vs), Li.le([Nv.Wds.length(acc_vs)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (hlim, Unit{}), {==}))
  jump.step5.fin(ru, jb, How.jump{f, True{}}, Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, Nat.add(k1, k2), m, m2, acc, io, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.k{3n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2),
    Kq.trans(m2, m1, m, s3_2, s3_1), hsi2,
    jump_two.step5(ru, jb, n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, acc_vs, cs, bank, f, rx, ry, wx, wy, Ex.Out.xs(r),
      Sure.Steps(ru, Nat.add(k1, k2), c, most), m2, pc2, kc2, acc, io, most,
      (Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), (hvs, hsp)), hacc, hfi, hx_nc, Own.noncell.of_leaves(ry, hlvy), hi2, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), hwords2, hx2, hy2, hb2a,
      (%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
        Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc, io); at2), hq))

def jump.put5.two.step1(+ru: Qr.Rule, +jb: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +hacc: Li.Le(2n+Nv.Wds.length(acc_vs), top),
  +hlim: Li.Le(2n+Nv.Wds.length(acc_vs), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hoky: Ex.ExpOk(Own.ScrubExp(y), n),
  +hsi: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hn1: Exq.NeedRes(ru, x, False{}, t,
    Cd.Exp.need(y, False{}, Cd.Exp.next(x, False{}, t),
      Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), Nv.Wds.length(acc_vs), f, r)),
    n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, io, most), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx1, (rbx, (nax, (hlvx, (+htu, (+hut, (+htr1, (hb1, at1)))))))))))))))))))) = hn1
  +sp = Fr.Depth(cs)
  +u = Cd.Exp.next(x, False{}, t)
  +r2 = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), Nv.Wds.length(acc_vs), f, r)
  +r1 = Cd.Exp.need(y, False{}, u, r2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))
  +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
  +hvs_u = K.le.trans(Nv.Wds.length(vs), t, u, hvs_t, htu)
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = Own.words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  jump.put5.two.step2(ru, jb, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, f, x, y, wx, wy, xl, xh, t, r, c, k1, m, m1, pc1, acc, io, most,
    hk1, s3_1, hvs, hacc, hlim, hsp, rbx, nax, Own.noncell.of_leaves(Cd.Exp.ref(x, False{}, t), hlvx), rwx, rmx1, hsi1, hwords1,
    exp.need.of_code(ru, y, False{}, u, r2, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wy, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, nv,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_u, hut, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1), hq)

def jump.put5.cons(+ru: Qr.Rule, +jb: Bool, +how: How, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +erest: List<&2, Nt.Exp>,
  +wx: Nt.Wd, +wy: Nt.Wd, +wz: Nt.Wd, +wrest: List<&2, Nt.Wd>, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  h1: ArgsRes(ru, n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Fr.Alt(Fr.Depth(cs), top, bank), r2, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, io, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most) ->
    St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Alt(Fr.Depth(cs), top, bank)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.InFrame(c1, m1, pc1, Fr.Depth(cs), top, bank, two, acc, io) ->
    JumpLast5(ru, jb, how, Ct.Exps.budget(Con{z, erest}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, c1, m1, acc, io, most)) ->
  JumpLast5(ru, jb, how, Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}), cs, bank, place, c, m, acc, io, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  +evs : {List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
    Equal.trans(List<&2, Nt.Wd>,
      List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}),
      List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
      List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
      Ct.app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
      Ct.app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
  %evs : JumpLast5(ru, jb, how, Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, io, most)
  jump.out5.chain(ru, jb, how, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), Ct.Exps.budget(Con{z, erest}), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}),
    n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, c, k1, m, m1, acc, io, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [],
      Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Li.E.v{2n}},
      Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.v{2n}}}, Unit{}, {==}),
    hk1, s3_1, rec(Sure.Steps(ru, k1, c, most))(m1)(pc1)(kc1)(hsi1)(hwords1)(hb1)(at1))

def jump.put5(+ru: Qr.Rule, +jb: Bool, es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Jump.put(es, f, Nv.Wds.length(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), top),
  +hlim: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +hev: ExpsEval(ru, es, ws, vs, ws_m, gs_r, pg),
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Jump.put(es, f, Nv.Wds.length(acc_vs), t, r)), n),
  +hsi: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Jump.put(es, f, Nv.Wds.length(acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs), +hq: {(jb || Bool.not(U32.is_eq(U32.from_nat(Fr.Depth(cs)), 1))) == True{} : Bool}) ->
  JumpLast5(ru, jb, How.jump{f, How.any(ws)}, Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} _ hle _ _ _ _ hb0:
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}
      +hb0a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m, pc, kc) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m, pc, kc); hb0)
      +hacc : Li.Le(Nv.Wds.length(acc_vs), top) = (%K.add.zero(Nv.Wds.length(acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        JumpLast5(ru, jb, How.jump{f, False{}}, 3n, n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most)
      jump.step5.fin(ru, jb, How.jump{f, False{}}, 0n, 3n, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, f), c, 0n, m, m, acc, Sp.Streams{gs, xs, qs}, most, {==}, {==}, Kq.refl(m), hsi,
        jump.step5(ru, jb, n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, acc_vs, cs, bank, f, Ex.Out.xs(r),
          c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, htop, Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs, hacc, hsp,
          Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hwords, hb0a, at, hq))
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hle hli hv0 Tuple{evx, _} hiw0 hb0:
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), True{}, hv0)
      +hacc : Li.Le(1n+Nv.Wds.length(acc_vs), top) = (%K.add.comm(Nv.Wds.length(acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+Nv.Wds.length(acc_vs), Nu.n32768()) = (%K.add.comm(Nv.Wds.length(acc_vs), 1n) : Li.Le(_, Nu.n32768()); hli)
      +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, Nv.Wds.length(acc_vs), f, r)
      +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(r), n),
        Own.need.ok.one(x, False{}, t, Ma.Op.jump_one{}, Cd.Ref.any{}, U32.from_nat(Nv.Wds.length(acc_vs)), f, r, n, nv, hbool, hvx, hiw0))
      %Ct.snoc.app(acc_vs, wx) :
        JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most)
      jump.put5.one(ru, jb, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, f, x, wx, t, r, c, m, pc, acc, Sp.Streams{gs, xs, qs}, most, hvs, hacc, hlim1, hsp, hsi, hwords,
        exp.need.of_code(ru, x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv,
          Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvx, hokx, evx,
          Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb0, at), hq)
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0)
      +hvy = K.and.l(Va.Exp.is_valid(y, nv), True{}, K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0))
      +hacc : Li.Le(2n+Nv.Wds.length(acc_vs), top) = (%K.add.comm(Nv.Wds.length(acc_vs), 2n) : Li.Le(_, top); hle)
      +hlim2 : Li.Le(2n+Nv.Wds.length(acc_vs), Nu.n32768()) = (%K.add.comm(Nv.Wds.length(acc_vs), 2n) : Li.Le(_, Nu.n32768()); hli)
      +u = Cd.Exp.next(x, False{}, t)
      +r2 = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), Nv.Wds.length(acc_vs), f, r)
      +r1 = Cd.Exp.need(y, False{}, u, r2)
      +sx = Own.need.ok.two(x, False{}, t, y, False{}, u, Ma.Op.jump_two{}, U32.from_nat(Nv.Wds.length(acc_vs)), f, r, n, nv, hbool, hvx, hvy, hiw0)
      +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sx)
      +hoky = K.p2.fst(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sx))
      +e2 : {List.append(&2, Nt.Wd, acc_vs, [wx, wy]) == Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy) : List<&2, Nt.Wd>} =
        Equal.trans(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy),
          Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), List.append(&2, Nt.Wd, acc_vs, [wx, wy]), Ct.app.snoc.cons(acc_vs, wx, [wy])),
          Equal.sym(List<&2, Nt.Wd>, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), Ct.snoc.app(Nt.Wds.snoc(acc_vs, wx), wy)))
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), e2) :
        JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most)
      jump.put5.two.step1(ru, jb, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, f, x, y, wx, wy, t, r, c, m, pc, acc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_t, ht_top, hacc, hlim2, hsp, hbool, hu, hvy, evy, hoky, hsi, hwords,
        exp.need.of_code(ru, x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv,
          Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvx, hokx, evx,
          Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb0, at), hq)
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +i = Nv.Wds.length(acc_vs)
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Va.Exp.is_valid(y, nv), Va.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Va.Exp.is_valid(y, nv), Va.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, Nv.Wds.length(wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {Nv.Wds.length(acc2) == 2n+i : Nat} =
        Equal.trans(Nat, Nv.Wds.length(acc2), 1n+Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          Ct.snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(Nv.Wds.length(acc2), 1n+Nv.Wds.length(wrest)), top) =
        (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+Nv.Wds.length(wrest)), top);
         Li.le([i, Nv.Wds.length(wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +hlim2 : Li.Le(Nat.add(Nv.Wds.length(acc2), 1n+Nv.Wds.length(wrest)), Nu.n32768()) =
        (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+Nv.Wds.length(wrest)), Nu.n32768());
         Li.le([i, Nv.Wds.length(wrest)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.k{Nu.n32768()}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nu.n32768()}, (hli, Unit{}), {==}))
      +r2 = Cd.Jump.put(Con{z, erest}, f, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, r2)), top, Own.out.top.args_two.ge(Ma.Op.arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r2), n),
        K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r2), n)),
          Own.need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      jump.put5.cons(ru, jb, How.jump{f, True{}}, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, f), x, y, z, erest, wx, wy, wz, wrest, r2, c, m, acc, Sp.Streams{gs, xs, qs}, most,
        args_two.dest5(ru, Own.ArgDest.alt{two}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => hsi1 => hwords1 => hb1 => at1 =>
          jump.put5(ru, jb, Con{z, erest}, Con{wz, wrest}, n, top, two, ws_m, gs_r, pg, vs, acc2, cs, bank, f, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Jump.put(Con{z, erest}, f, _, t, r)), top); htop2),
            hlen2, hlim2, hsp, hbool, hu, hvzr, hevr,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Own.InstrWordsOk(Ex.Out.xs(Cd.Jump.put(Con{z, erest}, f, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Jump.put(Con{z, erest}, f, _, t, r)), n, m1, pc1, kc1); hb1), at1, hq))
    case Nil{} Con{wa, wb} _ _ _ _ h0 _ _:
      Empty.absurd(JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget(Nil{}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, eb} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(JumpLast5(ru, jb, How.jump{f, False{}}, Ct.Exps.budget(Con{ea, eb}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, Nil{}} Con{wa, Con{wb, wc}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget(Con{ea, Nil{}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, Con{eb, ec}} Con{wa, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget(Con{ea, Con{eb, ec}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, Con{eb, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget(Con{ea, Con{eb, Nil{}}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, Con{eb, Con{ec, ed}}} Con{wa, Con{wb, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(JumpLast5(ru, jb, How.jump{f, True{}}, Ct.Exps.budget(Con{ea, Con{eb, Con{ec, ed}}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, Re.Number(n, f), c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)

def TrapOut5(+ru: Qr.Rule, +bound: Nat, -c: Md.Cfg, -qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, Nat, k =>
    K.P2(L.Le(k, bound), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, qs, most))>

def trap.out5.chain(+ru: Qr.Rule, +b1: Nat, +b2: Nat, +bt: Nat, +c: Md.Cfg, +k1: Nat, +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1),
  h2: TrapOut5(ru, b2, Sure.Steps(ru, k1, c, most), qs, most)) -> TrapOut5(ru, bt, c, qs, most):
  (+k2, (+hk2, hend)) = h2
  (Nat.add(k1, k2),
    (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
     Hsq.stop.after(ru, k1, k2, c, Oc.Outcome.no_result{}, qs, most, hend)))

def GotoMode.Out(+ru: Qr.Rule, +jb: Bool, +how: How, gm: Own.GotoMode, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -io: Sp.Streams, +most: U32) -> Data:
  match gm:
    case Own.GotoMode.ok{}: JumpLast5(ru, jb, how, bound, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, io, most)
    case Own.GotoMode.wrong{_}: TrapOut5(ru, bound, c, Sp.replies(io), most)

def goto_mode.chain(+ru: Qr.Rule, +jb: Bool, +how: How, gm: Own.GotoMode, +b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  h2: GotoMode.Out(ru, jb, how, gm, b2, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  GotoMode.Out(ru, jb, how, gm, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, io, most):
  match gm h2:
    case Own.GotoMode.ok{} h: jump.out5.chain(ru, jb, how, b1, b2, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, k1, m, m1, acc, io, most, hle, hk1, s3_1, h)
    case Own.GotoMode.wrong{_} h: trap.out5.chain(ru, b1, b2, bt, c, k1, Sp.replies(io), most, hle, hk1, h)

def goto_mode.args(+ru: Qr.Rule, +jb: Bool, +how: How, +gm: Own.GotoMode, +b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_mid: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt),
  h1: ArgsRes(ru, n, top, two, ws_m, gs_r, pg, vs, acc_mid, cs, bank, Fr.Alt(Fr.Depth(cs), top, bank), r2, b1, c, m, acc, io, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> Kq.Same3(m, m1) ->
    Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most) ->
    St.Words(acc_mid, n, m1, 0, Fr.Alt(Fr.Depth(cs), top, bank)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.InFrame(c1, m1, pc1, Fr.Depth(cs), top, bank, two, acc, io) ->
    GotoMode.Out(ru, jb, how, gm, b2, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c1, m1, acc, io, most)) ->
  GotoMode.Out(ru, jb, how, gm, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, io, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  goto_mode.chain(ru, jb, how, gm, b1, b2, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, k1, m, m1, acc, io, most, hle, hk1, s3_1,
    rec(Sure.Steps(ru, k1, c, most))(m1)(pc1)(kc1)(s3_1)(hsi1)(hwords1)(hb1)(at1))

def goto_mode.nil_fin(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, gm: Own.GotoMode, +g: Nt.Exp, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rg: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc1: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(g)), +s3_1: Kq.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hsi1: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hg1: Ctq.RefVal(ru, two, rg, n, place, gh, m1, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat1: F.At(m1, 3, place, Own.GotoMode.farity(gm, arity)),
  +hex: Own.GotoMode.Extra(gm, arity),
  hb1a: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, rg, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, Ex.Out.xs(r)}, n, m1, pc1, kc1),
  at1: Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, two, acc, io), +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  GotoMode.Out(ru, jb, How.goto{wg, False{}}, gm, Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, acc_vs, cs, bank, place, c, m, acc, io, most):
  match gm hat1 hex:
    case Own.GotoMode.ok{} hat1a _:
      jump.step5.fin(ru, jb, How.goto{wg, False{}}, Ex.Exp.budget(g), Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, place, c, k1, m, m1, acc, io, most,
        Li.le([Ex.Exp.budget(g)], [], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, Unit{}, {==}), hk1, s3_1, hsi1,
        goto.step5(ru, jb, wg, n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, acc_vs, cs, bank, rg, place, gh, arity, Ex.Out.xs(r),
          Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, htop, Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), hvs, hacc, hsp,
          hi1, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), hwords1, hg1, hat1a, hb1a, at1, rwg, hq))
    case Own.GotoMode.wrong{+fa} hat1a ne:
      trap.out5.chain(ru, Ex.Exp.budget(g), 3n, Nat.add(Ex.Exp.budget(g), 3n), c, k1, Sp.replies(io), most, K.le.refl(Nat.add(Ex.Exp.budget(g), 3n)), hk1,
        Ctq.goto.wrong.step(ru, n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, rg, place, gh, arity, fa, Ex.Out.xs(r),
          Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, htop, hsp, hi1, hg1, hat1a, ne, hb1a, at1))

def goto_mode.one_fin(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, gm: Own.GotoMode, +g: Nt.Exp, +y: Nt.Exp, +wy: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rg: Cd.Ref, +ry: Cd.Ref, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(g)), +hk2: L.Le(k2, Ex.Exp.budget(y)), +s3_12: Kq.Same3(m, m2),
  +htop: Li.Le(1n, top), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top), +hfi: {N.fits(Nu.n20(), Nv.Wds.length(acc_vs)) == True{} : Bool},
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hg_nc: Ct.NonCell(rg), +hy_nc: Ct.NonCell(ry),
  +hsi2: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most),
  +hi2: Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hg2: Ctq.RefVal(ru, two, rg, n, place, gh, m2, Fr.Fp(Fr.Depth(cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  hy2: Ctq.RefVal(ru, two, ry, n, yl, yh, m2, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat2: F.At(m2, 3, place, Own.GotoMode.farity(gm, arity)),
  +hex: Own.GotoMode.Extra(gm, arity),
  hb2a: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, rg, ry, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{arity}}, Ex.Out.xs(r)}, n, m2, pc2, kc2),
  at2: Sp.InFrame(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, pc2, Fr.Depth(cs), top, bank, two, acc, io), +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, io, most):
  match gm hat2 hex:
    case Own.GotoMode.ok{} hat2a _:
      +sp = Fr.Depth(cs)
      jump.step5.fin(ru, jb, How.goto{wg, True{}}, Nat.add(Ex.Exp.budget(g), Ex.Exp.budget(y)), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, Nat.add(k1, k2), m, m2, acc, io, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.k{3n}}}, Unit{}, {==}),
        Ct.le.add(k1, Ex.Exp.budget(g), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, hsi2,
        goto_one.step5(ru, jb, wg, n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, acc_vs, cs, bank, rg, ry, place, gh, arity, wy, Ex.Out.xs(r),
          Sure.Steps(ru, Nat.add(k1, k2), c, most), m2, pc2, kc2, acc, io, most,
          (Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), (hvs, hsp)), hacc, hfi, hg_nc, hy_nc, hi2, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), hwords2, hg2, (yl, (yh, (rwy, hy2))), hat2a, hb2a,
          (%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
            Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc, io); at2), rwg, hq))
    case Own.GotoMode.wrong{+fa} hat2a ne:
      +h23 = trap.out5.chain(ru, Ex.Exp.budget(y), 3n, Nat.add(Ex.Exp.budget(y), 3n), Sure.Steps(ru, k1, c, most), k2, Sp.replies(io), most, K.le.refl(Nat.add(Ex.Exp.budget(y), 3n)), hk2,
        Ctq.goto_one.wrong.step(ru, n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, rg, ry, Nv.Wds.length(acc_vs), place, gh, yl, yh, arity, fa, Ex.Out.xs(r),
          Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, pc2, kc2, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, htop, hsp, hfi, hg_nc, hy_nc, hi2, hg2, hy2, hat2a, ne, hb2a, at2))
      trap.out5.chain(ru, Ex.Exp.budget(g), Nat.add(Ex.Exp.budget(y), 3n), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), c, k1, Sp.replies(io), most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(y)], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{3n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.k{3n}}}, Unit{}, {==}), hk1, h23)

def goto.put.mode5.nil(+ru: Qr.Rule, +jb: Bool, +gm: Own.GotoMode, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +htop: Li.Le(1n, top), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(Nv.Wds.length(acc_vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, Own.GotoMode.farity(gm, arity)), +hex: Own.GotoMode.Extra(gm, arity),
  +hsi: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hn: Exq.NeedRes(ru, g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r),
    n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wg, Ex.Exp.budget(g), c, m, pc, acc, io, most), +hq: {jb == True{} : Bool}) ->
  GotoMode.Out(ru, jb, How.goto{wg, False{}}, gm, Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, acc_vs, cs, bank, place, c, m, acc, io, most):
  (+k1, (+m1, (+kc1, (+gl, (+gh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (+rwg0, (rmg, (rbg, (nag, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = Fr.Depth(cs)
  +rg = Cd.Exp.ref(g, False{}, t)
  +r1 = Cd.Last(Ma.Op.goto{}, rg, Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(g, False{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto{}, rg, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hwords1 = Own.words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc, sm1, hwords)
  +eg = elo(gl)(gh)(rwg0)
  +rwg : Re.Is(n, wg, place, gh) = (%eg : Re.Is(n, wg, _, gh); rwg0)
  +hg1 : Ctq.RefVal(ru, two, rg, n, place, gh, m1, Fr.Fp(sp, top, bank)) =
    (%eg : Ctq.RefVal(ru, two, rg, n, _, gh, m1, Fr.Fp(sp, top, bank));
     ref_val.of_match(ru, two, rg, n, top, sp, bank, gl, gh, m1, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1, hi1), Sp.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1, hi1), hsp, Own.ref_bound.mono(rg, Cd.Exp.next(g, False{}, t), top, hut, rbg), rmg, nag))
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{Own.GotoMode.farity(gm, arity)}, Kq.read(m, m1, place, s3_1), hat)
  goto_mode.nil_fin(ru, jb, wg, gm, g, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, rg, place, gh, arity, r, c, k1, m, m1, pc1, kc1, acc, io, most,
    hk1, s3_1, htop, hvs, hacc, hsp, hsi1, hi1, hwords1, hg1, hat1, hex, hb1a, at1, rwg, hq)

def goto.put.mode5.one.step2(+ru: Qr.Rule, +jb: Bool, +wg: Nt.Wd, +gm: Own.GotoMode, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +wy: Nt.Wd, +place: U32, +gh: U32, +arity: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(g)), +s3_1: Kq.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hlim: Li.Le(1n+Nv.Wds.length(acc_vs), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +rbg: Ex.RefBound(Cd.Exp.ref(g, False{}, t), Cd.Exp.next(g, False{}, t)),
  +nag: Ex.NotAny(Cd.Exp.ref(g, False{}, t)),
  +hg_nc: Ct.NonCell(Cd.Exp.ref(g, False{}, t)),
  rmg1: Exq.RefMatch(ru, Cd.Exp.ref(g, False{}, t), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), place, gh),
  hat1: F.At(m1, 3, place, Own.GotoMode.farity(gm, arity)), +hex: Own.GotoMode.Extra(gm, arity),
  +hsi1: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hn2: Exq.NeedRes(ru, y, False{}, Cd.Exp.next(g, False{}, t),
    Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), Nv.Wds.length(acc_vs), Cd.Word32.k{arity}, r),
    n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most), +rwg: Re.Is(n, wg, place, gh), +hq: {jb == True{} : Bool}) ->
  GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, io, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +sp = Fr.Depth(cs)
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  +ry = Cd.Exp.ref(y, False{}, u)
  +r2 = Cd.Last(Ma.Op.goto_one{}, rg, ry, Nv.Wds.length(acc_vs), Cd.Word32.k{arity}, r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, False{}, u, r2)), Cd.Out.count(r2))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto_one{}, rg, ry, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{arity}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords2 = Own.words.same_mem.alt(acc_vs, n, sp, top, bank, m1, m2, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, False{}, u), top, huv, hvt)
  +rmg2 = Exq.ref.match.keep_below(ru, rg, n, m1, m2, Fr.Fp(sp, top, bank), u, place, gh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbg, rmg1)
  +hr2 = Sp.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2)
  +hg2 = ref_val.of_match(ru, two, rg, n, top, sp, bank, place, gh, m2, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, Own.ref_bound.mono(rg, u, top, hu_top, rbg), rmg2, nag)
  +hy2 = ref_val.of_match(ru, two, ry, n, top, sp, bank, yl, yh, m2, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, Own.ref_bound.mono(ry, Cd.Exp.next(y, False{}, u), top, hvt, rby), rmy, nay)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m1, 3, place), Some{Own.GotoMode.farity(gm, arity)}, Kq.read(m1, m2, place, s3_2), hat1)
  +hfi = Own.fits20.of_limit(Nv.Wds.length(acc_vs), Li.le([Nv.Wds.length(acc_vs)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (hlim, Unit{}), {==}))
  goto_mode.one_fin(ru, jb, wg, gm, g, y, wy, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, rg, ry, place, gh, yl, yh, arity, r, c, k1, k2, m, m2, pc2, kc2, acc, io, most,
    hk1, hk2, Kq.trans(m2, m1, m, s3_2, s3_1),
    htop, hvs, hacc, hfi, hsp, hg_nc, Own.noncell.of_leaves(ry, hlvy), hsi2, hi2, hwords2, hg2, rwy, hy2, hat2, hex, hb2a, at2, rwg, hq)

def goto.put.mode5.one.step1(+ru: Qr.Rule, +jb: Bool, +gm: Own.GotoMode, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +wg: Nt.Wd, +wy: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hlim: Li.Le(1n+Nv.Wds.length(acc_vs), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hoky: Ex.ExpOk(Own.ScrubExp(y), n),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, Own.GotoMode.farity(gm, arity)), +hex: Own.GotoMode.Extra(gm, arity),
  +hsi: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hn1: Exq.NeedRes(ru, g, False{}, t,
    Cd.Exp.need(y, False{}, Cd.Exp.next(g, False{}, t),
      Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), Nv.Wds.length(acc_vs), Cd.Word32.k{arity}, r)),
    n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wg, Ex.Exp.budget(g), c, m, pc, acc, io, most), +hq: {jb == True{} : Bool}) ->
  GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, io, most):
  (+k1, (+m1, (+kc1, (+gl, (+gh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (+rwg0, (rmg1, (rbg, (nag, (hlvg, (+htu, (+hut, (+htr1, (hb1, at1)))))))))))))))))))) = hn1
  +sp = Fr.Depth(cs)
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  +r2 = Cd.Last(Ma.Op.goto_one{}, rg, Cd.Exp.ref(y, False{}, u), Nv.Wds.length(acc_vs), Cd.Word32.k{arity}, r)
  +r1 = Cd.Exp.need(y, False{}, u, r2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(g, False{}, t, r1)), Cd.Out.count(r1))
  +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
  +hvs_u = K.le.trans(Nv.Wds.length(vs), t, u, hvs_t, htu)
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = Own.words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  +eg = elo(gl)(gh)(rwg0)
  +rwg : Re.Is(n, wg, place, gh) = (%eg : Re.Is(n, wg, _, gh); rwg0)
  +rmg1p : Exq.RefMatch(ru, rg, n, m1, Fr.Fp(sp, top, bank), place, gh) = (%eg : Exq.RefMatch(ru, rg, n, m1, Fr.Fp(sp, top, bank), _, gh); rmg1)
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{Own.GotoMode.farity(gm, arity)}, Kq.read(m, m1, place, s3_1), hat)
  goto.put.mode5.one.step2(ru, jb, wg, gm, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, y, wy, place, gh, arity, t, r, c, k1, m, m1, pc1, acc, io, most,
    hk1, s3_1, htop, hvs, hacc, hlim, hsp, rbg, nag, Own.noncell.of_leaves(rg, hlvg), rmg1p, hat1, hex, hsi1, hwords1,
    exp.need.of_code(ru, y, False{}, u, r2, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wy, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, nv,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_u, hut, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1), rwg, hq)

def goto.put.mode5(+ru: Qr.Rule, +jb: Bool, +gm: Own.GotoMode, es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), top),
  +hlim: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvg: {Va.Exp.is_valid(g, nv) == True{} : Bool},
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +evg: {Ck.Exp.run(Qr.Rule.zo(ru), g, vs, ws_m, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +hev: ExpsEval(ru, es, ws, vs, ws_m, gs_r, pg),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, Own.GotoMode.farity(gm, arity)), +hex: Own.GotoMode.Extra(gm, arity),
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), n),
  +hsi: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io), +hq: {jb == True{} : Bool}) ->
  GotoMode.Out(ru, jb, How.goto{wg, How.any(ws)}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(es)), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, place, c, m, acc, io, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} hto hle _ _ _ hiw0 hb0:
      +hacc : Li.Le(Nv.Wds.length(acc_vs), top) = (%K.add.zero(Nv.Wds.length(acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
      +hokg = K.p2.fst(Ex.ExpOk(Own.ScrubExp(g), n), Own.InstrWordsOk(Ex.Out.xs(r), n),
        Own.need.ok.one(g, False{}, t, Ma.Op.goto{}, Cd.Ref.any{}, 0, Cd.Word32.k{arity}, r, n, nv, hbool, hvg, hiw0))
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        GotoMode.Out(ru, jb, How.goto{wg, False{}}, gm, Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, io, most)
      goto.put.mode5.nil(ru, jb, gm, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, wg, place, arity, t, r, c, m, pc, acc, io, most,
        htop, hvs, hacc, hsp, elo, hat, hex, hsi, hwords,
        exp.need.of_code(ru, g, False{}, t, r1, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wg, c, m, pc, kc, acc, io, most, nv,
          Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvg, hokg, evg,
          Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb0, at), hq)
    case Con{+y, Nil{}} Con{+wy, Nil{}} hto hle hli hv0 Tuple{evy, _} hiw0 hb0:
      +hvy = K.and.l(Va.Exp.is_valid(y, nv), True{}, hv0)
      +hacc : Li.Le(1n+Nv.Wds.length(acc_vs), top) = (%K.add.comm(Nv.Wds.length(acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+Nv.Wds.length(acc_vs), Nu.n32768()) = (%K.add.comm(Nv.Wds.length(acc_vs), 1n) : Li.Le(_, Nu.n32768()); hli)
      +u = Cd.Exp.next(g, False{}, t)
      +r2 = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), Nv.Wds.length(acc_vs), Cd.Word32.k{arity}, r)
      +r1 = Cd.Exp.need(y, False{}, u, r2)
      +sg = Own.need.ok.two(g, False{}, t, y, False{}, u, Ma.Op.goto_one{}, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{arity}, r, n, nv, hbool, hvg, hvy, hiw0)
      +hokg = K.p2.fst(Ex.ExpOk(Own.ScrubExp(g), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sg)
      +hoky = K.p2.fst(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(Own.ScrubExp(g), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sg))
      %Ct.snoc.app(acc_vs, wy) :
        GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, io, most)
      goto.put.mode5.one.step1(ru, jb, gm, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, y, wg, wy, place, arity, t, r, c, m, pc, acc, io, most, nv,
        htop, hvs_t, ht_top, hacc, hlim1, hsp, hbool, hu, hvy, evy, hoky, elo, hat, hex, hsi, hwords,
        exp.need.of_code(ru, g, False{}, t, r1, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wg, c, m, pc, kc, acc, io, most, nv,
          Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvg, hokg, evg,
          Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb0, at), hq)
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +i = Nv.Wds.length(acc_vs)
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0)
      +hvy_all = K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0)
      +hacc = Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle, Unit{}), {==})
      +acc1 = Nt.Wds.snoc(acc_vs, wx)
      +elen1 = Ct.snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(Nv.Wds.length(acc1), 1n), top) =
        (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.v{1n}, (hle, Unit{}), {==}))
      +hlim1 : Li.Le(Nat.add(Nv.Wds.length(acc1), 1n), Nu.n32768()) =
        (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), Nu.n32768());
         Li.le([i], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{Nu.n32768()}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.k{Nu.n32768()}, (hli, Unit{}), {==}))
      +r2 = Cd.Goto.put([y], g, Cd.Word32.k{arity}, 1n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.one(Ma.Op.arg{}, x, i, t, r2)), top, Own.out.top.args_one.ge(Ma.Op.arg{}, x, i, t, r2), hto)
      +hiw2 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(r2), n),
        Own.need.ok.one(x, True{}, t, Ma.Op.arg{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hiw0))
      %Ct.app.snoc.cons(acc_vs, wx, [wy]) : GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([x, y])), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, io, most)
      goto_mode.args(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(x), 2n), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([x, y])),
        n, top, two, ws_m, gs_r, pg, vs, acc1, List.append(&2, Nt.Wd, acc1, [wy]), cs, bank, place, r2, c, m, acc, io, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(x), Ct.Exps.budget([y])], [],
          Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}},
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.v{2n}}}, Unit{}, {==}),
        args_one.dest5(ru, Own.ArgDest.alt{two}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, io, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, evx, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => s3_1 => hsi1 => hwords1 => hb1 => at1 =>
          goto.put.mode5(ru, jb, gm, [y], [wy], n, top, two, ws_m, gs_r, pg, vs, acc1, cs, bank, g, wg, place, arity, t, r, c1, m1, pc1, kc1, acc, io, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Li.Le(Ex.Out.top(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), top); htop2),
            hlen1, hlim1, hsp, hbool, hu, hvg, hvy_all, evg, (evy, Unit{}), elo,
            Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{Own.GotoMode.farity(gm, arity)}, Kq.read(m, m1, place, s3_1), hat), hex,
            (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Own.InstrWordsOk(Ex.Out.xs(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Bl.Block(Ex.Out.xs(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), at1, hq))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +i = Nv.Wds.length(acc_vs)
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Va.Exp.is_valid(y, nv), Va.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Va.Exp.is_valid(y, nv), Va.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, Nv.Wds.length(wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {Nv.Wds.length(acc2) == 2n+i : Nat} =
        Equal.trans(Nat, Nv.Wds.length(acc2), 1n+Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          Ct.snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(Nv.Wds.length(acc2), 1n+Nv.Wds.length(wrest)), top) =
        (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+Nv.Wds.length(wrest)), top);
         Li.le([i, Nv.Wds.length(wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +hlim2 : Li.Le(Nat.add(Nv.Wds.length(acc2), 1n+Nv.Wds.length(wrest)), Nu.n32768()) =
        (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+Nv.Wds.length(wrest)), Nu.n32768());
         Li.le([i, Nv.Wds.length(wrest)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.k{Nu.n32768()}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nu.n32768()}, (hli, Unit{}), {==}))
      +r2 = Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, r2)), top, Own.out.top.args_two.ge(Ma.Op.arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r2), n),
        K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r2), n)),
          Own.need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      +evs : {List.append(&2, Nt.Wd, acc2, Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
        Equal.trans(List<&2, Nt.Wd>,
          List.append(&2, Nt.Wd, acc2, Con{wz, wrest}),
          List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
          List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
          Ct.app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
          Ct.app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
      %evs : GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}})), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, io, most)
      goto_mode.args(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{z, erest})), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}})),
        n, top, two, ws_m, gs_r, pg, vs, acc2, List.append(&2, Nt.Wd, acc2, Con{wz, wrest}), cs, bank, place, r2, c, m, acc, io, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [],
          Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{2n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{3n}}},
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{2n}, Li.E.k{2n}}, Li.E.v{3n}}}}, Unit{}, {==}),
        args_two.dest5(ru, Own.ArgDest.alt{two}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, io, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => s3_1 => hsi1 => hwords1 => hb1 => at1 =>
          goto.put.mode5(ru, jb, gm, Con{z, erest}, Con{wz, wrest}, n, top, two, ws_m, gs_r, pg, vs, acc2, cs, bank, g, wg, place, arity, t, r, c1, m1, pc1, kc1, acc, io, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), top); htop2),
            hlen2, hlim2, hsp, hbool, hu, hvg, hvzr, evg, hevr, elo,
            Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{Own.GotoMode.farity(gm, arity)}, Kq.read(m, m1, place, s3_1), hat), hex,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Own.InstrWordsOk(Ex.Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), at1, hq))
    case Nil{} Con{wa, wb} _ _ _ _ h0 _ _:
      Empty.absurd(GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Nil{})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, place, c, m, acc, io, most), h0)
    case Con{ea, eb} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(GotoMode.Out(ru, jb, How.goto{wg, False{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, eb})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, place, c, m, acc, io, most), h0)
    case Con{ea, Nil{}} Con{wa, Con{wb, wc}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, Nil{}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, place, c, m, acc, io, most), h0)
    case Con{ea, Con{eb, ec}} Con{wa, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, Con{eb, ec}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, place, c, m, acc, io, most), h0)
    case Con{ea, Con{eb, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, Con{eb, Nil{}}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, place, c, m, acc, io, most), h0)
    case Con{ea, Con{eb, Con{ec, ed}}} Con{wa, Con{wb, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(GotoMode.Out(ru, jb, How.goto{wg, True{}}, gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, Con{eb, Con{ec, ed}}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, place, c, m, acc, io, most), h0)

def goto.put.ok5(+ru: Qr.Rule, +jb: Bool, es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), top),
  +hlim: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvg: {Va.Exp.is_valid(g, nv) == True{} : Bool},
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +evg: {Ck.Exp.run(Qr.Rule.zo(ru), g, vs, ws_m, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +hev: ExpsEval(ru, es, ws, vs, ws_m, gs_r, pg),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, arity),
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), n),
  +hsi: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs), +hq: {jb == True{} : Bool}) ->
  JumpLast5(ru, jb, How.goto{wg, How.any(ws)}, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(es)), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, place, c, m, acc, Sp.Streams{gs, xs, qs}, most):
  goto.put.mode5(ru, jb, Own.GotoMode.ok{}, es, ws, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, wg, place, arity, t, r, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv,
    htop, hvs_t, ht_top, htop_o, hlen, hlim, hsp, hbool, hu, hvg, hv, evg, hev, elo, hat, Unit{}, hiw, hsi, hwords, hb, at, hq)

def goto.put.wrong5(+ru: Qr.Rule, +jb: Bool, es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), top),
  +hlim: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), Nu.n32768()),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvg: {Va.Exp.is_valid(g, nv) == True{} : Bool},
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +evg: {Ck.Exp.run(Qr.Rule.zo(ru), g, vs, ws_m, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +hev: ExpsEval(ru, es, ws, vs, ws_m, gs_r, pg),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, f_arity), +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), n),
  +hsi: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(Fr.Depth(cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Nv.Wds.length(acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs), +hq: {jb == True{} : Bool}) ->
  TrapOut5(ru, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(es)), c, qs, most):
  goto.put.mode5(ru, jb, Own.GotoMode.wrong{f_arity}, es, ws, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, wg, place, arity, t, r, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv,
    htop, hvs_t, ht_top, htop_o, hlen, hlim, hsp, hbool, hu, hvg, hv, evg, hev, elo, hat, ne, hiw, hsi, hwords, hb, at, hq)

def CallOut5(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +r: Cd.Out, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -io: Sp.Streams, +most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc_call => Sigma<&2, &2, U32, kc_after =>
    K.P2(L.Le(1n, k),
      K.P2(L.Le(k, bound),
        K.P2(Kq.Same3(m, m2),
          K.P2(F.At(m2, 3, U32.add(pc_call, 3), U32.from_nat(d)),
            K.P2(Bl.Block(Ex.Out.xs(r), n, m2, U32.add(pc_call, 4), kc_after),
              K.P2(Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), ws_out, Con{Fr.Saved{pc_call, bank, vs}, cs}, False{}, m2, most),
                Sp.At(Sure.Steps(ru, k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, io)))))))>>>>

def call.out5.chain(+ru: Qr.Rule, +b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, +d: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  h2: CallOut5(ru, b2, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, place, d, r, Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  CallOut5(ru, bt, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, place, d, r, c, m, acc, io, most):
  (+k2, (+m2, (+pc_call, (+kc_after, (+hge2, (+hk2, (+s3_2, (hdat, (hbr, (hsi2, at2)))))))))) = h2
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (pc_call, (kc_after,
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge2, Unit{}), {==}),
     (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
      (Kq.trans(m2, m1, m, s3_2, s3_1),
       (hdat, (hbr, (hsi2,
        %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
          Sp.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, io);
        at2))))))))))

def call.step5.fin(+ru: Qr.Rule, +b1: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc2: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hle: L.Le(Nat.add(b1, 2n), bt), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc1, 4), kc2),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k2),
      K.P2(L.Le(k2, 2n),
        K.P2(Kq.Same3(m1, m2),
          K.P2(Ct.Same125(m1, m2),
            K.P2(F.At(m2, 3, U32.add(pc1, 3), U32.from_nat(d)),
              K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, ws_out, Con{Fr.Saved{pc1, bank, vs}, cs}, False{}, m2),
                Sp.At(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+Fr.Depth(cs), top, False{})), U32.from_nat(Fr.Alt(1n+Fr.Depth(cs), top, False{})), U32.from_nat(1n+Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, io)))))))>>) ->
  CallOut5(ru, bt, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, place, d, r, c, m, acc, io, most):
  (+k2, (+m2, (+hge2, (+hk2, (+s3_2, (+s125_2, (hdat2, (hi2, at2)))))))) = hs
  +two = U32.from_nat(Nat.double(top))
  call.out5.chain(ru, b1, 2n, bt, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, place, d, r, c, k1, m, m1, acc, io, most, hle, hk1, s3_1,
    (k2, (m2, (pc1, (kc2, (hge2, (hk2, (s3_2, (hdat2, (Kq.block(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 4), kc2, s3_2, hbr1),
      (Own.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, ws_out, cs, Con{Fr.Saved{pc1, bank, vs}, cs}, bank, False{}, m1, m2, most, s125_2, hi2, hsi1), at2)))))))))))

def call.put5.one(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hacc: Li.Le(1n+Nv.Wds.length(acc_vs), top),
  +hlim: Li.Le(1n+Nv.Wds.length(acc_vs), Nu.n32768()),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+Fr.Depth(cs), top)),
  hn: Exq.NeedRes(ru, x, False{}, t, Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, Nv.Wds.length(acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, io, most)) ->
  CallOut5(ru, Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, wl), d, r, c, m, acc, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (hlvx, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  +rx = Cd.Exp.ref(x, False{}, t)
  +r1 = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, rx, Cd.Ref.const{wl, wh}, Nv.Wds.length(acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.call_one{}, rx, Cd.Ref.const{wl, wh}, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{U32.from_nat(d)}}
  +e1 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(r1), Ex.Out.xs(Cd.Out.ins(r, ins0)), Con{ins0, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Out.ins(r, ins0), d), Ex.out.xs.ins(r, ins0))
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%e1 : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Nv.Wds.length(acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = Own.words.same_mem.next(acc_vs, n, sp, top, bank, m, m1, hsp, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(ru, two, rx, n, top, sp, bank, wx, xl, xh, m1, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1, hi1), Sp.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1, hi1), hsp1, Own.ref_bound.mono(rx, Cd.Exp.next(x, False{}, t), top, hut, rbx), rwx, rmx, nax)
  +hfi = Own.fits20.of_limit(Nv.Wds.length(acc_vs), Li.le([Nv.Wds.length(acc_vs)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (hlim, Unit{}), {==}))
  +hbr1 = Own.block.tail(Ma.Op.call_one{}, rx, Cd.Ref.const{wl, wh}, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{U32.from_nat(d)}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Cd.Ref.mode(rx, U32.sub(kc1, pc1)), Cd.Ref.mode(Cd.Ref.const{wl, wh}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Cd.Ref.mode(rx, U32.sub(kc1, pc1)))))))
  call.step5.fin(ru, Ex.Exp.budget(x), Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, wl), d, r, c, k1, m, m1, pc1, kc2, acc, io, most,
    Li.le([Ex.Exp.budget(x)], [], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}}, Unit{}, {==}), hk1, s3_1, hsi1, hbr1,
    call_one.step5(ru, n, top, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, acc_vs, cs, bank, h1, rx, Cd.Ref.const{wl, wh}, Re.Number(n, wl), Re.Hi.of(n, wl, wh), d, wx, Ex.Out.xs(r),
      Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs, hacc, hsp, hfi, Own.noncell.of_leaves(rx, hlvx), Unit{}, hi1, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), hwords1, hx1, ({==}, {==}), hb1a, at1))

def call.put5.two(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  h1: ArgsRes(ru, n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Fr.Base(1n+Fr.Depth(cs), top), r2, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, io, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most) ->
    St.Words(Nt.Wds.snoc(acc_vs, wx), n, m1, 0, Fr.Base(1n+Fr.Depth(cs), top)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.InFrame(c1, m1, pc1, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), acc, io) ->
    CallOut5(ru, Ct.Exps.budget([y]), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), cs, bank, place, d, r, c1, m1, acc, io, most)) ->
  CallOut5(ru, Ct.Exps.budget([x, y]), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), cs, bank, place, d, r, c, m, acc, io, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  %Ct.app.snoc.cons(acc_vs, wx, [wy]) : CallOut5(ru, Ct.Exps.budget([x, y]), n, top, ws_m, gs_r, pg, vs, _, cs, bank, place, d, r, c, m, acc, io, most)
  call.out5.chain(ru, Nat.add(Ex.Exp.budget(x), 2n), Ct.Exps.budget([y]), Ct.Exps.budget([x, y]),
    n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), cs, bank, place, d, r, c, k1, m, m1, acc, io, most,
    K.le.refl(Ct.Exps.budget([x, y])), hk1, s3_1, rec(Sure.Steps(ru, k1, c, most))(m1)(pc1)(kc1)(hsi1)(hwords1)(hb1)(at1))

def call.put5.cons(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +erest: List<&2, Nt.Exp>,
  +wx: Nt.Wd, +wy: Nt.Wd, +wz: Nt.Wd, +wrest: List<&2, Nt.Wd>, +r: Cd.Out, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  h1: ArgsRes(ru, n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Fr.Base(1n+Fr.Depth(cs), top), r2, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, io, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most) ->
    St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Base(1n+Fr.Depth(cs), top)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Sp.InFrame(c1, m1, pc1, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), acc, io) ->
    CallOut5(ru, Ct.Exps.budget(Con{z, erest}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, d, r, c1, m1, acc, io, most)) ->
  CallOut5(ru, Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}), cs, bank, place, d, r, c, m, acc, io, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  +evs : {List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
    Equal.trans(List<&2, Nt.Wd>,
      List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}),
      List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
      List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
      Ct.app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
      Ct.app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
  %evs : CallOut5(ru, Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, ws_m, gs_r, pg, vs, _, cs, bank, place, d, r, c, m, acc, io, most)
  call.out5.chain(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), Ct.Exps.budget(Con{z, erest}), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}),
    n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, d, r, c, k1, m, m1, acc, io, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [],
      Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Li.E.v{2n}},
      Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.v{2n}}}, Unit{}, {==}),
    hk1, s3_1, rec(Sure.Steps(ru, k1, c, most))(m1)(pc1)(kc1)(hsi1)(hwords1)(hb1)(at1))

def call.put5(+ru: Qr.Rule, es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +h1: Li.Le(1n, Fr.Depth(cs)),
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, Nv.Wds.length(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), top),
  +hlim: Li.Le(Nat.add(Nv.Wds.length(acc_vs), Nv.Wds.length(ws)), Nu.n32768()),
  +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +hev: ExpsEval(ru, es, ws, vs, ws_m, gs_r, pg),
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, Nv.Wds.length(acc_vs), t, r)), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+Fr.Depth(cs), top)),
  hb: Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, Nv.Wds.length(acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallOut5(ru, Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} _ hle _ _ _ _ hb0:
      +two = U32.from_nat(Nat.double(top))
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, Cd.Ref.const{wl, wh}, 0, Cd.Word32.k{U32.from_nat(d)}}
      +e0 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(Cd.Out.uses(Cd.Out.ins(r, ins0), d)), Ex.Out.xs(Cd.Out.ins(r, ins0)), Con{ins0, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Out.ins(r, ins0), d), Ex.out.xs.ins(r, ins0))
      +hb0a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m, pc, kc) = (%e0 : Bl.Block(_, n, m, pc, kc); hb0)
      +hacc : Li.Le(Nv.Wds.length(acc_vs), top) = (%K.add.zero(Nv.Wds.length(acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        CallOut5(ru, 3n, n, top, ws_m, gs_r, pg, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most)
      +hbr0 = Own.block.tail(Ma.Op.call{}, Cd.Ref.any{}, Cd.Ref.const{wl, wh}, 0, Cd.Word32.k{U32.from_nat(d)}, Ex.Out.xs(r), n, m, pc, kc, hb0a)
      +kc_after = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.const{wl, wh}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)))))))
      call.step5.fin(ru, 0n, 3n, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, wl), d, r, c, 0n, m, m, pc, kc_after, acc, Sp.Streams{gs, xs, qs}, most, {==}, {==}, Kq.refl(m), hsi, hbr0,
        call.step5(ru, n, top, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, acc_vs, cs, bank, h1, Cd.Ref.const{wl, wh}, Re.Number(n, wl), Re.Hi.of(n, wl, wh), d, Ex.Out.xs(r),
          c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, htop, Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs, hacc, hsp, Unit{},
          Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hwords, ({==}, {==}), hb0a, at))
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hle hli hv0 Tuple{evx, _} hiw0 hb0:
      +two = U32.from_nat(Nat.double(top))
      +hsp1 = Li.le([Fr.Depth(cs)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), True{}, hv0)
      +hacc : Li.Le(1n+Nv.Wds.length(acc_vs), top) = (%K.add.comm(Nv.Wds.length(acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+Nv.Wds.length(acc_vs), Nu.n32768()) = (%K.add.comm(Nv.Wds.length(acc_vs), 1n) : Li.Le(_, Nu.n32768()); hli)
      +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, Nv.Wds.length(acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d)
      +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(r), n),
        Own.need.ok.one.uses(x, False{}, t, Ma.Op.call_one{}, Cd.Ref.const{wl, wh}, U32.from_nat(Nv.Wds.length(acc_vs)), Cd.Word32.k{U32.from_nat(d)}, d, r, n, nv, hbool, hvx, hiw0))
      %Ct.snoc.app(acc_vs, wx) :
        CallOut5(ru, Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most)
      call.put5.one(ru, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, h1, wl, wh, d, x, wx, t, r, c, m, pc, acc, Sp.Streams{gs, xs, qs}, most, hvs, hacc, hlim1, hsp, hsi, hwords,
        exp.need.of_code(ru, x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv,
          Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp1, hbool, hu, hvx, hokx, evx,
          Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +i = Nv.Wds.length(acc_vs)
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0)
      +hvy_all = K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0)
      +hacc = Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle, Unit{}), {==})
      +acc1 = Nt.Wds.snoc(acc_vs, wx)
      +elen1 = Ct.snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(Nv.Wds.length(acc1), 1n), top) =
        (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.v{1n}, (hle, Unit{}), {==}))
      +hlim1 : Li.Le(Nat.add(Nv.Wds.length(acc1), 1n), Nu.n32768()) =
        (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), Nu.n32768());
         Li.le([i], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{Nu.n32768()}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.k{Nu.n32768()}, (hli, Unit{}), {==}))
      +r2 = Cd.Call.put([y], Cd.Ref.const{wl, wh}, d, 1n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, r2)), top, Own.out.top.args_one.ge(Ma.Op.call_arg{}, x, i, t, r2), hto)
      +hiw2 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(r2), n),
        Own.need.ok.one(x, True{}, t, Ma.Op.call_arg{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hiw0))
      call.put5.two(ru, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, wl), d, x, y, wx, wy, r, r2, c, m, acc, Sp.Streams{gs, xs, qs}, most,
        args_one.dest5(ru, Own.ArgDest.next{}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, evx, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => hsi1 => hwords1 => hb1 => at1 =>
          call.put5(ru, [y], [wy], n, top, ws_m, gs_r, pg, vs, acc1, cs, bank, h1, wl, wh, d, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Li.Le(Ex.Out.top(Cd.Call.put([y], Cd.Ref.const{wl, wh}, d, _, t, r)), top); htop2),
            hlen1, hlim1, hsp, hbool, hu, hvy_all, (evy, Unit{}),
            (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Own.InstrWordsOk(Ex.Out.xs(Cd.Call.put([y], Cd.Ref.const{wl, wh}, d, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, Nv.Wds.length(acc1), 1n+i, elen1) : Bl.Block(Ex.Out.xs(Cd.Call.put([y], Cd.Ref.const{wl, wh}, d, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +i = Nv.Wds.length(acc_vs)
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Va.Exp.is_valid(y, nv), Va.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Va.Exp.is_valid(y, nv), Va.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, Nv.Wds.length(wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {Nv.Wds.length(acc2) == 2n+i : Nat} =
        Equal.trans(Nat, Nv.Wds.length(acc2), 1n+Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          Ct.snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, Nv.Wds.length(Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(Nv.Wds.length(acc2), 1n+Nv.Wds.length(wrest)), top) =
        (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+Nv.Wds.length(wrest)), top);
         Li.le([i, Nv.Wds.length(wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +hlim2 : Li.Le(Nat.add(Nv.Wds.length(acc2), 1n+Nv.Wds.length(wrest)), Nu.n32768()) =
        (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+Nv.Wds.length(wrest)), Nu.n32768());
         Li.le([i, Nv.Wds.length(wrest)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.k{Nu.n32768()}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nu.n32768()}, (hli, Unit{}), {==}))
      +r2 = Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, r2)), top, Own.out.top.args_two.ge(Ma.Op.call_arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r2), n),
        K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r2), n)),
          Own.need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.call_arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      call.put5.cons(ru, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, wl), d, x, y, z, erest, wx, wy, wz, wrest, r, r2, c, m, acc, Sp.Streams{gs, xs, qs}, most,
        args_two.dest5(ru, Own.ArgDest.next{}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => hsi1 => hwords1 => hb1 => at1 =>
          call.put5(ru, Con{z, erest}, Con{wz, wrest}, n, top, ws_m, gs_r, pg, vs, acc2, cs, bank, h1, wl, wh, d, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, _, t, r)), top); htop2),
            hlen2, hlim2, hsp, hbool, hu, hvzr, hevr,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Own.InstrWordsOk(Ex.Out.xs(Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, Nv.Wds.length(acc2), 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Nil{} Con{wa, wb} _ _ _ _ h0 _ _:
      Empty.absurd(CallOut5(ru, Ct.Exps.budget(Nil{}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, eb} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(CallOut5(ru, Ct.Exps.budget(Con{ea, eb}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, Nil{}} Con{wa, Con{wb, wc}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(CallOut5(ru, Ct.Exps.budget(Con{ea, Nil{}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, Con{eb, ec}} Con{wa, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(CallOut5(ru, Ct.Exps.budget(Con{ea, Con{eb, ec}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, Con{eb, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(CallOut5(ru, Ct.Exps.budget(Con{ea, Con{eb, Nil{}}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)
    case Con{ea, Con{eb, Con{ec, ed}}} Con{wa, Con{wb, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(CallOut5(ru, Ct.Exps.budget(Con{ea, Con{eb, Con{ec, ed}}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, Sp.Streams{gs, xs, qs}, most), h0)

def RetOut5(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs2_out: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank2: Bool, +pc2: U32,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, +most: U32) -> Data:
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, bound),
      K.P2(Kq.Same3(m, m2),
        K.P2(Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs2_out, rest_cs, bank2, m2, most),
          Sp.At(Sure.Steps(ru, k, c, most), m2, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, io))))>>

def ret.step5.fin(+ru: Qr.Rule, +b1: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +we: Nt.Wd, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n),
      K.P2(Kq.Same3(m1, m2),
        K.P2(Ct.Same125(m1, m2),
          K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, Nt.Wds.snoc(vs2, we), rest_cs, bank2, m2),
            Sp.At(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, U32.add(pc2, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, rest_cs), top, bank2)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, rest_cs), top, bank2)), U32.from_nat(List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, io)))))>>) ->
  RetOut5(ru, Nat.add(b1, 2n), n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, we), rest_cs, bank2, pc2, c, m, acc, io, most):
  (+k2, (+m2, (+hk2, (+s3_2, (+s125_2, (hi2, at2)))))) = hs
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2,
    (Ct.le.add(k1, b1, k2, 2n, hk1, hk2),
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, Nt.Wds.snoc(vs2, we), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, rest_cs, bank, bank2, m1, m2, most, s125_2, hi2, hsi1),
       %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
         Sp.At(_, m2, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, io);
       at2)))))

def ret.code5.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +we: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hvs2: Li.Le(1n+Nv.Wds.length(vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), Nu.n16()),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(Nv.Wds.length(vs2))),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  hn: Exq.NeedRes(ru, e, True{}, t, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, we, Ex.Exp.budget(e), c, m, pc, acc, io, most)) ->
  RetOut5(ru, Nat.add(Ex.Exp.budget(e), 2n), n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, we), rest_cs, bank2, pc2, c, m, acc, io, most):
  (+k1, (+m1, (+kc1, (+el, (+eh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwe, (rme, (rbe, (nae, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +re = Cd.Exp.ref(e, True{}, t)
  +r1 = Cd.Put(Ma.Op.return{}, re, Cd.Ref.any{}, 0n, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, True{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, m1, most, sm1, hi1, hsi)
  +he1 = ref_holds.of_match(ru, two, re, n, top, sp, bank, we, el, eh, m1, Sp.inv.r4(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, hi1), Sp.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, hi1), hsp, Own.ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rbe), rwe, rme, nae)
  +hdat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{U32.from_nat(Nv.Wds.length(vs2))}, Kq.read(m, m1, U32.add(pc2, 3), s3_1), hdat)
  ret.step5.fin(ru, Ex.Exp.budget(e), n, top, ws_m, gs_r, pg, vs, pc2, bank2, vs2, we, rest_cs, bank, c, k1, m, m1, acc, io, most, hk1, s3_1, hsi1,
    return.step5(ru, n, top, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, pc2, bank2, vs2, rest_cs, bank, re, Cd.Word32.k{0}, we, Ex.Out.xs(r),
      Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most, hsi), hvs, hvs2, hsp,
      hi1, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most, hsi1), he1, hdat1, hb1a, at1))

def ret.code5(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +we: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(Nv.Wds.length(vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.ret{e}, t, r)), top),
  +hvs2: Li.Le(1n+Nv.Wds.length(vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws_m, gs_r, pg) == Some{we} : Maybe<&2, Nt.Wd>},
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(Nv.Wds.length(vs2))),
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, t, r)), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetOut5(ru, Nat.add(Ex.Exp.budget(e), 2n), n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, we), rest_cs, bank2, pc2, c, m, acc, Sp.Streams{gs, xs, qs}, most):
  +two = U32.from_nat(Nat.double(top))
  +r1 = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r)
  +hvs = K.le.trans(Nv.Wds.length(vs), t, top, hvs_t, ht_top)
  +hoke = K.p2.fst(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n),
    Own.need.ok.one(e, True{}, t, Ma.Op.return{}, Cd.Ref.any{}, 0, Cd.Word32.k{0}, r, n, nv, hbool, hv, hiw))
  ret.code5.step(ru, n, top, ws_m, gs_r, pg, vs, pc2, bank2, vs2, rest_cs, bank, e, we, t, r, c, m, pc, acc, Sp.Streams{gs, xs, qs}, most, hvs, hvs2, hsp, hdat, hsi,
    exp.need.of_code(ru, e, True{}, t, r1, n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, we, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most, hsi), hvs_t, ht_top, htop_o, hsp, hbool, hu, hv, hoke, ev,
      Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most, hsi), hb, at))

def Mc5.step(+ru: Qr.Rule, ev: Own.Env5, +mc: Own.Mc5, k: Nat, m1: Mm.Buffers) -> Own.Mc5:
  Own.Mc5{Sure.Steps(ru, k, Own.Mc5.c(mc), Own.Env5.most(ev)), m1, Own.Mc5.acc(mc), Own.Mc5.gs(mc)}

def Step5(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +ws2: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg2: Nat,
  +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +r: Cd.Out,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -io: Sp.Streams, +most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, bound),
      K.P2(Kq.Same3(m, m2),
        K.P2(Bl.Block(Ex.Out.xs(r), n, m2, pc2, kc2),
          K.P2(Ic.StateInv(n, top, two, ws2, gs_r2, pg2, Md.Max(most), vs2, cs, bank, m2, most),
            Sp.InFrame(Sure.Steps(ru, k, c, most), m2, pc2, sp, top, bank, two, acc, io)))))>>>>

def Step5E(+ru: Qr.Rule, bound: Nat, +ev: Own.Env5, +fr2: Own.Fr5, r: Cd.Out, +mc: Own.Mc5) -> Data:
  Step5(ru, bound, Own.Env5.n(ev), Own.Env5.top(ev), Own.Fr5.ws(fr2), Own.Fr5.gs_r(fr2), Own.Fr5.pg(fr2),
    Own.Fr5.vs(fr2), Own.Fr5.cs(fr2), Own.Fr5.bank(fr2), r, Own.Mc5.c(mc), Own.Mc5.m(mc), Own.Mc5.acc(mc),
    Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev))

def at5.steps_add(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5, +k1: Nat, +k2: Nat, +m2: Mm.Buffers, +pc: U32,
  at: Own.At5(ev, fr, Mc5.step(ru, ev, Mc5.step(ru, ev, mc, k1, m2), k2, m2), pc)) ->
  Own.At5(ev, fr, Mc5.step(ru, ev, mc, Nat.add(k1, k2), m2), pc):
  %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), Own.Mc5.c(mc), Own.Env5.most(ev)),
    Sure.Steps(ru, k2, Sure.Steps(ru, k1, Own.Mc5.c(mc), Own.Env5.most(ev)), Own.Env5.most(ev)),
    Hsq.steps.add(ru, k1, k2, Own.Mc5.c(mc), Own.Env5.most(ev))) :
    Own.At5(ev, fr, Own.Mc5{_, m2, Own.Mc5.acc(mc), Own.Mc5.gs(mc)}, pc)
  at

def with.need5.of(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +w: Nt.Wd, +pc: U32, -R: Type,
  hvs_t: Li.Le(Nv.Wds.length(Own.Fr5.vs(fr)), t),
  +hsi: Own.SI5(ev, fr, Own.Mc5.m(mc)),
  ne: Exq.NeedRes(ru, e, ok, t, r, Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr),
    w, Ex.Exp.budget(e), Own.Mc5.c(mc), Own.Mc5.m(mc), pc, Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 -> @+xl: U32 -> @+xh: U32 ->
    L.Le(k1, Ex.Exp.budget(e)) -> Kq.Same3(Own.Mc5.m(mc), m1) -> Ex.SameMem(Own.Fr5.sp(fr), Own.Env5.top(ev), Own.Fr5.bank(fr), Own.Mc5.m(mc), m1) ->
    Ex.SameRegs(Own.Mc5.m(mc), m1) -> Ex.KeepBelow(t, Own.Mc5.m(mc), m1, Own.Fr5.fp(ev, fr)) ->
    Own.SI5(ev, fr, m1) -> Re.Is(Own.Env5.n(ev), w, xl, xh) ->
    Exq.RefMatch(ru, Cd.Exp.ref(e, ok, t), Own.Env5.n(ev), m1, Own.Fr5.fp(ev, fr), xl, xh) ->
    Ex.RefBound(Cd.Exp.ref(e, ok, t), Cd.Exp.next(e, ok, t)) -> Ex.NotAny(Cd.Exp.ref(e, ok, t)) ->
    Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(Cd.Exp.ref(e, ok, t)) == True{} : Bool}) ->
    Li.Le(Nv.Wds.length(Own.Fr5.vs(fr)), Cd.Exp.next(e, ok, t)) -> Li.Le(Cd.Exp.next(e, ok, t), Own.Env5.top(ev)) ->
    Li.Le(Ex.Out.top(r), Own.Env5.top(ev)) ->
    Own.Blk5(ev, r, m1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, r)), Cd.Out.count(r)), kc1) ->
    Own.At5(ev, fr, Mc5.step(ru, ev, mc, k1, m1), Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, r)), Cd.Out.count(r))) -> R) -> R:
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (+sr1, (+kb1, (+hi1, (rw, (rm1, (rb, (na, (hlv, (htu, (hut, (htr1, (hb1, at1)))))))))))))))))))) = ne
  +hsi1 = Own.si5.of_exp(ev, fr, Own.Fr5.vs(fr), Own.Mc5.m(mc), m1, sm1, hi1, hsi)
  k(k1)(m1)(kc1)(xl)(xh)(hk1)(s3_1)(sm1)(sr1)(kb1)(hsi1)(rw)(rm1)(rb)(na)(hlv)(K.le.trans(Nv.Wds.length(Own.Fr5.vs(fr)), t, Cd.Exp.next(e, ok, t), hvs_t, htu))(hut)(htr1)(hb1)(at1)

def with.need5(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +w: Nt.Wd, +pc: U32, +kc: U32, +nv: Nat, -R: Type,
  +hvs_t: Li.Le(Nv.Wds.length(Own.Fr5.vs(fr)), t), +ht_top: Li.Le(t, Own.Env5.top(ev)),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), Own.Env5.top(ev)), +hsp: Li.Le(1n+Own.Fr5.sp(fr), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(Own.Env5.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(Own.Env5.n(ev))),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}, +hok: Ex.ExpOk(Own.ScrubExp(e), Own.Env5.n(ev)),
  +hev: {Ck.Exp.run(Qr.Rule.zo(ru), e, Own.Fr5.vs(fr), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr)) == Some{w} : Maybe<&2, Nt.Wd>},
  +hsi: Own.SI5(ev, fr, Own.Mc5.m(mc)), hb: Own.Blk5(ev, Cd.Exp.need(e, ok, t, r), Own.Mc5.m(mc), pc, kc), at: Own.At5(ev, fr, mc, pc),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 -> @+xl: U32 -> @+xh: U32 ->
    L.Le(k1, Ex.Exp.budget(e)) -> Kq.Same3(Own.Mc5.m(mc), m1) -> Ex.SameMem(Own.Fr5.sp(fr), Own.Env5.top(ev), Own.Fr5.bank(fr), Own.Mc5.m(mc), m1) ->
    Ex.SameRegs(Own.Mc5.m(mc), m1) -> Ex.KeepBelow(t, Own.Mc5.m(mc), m1, Own.Fr5.fp(ev, fr)) ->
    Own.SI5(ev, fr, m1) -> Re.Is(Own.Env5.n(ev), w, xl, xh) ->
    Exq.RefMatch(ru, Cd.Exp.ref(e, ok, t), Own.Env5.n(ev), m1, Own.Fr5.fp(ev, fr), xl, xh) ->
    Ex.RefBound(Cd.Exp.ref(e, ok, t), Cd.Exp.next(e, ok, t)) -> Ex.NotAny(Cd.Exp.ref(e, ok, t)) ->
    Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(Cd.Exp.ref(e, ok, t)) == True{} : Bool}) ->
    Li.Le(Nv.Wds.length(Own.Fr5.vs(fr)), Cd.Exp.next(e, ok, t)) -> Li.Le(Cd.Exp.next(e, ok, t), Own.Env5.top(ev)) ->
    Li.Le(Ex.Out.top(r), Own.Env5.top(ev)) ->
    Own.Blk5(ev, r, m1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, r)), Cd.Out.count(r)), kc1) ->
    Own.At5(ev, fr, Mc5.step(ru, ev, mc, k1, m1), Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, r)), Cd.Out.count(r))) -> R) -> R:
  with.need5.of(ru, ev, fr, mc, e, ok, t, r, w, pc, R, hvs_t, hsi,
    exp.need.of_code(ru, e, ok, t, r, Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr),
      U32.to_nat(Own.Env5.most(ev)), Nil{}, Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), w, Own.Mc5.c(mc), Own.Mc5.m(mc), pc, kc,
      Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev), nv,
      Own.si5.gs8(ev, fr, Own.Mc5.m(mc), hsi), hvs_t, ht_top, htop_o, hsp, hbool, hu, hv, hok, hev, Own.si5.inv(ev, fr, Own.Mc5.m(mc), hsi), hb, at),
    k)

def with.need2_5(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5, +a: Nt.Exp, +ok1: Bool, +e: Nt.Exp, +ok2: Bool, +r2: Cd.Out,
  +aw: Nt.Wd, +ew: Nt.Wd, +pc: U32, +kc: U32, +nv: Nat, -R: Type,
  +hvs_top: Li.Le(Nv.Wds.length(Own.Fr5.vs(fr)), Own.Env5.top(ev)),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr)), Cd.Exp.need(e, ok2, Cd.Exp.next(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr))), r2))), Own.Env5.top(ev)),
  +hsp: Li.Le(1n+Own.Fr5.sp(fr), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(Own.Env5.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(Own.Env5.n(ev))),
  +hva: {Va.Exp.is_valid(a, nv) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +hoka: Ex.ExpOk(Own.ScrubExp(a), Own.Env5.n(ev)), +hoke: Ex.ExpOk(Own.ScrubExp(e), Own.Env5.n(ev)),
  +eva: {Ck.Exp.run(Qr.Rule.zo(ru), a, Own.Fr5.vs(fr), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr)) == Some{aw} : Maybe<&2, Nt.Wd>},
  +eve: {Ck.Exp.run(Qr.Rule.zo(ru), e, Own.Fr5.vs(fr), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr)) == Some{ew} : Maybe<&2, Nt.Wd>},
  +hsi: Own.SI5(ev, fr, Own.Mc5.m(mc)),
  hb: Own.Blk5(ev, Cd.Exp.need(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr)), Cd.Exp.need(e, ok2, Cd.Exp.next(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr))), r2)), Own.Mc5.m(mc), pc, kc),
  at: Own.At5(ev, fr, mc, pc),
  k: @+k12: Nat -> @+m2: Mm.Buffers -> @+pc2: U32 -> @+kc2: U32 -> @+al: U32 -> @+ah: U32 -> @+el: U32 -> @+eh: U32 ->
    L.Le(k12, Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(e))) -> Kq.Same3(Own.Mc5.m(mc), m2) -> Own.SI5(ev, fr, m2) ->
    Re.Is(Own.Env5.n(ev), aw, al, ah) -> Re.Is(Own.Env5.n(ev), ew, el, eh) ->
    Exq.RefMatch(ru, Cd.Exp.ref(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr))), Own.Env5.n(ev), m2, Own.Fr5.fp(ev, fr), al, ah) ->
    Exq.RefMatch(ru, Cd.Exp.ref(e, ok2, Cd.Exp.next(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr)))), Own.Env5.n(ev), m2, Own.Fr5.fp(ev, fr), el, eh) ->
    Ex.RefBound(Cd.Exp.ref(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr))), Own.Env5.top(ev)) ->
    Ex.RefBound(Cd.Exp.ref(e, ok2, Cd.Exp.next(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr)))), Own.Env5.top(ev)) ->
    Ex.NotAny(Cd.Exp.ref(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr)))) ->
    Ex.NotAny(Cd.Exp.ref(e, ok2, Cd.Exp.next(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr))))) ->
    Bool.pick(Data, ok1, Unit, {Cd.Ref.leaves(Cd.Exp.ref(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr)))) == True{} : Bool}) ->
    Bool.pick(Data, ok2, Unit, {Cd.Ref.leaves(Cd.Exp.ref(e, ok2, Cd.Exp.next(a, ok1, Nv.Wds.length(Own.Fr5.vs(fr))))) == True{} : Bool}) ->
    Li.Le(Ex.Out.top(r2), Own.Env5.top(ev)) -> Own.Blk5(ev, r2, m2, pc2, kc2) -> Own.At5(ev, fr, Mc5.step(ru, ev, mc, k12, m2), pc2) -> R) -> R:
  +t = Nv.Wds.length(Own.Fr5.vs(fr))
  +u = Cd.Exp.next(a, ok1, t)
  +r1 = Cd.Exp.need(e, ok2, u, r2)
  with.need5(ru, ev, fr, mc, a, ok1, t, r1, aw, pc, kc, nv, R, K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hva, hoka, eva, hsi, hb, at,
    +k1 => +m1 => +kc1 => +al => +ah => +hk1 => +s3_1 => _ => _ => _ => +hsi1 => +raw => +rma1 => +rba => +naa => +hlva => +htu => +hut_a => +htr1 => hb1 => at1 =>
      +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(a, ok1, t, r1)), Cd.Out.count(r1))
      with.need5(ru, ev, fr, Mc5.step(ru, ev, mc, k1, m1), e, ok2, u, r2, ew, pc1, kc1, nv, R, htu, hut_a, htr1, hsp, hbool, hu, hve, hoke, eve, hsi1, hb1, at1,
        +k2 => +m2 => +kc2 => +el => +eh => +hk2 => +s3_2 => +sm2 => +sr2 => +kb2 => +hsi2 => +rew => +rme2 => +rbe => +nae => +hlve => _ => +hut_e => +htr2 => hb2 => at2 =>
          +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(r1), Cd.Out.count(r2))
          +rma2 = Exq.ref.match.keep_below(ru, Cd.Exp.ref(a, ok1, t), Own.Env5.n(ev), m1, m2, Own.Fr5.fp(ev, fr), u, al, ah,
            Ex.same_mem.s1(Own.Fr5.sp(fr), Own.Env5.top(ev), Own.Fr5.bank(fr), m1, m2, sm2), sr2, kb2, rba, rma1)
          k(Nat.add(k1, k2))(m2)(pc2)(kc2)(al)(ah)(el)(eh)(Ct.le.add(k1, Ex.Exp.budget(a), k2, Ex.Exp.budget(e), hk1, hk2))(
            Kq.trans(m2, m1, Own.Mc5.m(mc), s3_2, s3_1))(hsi2)(raw)(rew)(rma2)(rme2)(
            Own.ref_bound.mono(Cd.Exp.ref(a, ok1, t), u, Own.Env5.top(ev), hut_a, rba))(
            Own.ref_bound.mono(Cd.Exp.ref(e, ok2, u), Cd.Exp.next(e, ok2, u), Own.Env5.top(ev), hut_e, rbe))(
            naa)(nae)(hlva)(hlve)(htr2)(hb2)(at5.steps_add(ru, ev, fr, mc, k1, k2, m2, pc2, at2))))

def with.jump_res5(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5, +tgt: U32, +b: Nat, -R: Type,
  +hsi: Own.SI5(ev, fr, Own.Mc5.m(mc)),
  jr: Exq.JumpRes(ru, Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr),
    tgt, b, Own.Mc5.c(mc), Own.Mc5.m(mc), Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> L.Le(k1, b) -> Kq.Same3(Own.Mc5.m(mc), m1) ->
    Own.SI5(ev, fr, m1) -> Own.At5(ev, fr, Mc5.step(ru, ev, mc, k1, m1), tgt) -> R) -> R:
  (+k1, (+m1, (hk, (+s3, (sm, (_, (_, (hi1, at1)))))))) = jr
  k(k1)(m1)(hk)(s3)(Own.si5.of_exp(ev, fr, Own.Fr5.vs(fr), Own.Mc5.m(mc), m1, sm, hi1, hsi))(at1)

def decode.ins.two.of(+ru: Qr.Rule, +two: U32, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +nax: Ex.NotAny(x), +nay: Ex.NotAny(y),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(Ex.IsVal(x, xl, xh, x1, x2), K.P2(Ex.IsVal(y, yl, yh, y1, y2),
      Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, y, pc, kc), Re.Number(n, d), x1, x2, y1, y2)))>>>>) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, y, pc, kc), Re.Number(n, d), xl, xh, yl, yh):
  (+x1, (+x2, (+y1, (+y2, (vx, (vy, ins)))))) = dec
  +qx = Ex.isval.eq(x, xl, xh, x1, x2, nax, vx)
  +qy = Ex.isval.eq(y, yl, yh, y1, y2, nay, vy)
  %K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, qx) : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, y, pc, kc), Re.Number(n, d), _, xh, yl, yh)
  %K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, qx) : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, y, pc, kc), Re.Number(n, d), x1, _, yl, yh)
  %K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, qy) : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, y, pc, kc), Re.Number(n, d), x1, x2, _, yh)
  %K.p2.snd({y1 == yl : U32}, {y2 == yh : U32}, qy) : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, y, pc, kc), Re.Number(n, d), x1, x2, y1, _)
  ins

def decode.ins.two(+ru: Qr.Rule, +two: U32, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(x), +nay: Ex.NotAny(y), +hcomp: Ex.Compat(x, y),
  rmx: Exq.RefMatch(ru, x, n, m, fp, xl, xh), rmy: Exq.RefMatch(ru, y, n, m, fp, yl, yh), okx: Ex.RefMay(two, x, fp), oky: Ex.RefMay(two, y, fp),
  hb: Bl.Block(Con{Cd.Instr{op, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, y, pc, kc), Re.Number(n, d), xl, xh, yl, yh):
  decode.ins.two.of(ru, two, op, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, nax, nay,
    Exq.decode.ins(ru, two, op, x, y, d, rest, n, m, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx, rmy, okx, oky, hb))

def any.arg.of_mode(+ru: Qr.Rule, +two: U32, mx: Cd.Mode, n: Re.Nums, +op: Ma.Op, +d: Cd.Word32, +m: Mm.Buffers, +pc: U32, +fp: Nat,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, Cd.Mode{1, 0, 0, Nil{}}, Ma.Op.number(op), 0, d, Nil{}), n, Nil{}), m, pc)) ->
  O.Arg(O.Mode.const{}, two, 0, U32.or(0, U32.or(De.Mode.e(mx), 0)), pc, U32.from_nat(fp), m,
    U32.or(U32.or(Ma.Op.number(op), U32.shln(De.Mode.m(mx), 8n)), U32.or(U32.shln(1, 10n), U32.shln(U32.or(0, U32.or(De.Mode.e(mx), 0)), 12n))),
    De.Mode.a(mx)):
  match mx n hc:
    case Cd.Mode{+m0, +a0, +i0, _} Re.Nums{+ps0, +ls0, +ms} hc0:
      +ee = U32.or(0, U32.or(i0, 0))
      +w0 = U32.or(U32.or(Ma.Op.number(op), U32.shln(m0, 8n)), U32.or(U32.shln(1, 10n), U32.shln(ee, 12n)))
      Bl.any.arg(two, w0, a0, 0, Re.Number(Re.Nums{ps0, ls0, ms}, d), m, ee, pc, U32.from_nat(fp), hc0)

def decode.ins.one.of(+ru: Qr.Rule, +two: U32, +op: Ma.Op, +x: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +xl: U32, +xh: U32, +nax: Ex.NotAny(x),
  +he: {N.fits(Nu.n20(), U32.to_nat(Own.InsE(x, Cd.Ref.any{}, pc, kc))) == True{} : Bool},
  +hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(Re.Op.here(n, op, d)), 0, d, Nil{}), n, Nil{}), m, pc),
  rx: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 =>
    K.P2(Ex.IsVal(x, xl, xh, x1, x2), K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(mo) : U32},
      Qo.Arg(two, mo, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), Own.InsE(x, Cd.Ref.any{}, pc, kc), pc, U32.from_nat(fp), m, x1, x2)))>>>) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), xl, xh, Own.InsW0(Re.Op.here(n, op, d), x, pc, kc), Own.InsW1(x, pc, kc)):
  (+px, (+x1, (+x2, (vx, (hm, hx))))) = rx
  +qx = Ex.isval.eq(x, xl, xh, x1, x2, nax, vx)
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  %K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, qx) : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), _, xh, Own.InsW0(Re.Op.here(n, op, d), x, pc, kc), Own.InsW1(x, pc, kc))
  %K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, qx) : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), x1, _, Own.InsW0(Re.Op.here(n, op, d), x, pc, kc), Own.InsW1(x, pc, kc))
  Deq.instr(ru, two, m, pc, U32.from_nat(fp), Re.Op.here(n, op, d), mx, Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx))), 0, d, Nil{}, n, px, O.Mode.const{}, x1, x2, Own.InsW0(Re.Op.here(n, op, d), x, pc, kc), Own.InsW1(x, pc, kc), hm, {==}, he, hc, hx, (any.arg.of_mode(ru, two, mx, n, Re.Op.here(n, op, d), d, m, pc, fp, hc), Unit{}))

def decode.ins.one(+ru: Qr.Rule, +two: U32, +op: Ma.Op, +x: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +nax: Ex.NotAny(x), +hcomp: Ex.Compat(x, Cd.Ref.any{}),
  rmx: Exq.RefMatch(ru, x, n, m, fp, xl, xh), okx: Ex.RefMay(two, x, fp),
  hb: Bl.Block(Con{Cd.Instr{op, x, Cd.Ref.any{}, 0, d}, rest}, n, m, pc, kc)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), Own.InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), xl, xh, Own.InsW0(Re.Op.here(n, op, d), x, pc, kc), Own.InsW1(x, pc, kc)):
  (+hc, (+hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(Cd.Ref.any{}, a2)
  +ins_ws = De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, op, d)), 0, d, Nil{}), n, Nil{})
  +hlen = Equal.trans(Nat, List.length(&2, U32, ins_ws), List.length(&2, Cd.Word32, Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, op, d)), 0, d, Nil{})), 4n,
    Ly.link.len.nil(Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, op, d)), 0, d, Nil{}), n), Ly.modes.instr.len(mx, my, Ma.Op.number(Re.Op.here(n, op, d)), 0, d))
  +hkx = K.p2.fst(De.Code(De.Link.words(Re.Pool(n, x, Nil{}), n, De.Link.words(Re.Pool(n, Cd.Ref.any{}, Nil{}), n, Nil{})), m, kc),
    De.Code(De.Link.words(Re.Pool(n, Cd.Ref.any{}, Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(mx))), Ex.link.mode.split(x, Cd.Ref.any{}, at, n, m, kc, hk))
  decode.ins.one.of(ru, two, op, x, d, n, m, pc, kc, fp, xl, xh, nax, Ex.compat.e(x, Cd.Ref.any{}, at, a2, hcomp), hc,
    Exq.ref.to.arg(ru, two, x, at, Own.InsE(x, Cd.Ref.any{}, pc, kc), pc, fp, kc, n, m, xl, xh, De.Link.words(Re.Pool(n, Cd.Ref.any{}, Nil{}), n, Nil{}), ins_ws,
      Bl.u32.sub.cancel(pc, kc), Ex.compat.ex(x, Cd.Ref.any{}, at, a2, hcomp), hc, hlen, hkx, rmx, okx))

def decode.one.low(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +op: Ma.Op, +x: Cd.Ref, +dk: U32, +rest: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +m2: Mm.Buffers, +ws2: List<&2, Lo.Low>, +pc: U32, +kc: U32, +xl: U32, +xh: U32,
  +lw: Lo.Lows(ws2, m1, m2), +hsp: Li.Le(1n+Own.Fr5.sp(fr), Nu.n16()), +hsi1: Own.SI5(ev, fr, m1),
  +nax: Ex.NotAny(x), +rbx: Ex.RefBound(x, Own.Env5.top(ev)), +rmx: Exq.RefMatch(ru, x, Own.Env5.n(ev), m1, Own.Fr5.fp(ev, fr), xl, xh),
  hb: Bl.Block(Con{Cd.Instr{op, x, Cd.Ref.any{}, 0, Cd.Word32.k{dk}}, rest}, Own.Env5.n(ev), m1, pc, kc)) ->
  Mt.Ins(Own.Env5.two(ev), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Own.Fr5.fp(ev, fr)), Ma.Op.number(op), Own.InsE(x, Cd.Ref.any{}, pc, kc), dk, xl, xh, Own.InsW0(op, x, pc, kc), Own.InsW1(x, pc, kc)):
  +hr1 = Sp.inv.room(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), m1, Own.si5.inv(ev, fr, m1, hsi1))
  %Ex.number.k(Own.Env5.n(ev), dk) : Mt.Ins(Own.Env5.two(ev), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Own.Fr5.fp(ev, fr)), Ma.Op.number(op), Own.InsE(x, Cd.Ref.any{}, pc, kc), _, xl, xh, Own.InsW0(op, x, pc, kc), Own.InsW1(x, pc, kc))
  decode.ins.one(ru, Own.Env5.two(ev), op, x, Cd.Word32.k{dk}, rest, Own.Env5.n(ev), m2, pc, kc, Own.Fr5.fp(ev, fr), xl, xh, nax, Exq.compat.any.r(ru, x, Own.Env5.n(ev), m1, Own.Fr5.fp(ev, fr), xl, xh, rmx),
    Exq.ref.match.low(ru, x, Own.Env5.n(ev), ws2, m1, m2, Own.Fr5.sp(fr), Own.Env5.top(ev), Own.Fr5.bank(fr), xl, xh, lw, hr1, hsp, rbx, rmx), Ex.ref.may(Own.Env5.two(ev), x, m1, Own.Env5.top(ev), Own.Fr5.sp(fr), Own.Fr5.bank(fr), Sp.inv.r4(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), m1, Own.si5.inv(ev, fr, m1, hsi1)), hr1, hsp, rbx),
    Kq.block(Con{Cd.Instr{op, x, Cd.Ref.any{}, 0, Cd.Word32.k{dk}}, rest}, Own.Env5.n(ev), m1, m2, pc, kc, Kq.low(ws2, m1, m2, lw), hb))

def decode.two.low(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +dk: U32, +rest: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +m2: Mm.Buffers, +ws2: List<&2, Lo.Low>, +pc: U32, +kc: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +lw: Lo.Lows(ws2, m1, m2), +hsp: Li.Le(1n+Own.Fr5.sp(fr), Nu.n16()), +hsi1: Own.SI5(ev, fr, m1),
  +nax: Ex.NotAny(x), +nay: Ex.NotAny(y), +hcomp: Ex.Compat(x, y),
  +rbx: Ex.RefBound(x, Own.Env5.top(ev)), +rby: Ex.RefBound(y, Own.Env5.top(ev)),
  +rmx: Exq.RefMatch(ru, x, Own.Env5.n(ev), m1, Own.Fr5.fp(ev, fr), xl, xh), +rmy: Exq.RefMatch(ru, y, Own.Env5.n(ev), m1, Own.Fr5.fp(ev, fr), yl, yh),
  hb: Bl.Block(Con{Cd.Instr{op, x, y, 0, Cd.Word32.k{dk}}, rest}, Own.Env5.n(ev), m1, pc, kc)) ->
  Mt.Ins(Own.Env5.two(ev), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Own.Fr5.fp(ev, fr)), Ma.Op.number(op), Own.InsE(x, y, pc, kc), dk, xl, xh, yl, yh):
  +hr1 = Sp.inv.room(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), m1, Own.si5.inv(ev, fr, m1, hsi1))
  %Ex.number.k(Own.Env5.n(ev), dk) : Mt.Ins(Own.Env5.two(ev), Qr.Rule.zo(ru), m2, pc, U32.from_nat(Own.Fr5.fp(ev, fr)), Ma.Op.number(op), Own.InsE(x, y, pc, kc), _, xl, xh, yl, yh)
  decode.ins.two(ru, Own.Env5.two(ev), op, x, y, Cd.Word32.k{dk}, rest, Own.Env5.n(ev), m2, pc, kc, Own.Fr5.fp(ev, fr), xl, xh, yl, yh, nax, nay, hcomp,
    Exq.ref.match.low(ru, x, Own.Env5.n(ev), ws2, m1, m2, Own.Fr5.sp(fr), Own.Env5.top(ev), Own.Fr5.bank(fr), xl, xh, lw, hr1, hsp, rbx, rmx),
    Exq.ref.match.low(ru, y, Own.Env5.n(ev), ws2, m1, m2, Own.Fr5.sp(fr), Own.Env5.top(ev), Own.Fr5.bank(fr), yl, yh, lw, hr1, hsp, rby, rmy), Ex.ref.may(Own.Env5.two(ev), x, m1, Own.Env5.top(ev), Own.Fr5.sp(fr), Own.Fr5.bank(fr), Sp.inv.r4(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), m1, Own.si5.inv(ev, fr, m1, hsi1)), hr1, hsp, rbx), Ex.ref.may(Own.Env5.two(ev), y, m1, Own.Env5.top(ev), Own.Fr5.sp(fr), Own.Fr5.bank(fr), Sp.inv.r4(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), m1, Own.si5.inv(ev, fr, m1, hsi1)), hr1, hsp, rby),
    Kq.block(Con{Cd.Instr{op, x, y, 0, Cd.Word32.k{dk}}, rest}, Own.Env5.n(ev), m1, m2, pc, kc, Kq.low(ws2, m1, m2, lw), hb))

def step5.of_cells(+ru: Qr.Rule, +b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  +eflat: {Nt.Mem.get(ws2, Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd},
  +hgs2: St.Regs(gs_r2),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, pc2, kc2),
  st2: Ceq.StepTo(ru, b2, n, top, U32.from_nat(Nat.double(top)), Nt.State{ws2, gs_r2, pg, Md.Max(most), Nil{}}, vs2, cs, bank, Sure.Steps(ru, k1, c, most), m1, pc2, acc, io, most)) ->
  Step5(ru, bt, n, top, ws2, gs_r2, pg, vs2, cs, bank, r, c, m, acc, io, most):
  (+k2, (+m2, (+hk2, (+s3_2, (sm2, (hi5_2, at2)))))) = st2
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (pc2, (kc2,
    (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Kq.block(Ex.Out.xs(r), n, m1, m2, pc2, kc2, s3_2, hbr1),
       (Own.state_inv.of_cells(n, top, two, ws, ws2, gs_r, gs_r2, pg, Md.Max(most), vs, vs2, cs, bank, m1, m2, most, eflat, hgs2, sm2, hi5_2, hsi1),
        %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
          Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc, io);
        at2))))))))

def step5.of_flat(+ru: Qr.Rule, +b1: Nat, +bt: Nat, +ev: Own.Env5, +fr: Own.Fr5, +ws2: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +fws_len: Nat, +r: Cd.Out, +mc: Own.Mc5, +k1: Nat, +m1: Mm.Buffers, +pc2: U32, +kc2: U32,
  +hle: L.Le(Nat.add(b1, 2n), bt), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(Own.Mc5.m(mc), m1),
  +eflen: {fws_len == Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at()))) : Nat},
  +hsi1: Own.SI5(ev, fr, m1), hbr1: Own.Blk5(ev, r, m1, pc2, kc2),
  fg: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n), K.P2(Kq.Same3(m1, m2), K.P2(Ce.SameFlat(m1, m2),
      K.P2(Sp.Inv5(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Nt.State{ws2, Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), U32.to_nat(Own.Env5.most(ev)), Nil{}}, vs2, Own.Fr5.cs(fr), Own.Fr5.bank(fr), m2),
        K.P2(Ce.FlatZero(m2, fws_len),
          Own.At5(ev, Own.Fr5{ws2, Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), vs2, Own.Fr5.cs(fr), Own.Fr5.bank(fr)}, Mc5.step(ru, ev, Mc5.step(ru, ev, mc, k1, m1), k2, m2), pc2))))))>>) ->
  Step5E(ru, bt, ev, Own.Fr5{ws2, Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), vs2, Own.Fr5.cs(fr), Own.Fr5.bank(fr)}, r, mc):
  (+k2, (+m2, (+hk2, (+s3_2, (sf2, (hi5_2, (fz2, at2))))))) = fg
  +fr2 : Own.Fr5 = Own.Fr5{ws2, Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), vs2, Own.Fr5.cs(fr), Own.Fr5.bank(fr)}
  +fz2p : Ce.FlatZero(m2, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at())))) = (%eflen : Ce.FlatZero(m2, _); fz2)
  (Nat.add(k1, k2), (m2, (pc2, (kc2,
    (K.le.trans(Nat.add(k1, k2), Nat.add(b1, 2n), bt, Ct.le.add(k1, b1, k2, 2n, hk1, hk2), hle),
     (Kq.trans(m2, m1, Own.Mc5.m(mc), s3_2, s3_1),
      (Kq.block(Ex.Out.xs(r), Own.Env5.n(ev), m1, m2, pc2, kc2, s3_2, hbr1),
       (Own.state_inv.of_flat(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), ws2, Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), U32.to_nat(Own.Env5.most(ev)),
          Own.Fr5.vs(fr), vs2, Own.Fr5.cs(fr), Own.Fr5.bank(fr), m1, m2, Own.Env5.most(ev), sf2, hi5_2, fz2p, hsi1),
        at5.steps_add(ru, ev, fr2, mc, k1, k2, m2, pc2, at2)))))))))

def step.let.of(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5, +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +pc: U32,
  +hsi: Own.SI5(ev, fr, Own.Mc5.m(mc)),
  res: Exq.PutRes(ru, Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), w,
    Nv.Wds.length(Own.Fr5.vs(fr)), Nv.Wds.length(Own.Fr5.vs(fr)), r, Cd.Exp.put(e, Nv.Wds.length(Own.Fr5.vs(fr)), Nv.Wds.length(Own.Fr5.vs(fr)), r),
    Ex.Exp.budget(e), Own.Mc5.c(mc), Own.Mc5.m(mc), pc, Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev))) ->
  Step5E(ru, Ex.Exp.budget(e), ev, Own.Fr5.snoc_vs(fr, w), r, mc):
  (+k, (+m1, (+kc1, (hk, (s3, (sm, (_, (_, (hi1, (hhas, (hbr, at1))))))))))) = res
  +t = Nv.Wds.length(Own.Fr5.vs(fr))
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.put(e, t, t, r)), Cd.Out.count(r))
  +hi2 = Own.inv.snoc.of_has(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), w, m1, hi1, hhas)
  (k, (m1, (pc1, (kc1, (hk, (s3, (hbr, (Own.si5.of_exp(ev, fr, Nt.Wds.snoc(Own.Fr5.vs(fr), w), Own.Mc5.m(mc), m1, sm, hi2, hsi), at1))))))))

def step.let(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), r)), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Ex.Exp.budget(e), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, Sp.Streams{gs, xs, qs}, most)):
  +e5 : Own.Env5 = Own.Env5{n, top, xs, qs, most}
  +f5 : Own.Fr5 = Own.Fr5{ws, gs_r, pg, vs, cs, bank}
  +m5 : Own.Mc5 = Own.Mc5{c, m, acc, gs}
  +t = Nv.Wds.length(vs)
  (K.p2.snd(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), Own.scrub.exp.ok(e, t, t, r, n, nv, hbool, hv, hiw)),
   step.let.of(ru, e5, f5, m5, e, w, r, pc, hsi,
     exp.put.of_code(ru, e, t, t, r, n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, w, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv,
       Own.si5.gs8(e5, f5, m, hsi), K.le.refl(t), K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, hiw, ev, Own.si5.inv(e5, f5, m, hsi), hb, at)))

def step.trap(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  TrapOut5(ru, 3n, c, qs, most):
  +two = U32.from_nat(Nat.double(top))
  +hb_ct : Bl.Block(Ct.Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc) =
    (%Own.out.xs.ex_ct(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)) : Bl.Block(_, n, m, pc, kc); hb)
  Ctq.trap.step(ru, n, top, two, Nt.State{ws, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, r, c, m, pc, kc, acc, gs, xs, qs, most,
    htop, hsp, Ic.state_inv.inv(n, top, two, ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb_ct, at)

def with.need_unused5.of(+ru: Qr.Rule, +use: Bool, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +yw: Nt.Wd, +pc: U32, +kc: U32, +nv: Nat, -R: Type,
  +hvs_t: Li.Le(Nv.Wds.length(Own.Fr5.vs(fr)), t), +ht_top: Li.Le(t, Own.Env5.top(ev)),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), Own.Env5.top(ev)), +hsp: Li.Le(1n+Own.Fr5.sp(fr), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(Own.Env5.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(Own.Env5.n(ev))),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}, +hok: Ex.ExpOk(Own.ScrubUnused(use, e), Own.Env5.n(ev)),
  +hsi: Own.SI5(ev, fr, Own.Mc5.m(mc)), hb: Own.Blk5(ev, Cd.Exp.need(e, ok, t, r), Own.Mc5.m(mc), pc, kc), at: Own.At5(ev, fr, mc, pc),
  sr: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubUnused(use, e), Own.Fr5.vs(fr), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr)) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit))>,
  k: @+yw2: Nt.Wd -> Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit) ->
    @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 -> @+yl: U32 -> @+yh: U32 ->
    L.Le(k1, Ex.Exp.budget(e)) -> Kq.Same3(Own.Mc5.m(mc), m1) -> Ex.SameMem(Own.Fr5.sp(fr), Own.Env5.top(ev), Own.Fr5.bank(fr), Own.Mc5.m(mc), m1) ->
    Ex.SameRegs(Own.Mc5.m(mc), m1) -> Ex.KeepBelow(t, Own.Mc5.m(mc), m1, Own.Fr5.fp(ev, fr)) ->
    Own.SI5(ev, fr, m1) -> Re.Is(Own.Env5.n(ev), yw2, yl, yh) ->
    Exq.RefMatch(ru, Cd.Exp.ref(Own.ScrubUnused(use, e), ok, t), Own.Env5.n(ev), m1, Own.Fr5.fp(ev, fr), yl, yh) ->
    Ex.RefBound(Cd.Exp.ref(Own.ScrubUnused(use, e), ok, t), Cd.Exp.next(Own.ScrubUnused(use, e), ok, t)) ->
    Ex.NotAny(Cd.Exp.ref(Own.ScrubUnused(use, e), ok, t)) ->
    Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(Cd.Exp.ref(Own.ScrubUnused(use, e), ok, t)) == True{} : Bool}) ->
    Li.Le(Cd.Exp.next(Own.ScrubUnused(use, e), ok, t), Own.Env5.top(ev)) ->
    Own.Blk5(ev, r, m1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(Own.ScrubUnused(use, e), ok, t, r)), Cd.Out.count(r)), kc1) ->
    Own.At5(ev, fr, Mc5.step(ru, ev, mc, k1, m1), Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(Own.ScrubUnused(use, e), ok, t, r)), Cd.Out.count(r))) -> R) -> R:
  (+yw2, (ev2, hy2)) = sr
  +sy = Own.ScrubUnused(use, e)
  +en = Own.scrub.unused.need(use, e, ok, t, r, +d0 => +t0 => +r0 => Own.scrub.exp.put(e, d0, t0, r0))
  +eb = Own.scrub.unused.budget(use, e, Own.scrub.exp.budget(e))
  +htop_s : Li.Le(Ex.Out.top(Cd.Exp.need(sy, ok, t, r)), Own.Env5.top(ev)) =
    (%Equal.sym(Cd.Out, Cd.Exp.need(sy, ok, t, r), Cd.Exp.need(e, ok, t, r), en) : Li.Le(Ex.Out.top(_), Own.Env5.top(ev)); htop_o)
  +hb_s : Own.Blk5(ev, Cd.Exp.need(sy, ok, t, r), Own.Mc5.m(mc), pc, kc) =
    (%Equal.sym(Cd.Out, Cd.Exp.need(sy, ok, t, r), Cd.Exp.need(e, ok, t, r), en) : Own.Blk5(ev, _, Own.Mc5.m(mc), pc, kc); hb)
  with.need5.of(ru, ev, fr, mc, sy, ok, t, r, yw2, pc, R, hvs_t, hsi,
    Ewq.exp.need.real(ru, sy, ok, t, r, Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr),
      U32.to_nat(Own.Env5.most(ev)), Nil{}, Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), yw2, Own.Mc5.c(mc), Own.Mc5.m(mc), pc, kc,
      Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev), nv,
      Own.si5.gs8(ev, fr, Own.Mc5.m(mc), hsi), hvs_t, ht_top, htop_s, hsp, hbool, hu,
      Own.scrub.unused.valid(use, e, nv, Own.scrub.exp.valid(e, nv, hv)), hok, ev2, Own.si5.inv(ev, fr, Own.Mc5.m(mc), hsi), hb_s, at),
    +k1 => +m1 => +kc1 => +yl => +yh => +hk1 => s3 => sm => sr0 => kb => hsi1 => rwy => rmy => rby => nay => hlvy => _ => huty => _ => hb1 => at1 =>
      k(yw2)(hy2)(k1)(m1)(kc1)(yl)(yh)((%eb : L.Le(k1, _); hk1))(s3)(sm)(sr0)(kb)(hsi1)(rwy)(rmy)(rby)(nay)(hlvy)(huty)(hb1)(at1))

def step.test(+ru: Qr.Rule, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h0: Cd.Out, +m0: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Bool,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(x, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +hev: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(x, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  phm: Ex.Peel(h0, m0),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(x, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(h0), n),
    Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, Sp.Streams{gs, xs, qs}, most)):
  +e5 : Own.Env5 = Own.Env5{n, top, xs, qs, most}
  +f5 : Own.Fr5 = Own.Fr5{ws, gs_r, pg, vs, cs, bank}
  +m5 : Own.Mc5 = Own.Mc5{c, m, acc, gs}
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +ss = Cd.Test.steps(o, rx, ry)
  +st = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +r1 = Cd.Exp.need(y, ok2, u, st)
  +usey = Own.TestCodeUsesY(o)
  +sy = Own.ScrubUnused(usey, y)
  +sc = Own.scrub.need.ok(K.P2(Ex.ExpOk(sy, n), K.P2(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n))),
    True{}, x, True{}, t, r1, n, nv, hbool, hvx, hiw,
    hi_y =>
      Own.swap_x_y(Ex.ExpOk(sy, n), Own.RefWordsOk(rx, n), K.P2(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n)),
        Own.scrub.need.ok(K.P2(Own.RefWordsOk(rx, n), K.P2(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n))),
          usey, y, ok2, u, st, n, nv, hbool, hvy, hi_y,
          hi_st =>
            (+pt = Own.scrub.test.ok(o, rx, ry, Cd.Out.count(h0), Cd.Out.count(m0), h0, n, hbool, hi_st);
             +ht0 = K.p2.fst(Ex.TestOk(Own.ScrubTest(o), n), K.P2(Own.RefWordsOk(rx, n), K.P2(Bool.pick(Data, usey, Own.RefWordsOk(ry, n), Unit), Own.InstrWordsOk(Ex.Out.xs(h0), n))), pt);
             +pt1 = K.p2.snd(Ex.TestOk(Own.ScrubTest(o), n), K.P2(Own.RefWordsOk(rx, n), K.P2(Bool.pick(Data, usey, Own.RefWordsOk(ry, n), Unit), Own.InstrWordsOk(Ex.Out.xs(h0), n))), pt);
             +hx0 = K.p2.fst(Own.RefWordsOk(rx, n), K.P2(Bool.pick(Data, usey, Own.RefWordsOk(ry, n), Unit), Own.InstrWordsOk(Ex.Out.xs(h0), n)), pt1);
             +pt2 = K.p2.snd(Own.RefWordsOk(rx, n), K.P2(Bool.pick(Data, usey, Own.RefWordsOk(ry, n), Unit), Own.InstrWordsOk(Ex.Out.xs(h0), n)), pt1);
             (K.p2.fst(Bool.pick(Data, usey, Own.RefWordsOk(ry, n), Unit), Own.InstrWordsOk(Ex.Out.xs(h0), n), pt2),
              (hx0, (ht0, K.p2.snd(Bool.pick(Data, usey, Own.RefWordsOk(ry, n), Unit), Own.InstrWordsOk(Ex.Out.xs(h0), n), pt2))))))))
  +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(sy, n), K.P2(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n))), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(sy, n), K.P2(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n))), sc)
  +hoky = K.p2.fst(Ex.ExpOk(sy, n), K.P2(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n)), sc1)
  +sc2 = K.p2.snd(Ex.ExpOk(sy, n), K.P2(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n)), sc1)
  +htok = K.p2.fst(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n), sc2)
  +hi_h0 = K.p2.snd(Ex.TestOk(Own.ScrubTest(o), n), Own.InstrWordsOk(Ex.Out.xs(h0), n), sc2)
  +ac = Own.inv.all_count_ok(n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, m, Own.si5.inv(e5, f5, m, hsi))
  +ac_vs = K.p2.fst(Own.AllCountOk(vs), K.P2(Own.AllCountOk(ws), Own.AllCountOk(gs_r)), ac)
  +ac_wg = K.p2.snd(Own.AllCountOk(vs), K.P2(Own.AllCountOk(ws), Own.AllCountOk(gs_r)), ac)
  +ac_ws = K.p2.fst(Own.AllCountOk(ws), Own.AllCountOk(gs_r), ac_wg)
  +ac_gs = K.p2.snd(Own.AllCountOk(ws), Own.AllCountOk(gs_r), ac_wg)
  +hcx = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(x), vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(xw) == True{} : Bool},
    scrub.exp.run(ru, x, vs, ws, gs_r, pg, nv, xw, ac_vs, ac_ws, ac_gs, hvx, evx))
  +ev_sy = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), Own.ScrubExp(y), vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Own.WdCountOk(yw) == True{} : Bool},
    scrub.exp.run(ru, y, vs, ws, gs_r, pg, nv, yw, ac_vs, ac_ws, ac_gs, hvy, evy))
  +bo = Bool.pick(Cd.Out, res, h0, m0)
  (hi_h0,
   with.need5(ru, e5, f5, m5, x, True{}, t, r1, xw, pc, kc, nv,
     Step5E(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), e5, f5, bo, m5),
     K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hvx, hokx, evx, hsi, hb, at,
     +k1 => +m1 => +kc1 => +xl => +xh => +hk1 => +s3_1 => _ => _ => _ => +hsi1 => rwx => +rmx1 => +rbx => +nax => _ => +htu => +hut_x => +htr1 => hb1 => at1 =>
       +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
       with.need_unused5.of(ru, usey, e5, f5, Mc5.step(ru, e5, m5, k1, m1), y, ok2, u, st, yw, pc1, kc1, nv,
         Step5E(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), e5, f5, bo, m5),
         htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, hsi1, hb1, at1, scrub.unused.run(ru, usey, y, vs, ws, gs_r, pg, yw, ev_sy),
         +yw2 => hy2 => +k2 => +m2 => +kc2 => +yl => +yh => +hk2 => +s3_2 => +sm2 => +sr2 => +kb2 => +hsi2 => rwy2 => +rmy2 => +rby2 => +nay2 => +hlvy2 => +hut_y => +hb2 => at2 =>
           +fp = Own.Fr5.fp(e5, f5)
           +rsy = Cd.Exp.ref(sy, ok2, u)
           +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(sy, ok2, u, st)), Cd.Out.count(st))
           +rmx2 = Exq.ref.match.keep_below(ru, rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(Own.Fr5.sp(f5), top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
           +hcomp = Exq.compat.ok2(ru, ok2, rx, rsy, n, m2, fp, xl, xh, yl, yh, {==}, hlvy2, rmx2, rmy2)
           +hvo_s : {Nt.Test.is_valid(Own.ScrubTest(o)) == True{} : Bool} = (%Equal.sym(Bool, Nt.Test.is_valid(Own.ScrubTest(o)), Nt.Test.is_valid(o), Own.scrub.test.valid(o)) : {_ == True{} : Bool}; hvo)
           +hev_s = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Own.ScrubTest(o), xw, yw2), Nt.Test.run(o, xw, yw), Some{res},
             Own.scrub.test.run.eq(usey, o, xw, yw, yw2, hcx, {==}, hy2), hev)
           +hse_s = Ewq.test.val1(ru, Own.ScrubTest(o), n, Ew.labels.inj(n, hu), hvo_s)(rx)(rsy)(xw)(yw2)(res)(xl)(xh)(yl)(yh)(m2)(fp)(top)(hbool)(htok)(nax)(nay2)(hcomp)(
             Own.ref_bound.mono(rx, u, top, hut_x, rbx))(Own.ref_bound.mono(rsy, Cd.Exp.next(sy, ok2, u), top, hut_y, rby2))(rmx2)(rmy2)(rwx)(rwy2)(hev_s)
           +hse : Exq.StepsEval(ru, ss, n, m2, fp, top, res) = (%Own.scrub.test.steps.eq(usey, o, rx, y, ok2, u, {==}) : Exq.StepsEval(ru, _, n, m2, fp, top, res); hse_s)
           +pc_out = Ex.JumpTarget(pc2, Cd.Out.count(st), Bool.pick(U32, res, Cd.Out.count(h0), Cd.Out.count(m0)))
           +k12 = Nat.add(k1, k2)
           +at2p = at5.steps_add(ru, e5, f5, m5, k1, k2, m2, pc2, at2)
           with.jump_res5(ru, e5, f5, Mc5.step(ru, e5, m5, k12, m2), pc_out, Nat.double(List.length(&2, Cd.Step, ss)),
             Step5E(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), e5, f5, bo, m5), hsi2,
             Exq.steps.put(ru, ss, Cd.Out.count(h0), Cd.Out.count(m0), h0, res, n, top, Own.Env5.two(e5), Own.Fr5.st(e5, f5), vs, cs, bank,
               Sure.Steps(ru, k12, c, most), m2, pc2, kc2, acc, Sp.Streams{gs, xs, qs}, most, Own.si5.gs8(e5, f5, m2, hsi2), hvs_top, htop, hsp, {==}, hse, Own.si5.inv(e5, f5, m2, hsi2), hb2, at2p),
             +k3 => +m3 => +hk3 => +s3_3 => +hsi3 => at3 =>
               +hk3_4 = K.le.trans(k3, Nat.double(List.length(&2, Cd.Step, ss)), 4n, hk3, Ex.test.steps.budget(o, rx, ry))
               Own.with.peel5(e5, bo, m3, pc_out, Step5E(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), e5, f5, bo, m5),
                 Own.peel.branch(res, st, h0, m0, n, m3, pc2, kc2, Ex.peel.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0), phm,
                   Kq.block(Ex.Out.xs(st), n, m2, m3, pc2, kc2, s3_3, hb2)),
                 +kc3 => hbr3 =>
                   (Nat.add(k12, k3), (m3, (pc_out, (kc3,
                     (Li.le([k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), k3],
                        [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.v{4n}, Li.E.k{4n}}],
                        Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{4n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.k{4n}}},
                        (hk1, (hk2, (hk3_4, Unit{}))), {==}),
                      (Kq.trans(m3, m2, m, s3_3, Kq.trans(m2, m1, m, s3_2, s3_1)),
                       (hbr3, (hsi3, at5.steps_add(ru, e5, f5, m5, k12, k3, m3, pc_out, at3))))))))))))))

def FixNoneRes(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +b: Bool, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -io: Sp.Streams, +most: U32) -> Data:
  match b:
    case True{}:
      RetOut5(ru, 4n, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs2, Nt.Status.none()), rest_cs, bank2, pc2, c, m, acc, io, most)
    case False{}:
      Step5(ru, 2n, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, q0, c, m, acc, io, most)

def step.fix.none_check.split(+ru: Qr.Rule, +two: U32, b: Bool, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +q0: Cd.Out, +pc: U32, +kc: U32,
  +hvs1: Li.Le(Nv.Wds.length(Nt.Wds.snoc(vs, w)), Own.Env5.top(ev)),
  +hvs2: Li.Le(1n+Nv.Wds.length(vs2), Own.Env5.top(ev)),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), Nu.n16()),
  hdat: F.At(Own.Mc5.m(mc), 3, U32.add(pc2, 3), U32.from_nat(Nv.Wds.length(vs2))),
  +hsi: Own.SI5(ev, fr, Own.Mc5.m(mc)),
  +hb: Own.Blk5(ev, Cd.Test(Ma.Op.eq{}, Cd.Ref.local{Nv.Wds.length(vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)), Own.Mc5.m(mc), pc, kc),
  jr: Exq.JumpRes(ru, Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, Own.Fr5.bank(fr),
    Ex.JumpTarget(pc, Cd.Out.count(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{Nv.Wds.length(vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))),
      Bool.pick(U32, b, Cd.Out.count(Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)), Cd.Out.count(q0))),
    2n, Own.Mc5.c(mc), Own.Mc5.m(mc), Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev)),
  efr: {fr == Own.Fr5{Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, Own.Fr5.bank(fr)} : Own.Fr5}) ->
  FixNoneRes(ru, Own.Env5.n(ev), Own.Env5.top(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), vs, w, pc2, bank2, vs2, rest_cs, Own.Fr5.bank(fr), q0, b, Own.Mc5.c(mc), Own.Mc5.m(mc), Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev)):
  match b jr:
    case True{} Tuple{+k1, Tuple{+m1, Tuple{+hk1, Tuple{+s3_1, Tuple{sm1, Tuple{_, Tuple{_, Tuple{hi1, at1t}}}}}}}}:
      +t = Nv.Wds.length(vs)
      +n = Own.Env5.n(ev)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +pc1 = Ex.JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(p1))
      +hsi1 = Own.state_inv.of_exp(n, Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), U32.to_nat(Own.Env5.most(ev)),
        Nt.Wds.snoc(vs, w), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, Own.Fr5.bank(fr), Own.Mc5.m(mc), m1, Own.Env5.most(ev), sm1, hi1,
        (%efr : Own.SI5(ev, _, Own.Mc5.m(mc)); hsi))
      +hb1 = Kq.block(Ex.Out.xs(tr), n, Own.Mc5.m(mc), m1, pc, kc, s3_1, hb)
      +hdat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc2, 3)), Me.Read(Own.Mc5.m(mc), 3, U32.add(pc2, 3)), Some{U32.from_nat(Nv.Wds.length(vs2))}, Kq.read(Own.Mc5.m(mc), m1, U32.add(pc2, 3), s3_1), hdat)
      Own.with.peel5(ev, p1, m1, pc1, RetOut5(ru, 4n, n, Own.Env5.top(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), Nt.Wds.snoc(vs2, Nt.Status.none()), rest_cs, bank2, pc2, Own.Mc5.c(mc), Own.Mc5.m(mc), Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev)),
        Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)(n)(m1)(pc)(kc)(hb1),
        +kc1 => hbp1 =>
          +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}
          +hbp1a : Bl.Block(Con{ins0, Ex.Out.xs(q0)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(q0, ins0) : Bl.Block(_, n, m1, pc1, kc1); hbp1)
          +rnone : Re.Is(n, Nt.Status.none(), 2, 0) = (({==}, Unit{}), (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))
          +he_none : Ctq.RefHolds(ru, two, Cd.Wd.ref(Nt.Status.none()), n, Nt.Status.none(), m1, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), Own.Env5.top(ev), Own.Fr5.bank(fr))) =
            (2, (0, (rnone, (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))))
          ret.step5.fin(ru, 2n, n, Own.Env5.top(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), Nt.Wds.snoc(vs, w), pc2, bank2, vs2, Nt.Status.none(), rest_cs, Own.Fr5.bank(fr),
            Own.Mc5.c(mc), k1, Own.Mc5.m(mc), m1, Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev), hk1, s3_1, hsi1,
            return.step5(ru, n, Own.Env5.top(ev), Own.Fr5.st(ev, fr), Nt.Wds.snoc(vs, w), pc2, bank2, vs2, rest_cs, Own.Fr5.bank(fr),
              Cd.Wd.ref(Nt.Status.none()), Cd.Word32.k{0}, Nt.Status.none(), Ex.Out.xs(q0),
              Sure.Steps(ru, k1, Own.Mc5.c(mc), Own.Env5.most(ev)), m1, pc1, kc1, Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev),
              Ic.state_inv.gs8(n, Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), U32.to_nat(Own.Env5.most(ev)), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, Own.Fr5.bank(fr), m1, Own.Env5.most(ev), hsi1),
              hvs1, hvs2, hsp,
              Ic.state_inv.inv(n, Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), U32.to_nat(Own.Env5.most(ev)), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, Own.Fr5.bank(fr), m1, Own.Env5.most(ev), hsi1),
              Ic.state_inv.r5(n, Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), U32.to_nat(Own.Env5.most(ev)), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, Own.Fr5.bank(fr), m1, Own.Env5.most(ev), hsi1),
              he_none, hdat1, hbp1a, at1t)))
    case False{} Tuple{+k1, Tuple{+m1, Tuple{+hk1, Tuple{+s3_1, Tuple{sm1, Tuple{_, Tuple{_, Tuple{hi1, at1f}}}}}}}}:
      +t = Nv.Wds.length(vs)
      +n = Own.Env5.n(ev)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +pc1 = Ex.JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(q0))
      +hsi1 = Own.state_inv.of_exp(n, Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), U32.to_nat(Own.Env5.most(ev)),
        Nt.Wds.snoc(vs, w), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, Own.Fr5.bank(fr), Own.Mc5.m(mc), m1, Own.Env5.most(ev), sm1, hi1,
        (%efr : Own.SI5(ev, _, Own.Mc5.m(mc)); hsi))
      +hb1 = Kq.block(Ex.Out.xs(tr), n, Own.Mc5.m(mc), m1, pc, kc, s3_1, hb)
      ptr_q0 = Ex.peel.trans(tr, p1, q0, Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1), Ex.peel.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))
      Own.with.peel5(ev, q0, m1, pc1, Step5(ru, 2n, n, Own.Env5.top(ev), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, Own.Fr5.bank(fr), q0, Own.Mc5.c(mc), Own.Mc5.m(mc), Own.Mc5.acc(mc), Sp.Streams{Own.Mc5.gs(mc), Own.Env5.xs(ev), Own.Env5.qs(ev)}, Own.Env5.most(ev)),
        ptr_q0(n)(m1)(pc)(kc)(hb1), +kc1 => hbq1 => (k1, (m1, (pc1, (kc1, (hk1, (s3_1, (hbq1, (hsi1, at1f)))))))))

def step.fix.none_check(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +b: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), top),
  +hvs2: Li.Le(1n+Nv.Wds.length(vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hev: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{b} : Maybe<&2, Bool>},
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(Nv.Wds.length(vs2))),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  +hb: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{Nv.Wds.length(vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))), n, m, pc, kc),
  at: Aw.At(c, m, pc,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  FixNoneRes(ru, n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b, c, m, acc, Sp.Streams{gs, xs, qs}, most):
  ((_, (_, (_, (hvs_w, _)))), _) = hsi
  +e5 : Own.Env5 = Own.Env5{n, top, xs, qs, most}
  +f5 : Own.Fr5 = Own.Fr5{ws, gs_r, pg, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank}
  +m5 : Own.Mc5 = Own.Mc5{c, m, acc, gs}
  +t = Nv.Wds.length(vs)
  +fp = Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)
  +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +hvs1 : Li.Le(Nv.Wds.length(Nt.Wds.snoc(vs, w)), top) =
    (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : Li.Le(_, top); hvs_top)
  Own.with.has5(n, w, m, 0, Nat.add(t, fp), FixNoneRes(ru, n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b, c, m, acc, Sp.Streams{gs, xs, qs}, most),
    Own.words.snoc.last(vs, n, m, 0, fp, w, hvs_w),
    +wl => +wh => +rw => +hh =>
      +hse = Ewq.test.val1(ru, Nt.Test.none{}, n, Ew.labels.inj(n, hu), {==})(Cd.Ref.local{t})(Cd.Ref.local{t})(w)(w)(b)(wl)(wh)(wl)(wh)(m)(fp)(top)(hbool)(Unit{})(Unit{})(Unit{})(Unit{})(hvs_top)(hvs_top)(hh)(hh)(rw)(rw)(hev)
      step.fix.none_check.split(ru, U32.from_nat(Nat.double(top)), b, e5, f5, m5, vs, w, pc2, bank2, vs2, rest_cs, q0, pc, kc, hvs1, hvs2, hsp, hdat, hsi, hb,
        Exq.steps.put(ru, Cd.Test.steps(Nt.Test.none{}, Cd.Ref.local{t}, Cd.Ref.local{t}), Cd.Out.count(p1), Cd.Out.count(q0), p1, b,
          n, top, Own.Env5.two(e5), Own.Fr5.st(e5, f5), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank,
          c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, Own.si5.gs8(e5, f5, m, hsi), hvs1, htop, hsp, {==}, hse, Own.si5.inv(e5, f5, m, hsi), hb, at), {==}))

def step.set(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hi8: {Va.Reg.is_set(i) == True{} : Bool}, +htop: Li.Le(1n, top), +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, True{}, Nv.Wds.length(vs), Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, Nv.Wds.length(vs)), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, True{}, Nv.Wds.length(vs), Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, Nv.Wds.length(vs)), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, True{}, Nv.Wds.length(vs), Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, Nv.Wds.length(vs)), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, Nt.Wds.set(gs_r, i, w), pg, vs, cs, bank, r, c, m, acc, Sp.Streams{gs, xs, qs}, most)):
  +e5 : Own.Env5 = Own.Env5{n, top, xs, qs, most}
  +f5 : Own.Fr5 = Own.Fr5{ws, gs_r, pg, vs, cs, bank}
  +m5 : Own.Mc5 = Own.Mc5{c, m, acc, gs}
  +t = Nv.Wds.length(vs)
  +re = Cd.Exp.ref(e, True{}, t)
  +dk = U32.add(8, U32.from_nat(i))
  +r1 = Cd.Reg.put(dk, re, r)
  +sc = Own.need.ok.one(e, True{}, t, Ma.Op.set{}, Cd.Ref.any{}, 0, Cd.Word32.k{dk}, r, n, nv, hbool, hv, hiw)
  (K.p2.snd(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc),
   with.need5(ru, e5, f5, m5, e, True{}, t, r1, w, pc, kc, nv,
     Step5E(ru, Nat.add(Ex.Exp.budget(e), 2n), e5, Own.Fr5.with_gs(f5, Nt.Wds.set(gs_r, i, w)), r, m5),
     K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, K.p2.fst(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc), ev, hsi, hb, at,
     +k1 => +m1 => +kc1 => +xl => +xh => +hk1 => +s3_1 => _ => _ => _ => +hsi1 => +rw => +rmx1 => +rbx => +nax => _ => _ => +hut => _ => hb1 => at1 =>
       +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, True{}, t, r1)), Cd.Out.count(r1))
       +ins0 : Cd.Instr = Cd.Instr{Ma.Op.set{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{dk}}
       +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
       +hgs8 = Own.si5.gs8(e5, f5, m1, hsi1)
       step5.of_cells(ru, Ex.Exp.budget(e), 2n, Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, ws, gs_r, Nt.Wds.set(gs_r, i, w), pg, vs, vs, cs, bank, r, c, k1, m, m1,
         U32.add(pc1, 4), Own.InsKc(re, Cd.Ref.any{}, pc1, kc1), acc, Sp.Streams{gs, xs, qs}, most,
         K.le.refl(Nat.add(Ex.Exp.budget(e), 2n)), hk1, s3_1, {==}, Ce.regs.set(gs_r, i, w, hgs8, Va.set.valid(i, hi8)), hsi1,
         Own.block.tail(Ma.Op.set{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{dk}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a),
         Ceq.ins.set(ru, n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, i, w, Own.InsE(re, Cd.Ref.any{}, pc1, kc1), xl, xh, Own.InsW0(Ma.Op.set{}, re, pc1, kc1), Own.InsW1(re, pc1, kc1),
           Sure.Steps(ru, k1, c, most), m1, pc1, acc, gs, xs, qs, most, hi8, hgs8, hvs_top, hsp, htop, rw, Own.si5.inv5(e5, f5, m1, hsi1), at1,
           +m2 => +ws2 => +lw => decode.one.low(ru, e5, f5, Ma.Op.set{}, re, dk, Ex.Out.xs(r), m1, m2, ws2, pc1, kc1, xl, xh, lw, hsp, hsi1, nax, Own.ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rbx), rmx1, hb1a)))))

def step.store(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(a, False{}, Nv.Wds.length(vs),
    Cd.Exp.need(e, True{}, Cd.Exp.next(a, False{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, Nv.Wds.length(vs)), Cd.Exp.ref(e, True{}, Cd.Exp.next(a, False{}, Nv.Wds.length(vs))), i, r)))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Va.Exp.is_valid(a, nv) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +eva: {Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs_r, pg) == Some{aw} : Maybe<&2, Nt.Wd>},
  +eve: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +hplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(a, False{}, Nv.Wds.length(vs),
    Cd.Exp.need(e, True{}, Cd.Exp.next(a, False{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, Nv.Wds.length(vs)), Cd.Exp.ref(e, True{}, Cd.Exp.next(a, False{}, Nv.Wds.length(vs))), i, r)))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(a, False{}, Nv.Wds.length(vs),
    Cd.Exp.need(e, True{}, Cd.Exp.next(a, False{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, Nv.Wds.length(vs)), Cd.Exp.ref(e, True{}, Cd.Exp.next(a, False{}, Nv.Wds.length(vs))), i, r)))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), n, top, Nt.Wds.set(ws, b, ew), gs_r, pg, vs, cs, bank, r, c, m, acc, Sp.Streams{gs, xs, qs}, most)):
  +e5 : Own.Env5 = Own.Env5{n, top, xs, qs, most}
  +f5 : Own.Fr5 = Own.Fr5{ws, gs_r, pg, vs, cs, bank}
  +m5 : Own.Mc5 = Own.Mc5{c, m, acc, gs}
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(a, False{}, t)
  +ra = Cd.Exp.ref(a, False{}, t)
  +re = Cd.Exp.ref(e, True{}, u)
  +r2 = Cd.Put(Ma.Op.store{}, ra, re, i, r)
  +sc = Own.need.ok.two(a, False{}, t, e, True{}, u, Ma.Op.store{}, 0, Cd.Word32.k{U32.from_nat(i)}, r, n, nv, hbool, hva, hve, hiw)
  +hoka = K.p2.fst(Ex.ExpOk(Own.ScrubExp(a), n), K.P2(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(a), n), K.P2(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sc)
  (K.p2.snd(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc1),
   with.need2_5(ru, e5, f5, m5, a, False{}, e, True{}, r2, aw, ew, pc, kc, nv,
     Step5E(ru, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), e5, Own.Fr5.with_ws(f5, Nt.Wds.set(ws, b, ew)), r, m5),
     hvs_top, htop_o, hsp, hbool, hu, hva, hve, hoka, K.p2.fst(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc1), eva, eve, hsi, hb, at,
     +k12 => +m2 => +pc2 => +kc2 => +al => +ah => +el => +eh => +hk12 => +s3_12 => +hsi2 => raw => rew => +rma2 => +rme2 => +rba_top => +rbe_top => +naa => +nae => +hlva => _ => _ => hb2 => at2p =>
       +ins0 : Cd.Instr = Cd.Instr{Ma.Op.store{}, ra, re, 0, Cd.Word32.k{U32.from_nat(i)}}
       +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
       +hcomp = Exq.compat.leaves.l(ru, ra, re, n, m2, Own.Fr5.fp(e5, f5), el, eh, hlva, rme2)
       step5.of_cells(ru, Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(e)), 2n, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)),
         n, top, ws, Nt.Wds.set(ws, b, ew), gs_r, gs_r, pg, vs, vs, cs, bank, r, c, k12, m, m2, U32.add(pc2, 4), Own.InsKc(ra, re, pc2, kc2), acc, Sp.Streams{gs, xs, qs}, most,
         Li.le([Ex.Exp.budget(a), Ex.Exp.budget(e)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Unit{}, {==}),
         hk12, s3_12, Ce.mem.get.set.ne1(ws, b, ew, hne1), Own.si5.gs8(e5, f5, m2, hsi2), hsi2,
         Own.block.tail(Ma.Op.store{}, ra, re, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a),
         Ceq.ins.store(ru, n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, aw, i, b, ew, Own.InsE(ra, re, pc2, kc2), al, ah, el, eh,
           Sure.Steps(ru, k12, c, most), m2, pc2, acc, gs, xs, qs, most, Own.si5.gs8(e5, f5, m2, hsi2), hvs_top, hsp, htop,
           hplus, hhas, hne1, Own.state_inv.ws_fits31(n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2),
           raw, rew, Own.si5.inv5(e5, f5, m2, hsi2), at2p,
           +m3 => +ws3 => +lw => decode.two.low(ru, e5, f5, Ma.Op.store{}, ra, re, U32.from_nat(i), Ex.Out.xs(r), m2, m3, ws3, pc2, kc2, al, ah, el, eh, lw, hsp, hsi2, naa, nae, hcomp, rba_top, rbe_top, rma2, rme2, hb2a), hz))))

def with.put_add5(+ru: Qr.Rule, +ev: Own.Env5, +fr: Own.Fr5, +mc: Own.Mc5, +t: Nat, +pc2: U32, +al: U32, +ah: U32, -R: Type,
  +hsi2: Own.SI5(ev, fr, Own.Mc5.m(mc)),
  padd: Sigma<&2, &2, Nat, k3 => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k3, 2n), K.P2(Kq.Same3(Own.Mc5.m(mc), m3), K.P2(Ce.SameMem(Own.Mc5.m(mc), m3),
      K.P2({Mm.Buffers.at(m3, 1) == Mm.Buffers.at(Own.Mc5.m(mc), 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Sp.Inv5(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.st(ev, fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), m3),
          K.P2(W.Holds(m3, 0, St.At(Nat.add(t, Own.Fr5.fp(ev, fr))), al, ah),
            Own.At5(ev, fr, Mc5.step(ru, ev, mc, k3, m3), U32.add(pc2, 4))))))))>>,
  k: @+k3: Nat -> @+m3: Mm.Buffers -> L.Le(k3, 2n) -> Kq.Same3(Own.Mc5.m(mc), m3) ->
    Own.SI5(ev, fr, m3) -> W.Holds(m3, 0, St.At(Nat.add(t, Own.Fr5.fp(ev, fr))), al, ah) ->
    Own.At5(ev, fr, Mc5.step(ru, ev, mc, k3, m3), U32.add(pc2, 4)) -> R) -> R:
  (+k3, (+m3, (hk3, (s3_3, (sm3, (_, (hi5_3, (hhold3, at3)))))))) = padd
  +hsi3 = Own.state_inv.of_cells(Own.Env5.n(ev), Own.Env5.top(ev), Own.Env5.two(ev), Own.Fr5.ws(fr), Own.Fr5.ws(fr), Own.Fr5.gs_r(fr), Own.Fr5.gs_r(fr), Own.Fr5.pg(fr),
    U32.to_nat(Own.Env5.most(ev)), Own.Fr5.vs(fr), Own.Fr5.vs(fr), Own.Fr5.cs(fr), Own.Fr5.bank(fr), Own.Mc5.m(mc), m3, Own.Env5.most(ev), {==}, Own.si5.gs8(ev, fr, Own.Mc5.m(mc), hsi2), sm3, hi5_3, hsi2)
  k(k3)(m3)(hk3)(s3_3)(hsi3)(hhold3)(at3)

def step.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(a, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(x, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs)),
      Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs))),
        Nv.Wds.length(vs), Cd.Exp.need(e, True{}, 1n+Nv.Wds.length(vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{Nv.Wds.length(vs)}, Cd.Exp.ref(e, True{}, 1n+Nv.Wds.length(vs)), 0n, r)))))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Va.Exp.is_valid(a, nv) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +eva: {Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs_r, pg) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +eve: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(a, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(x, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs)),
      Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs))),
        Nv.Wds.length(vs), Cd.Exp.need(e, True{}, 1n+Nv.Wds.length(vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{Nv.Wds.length(vs)}, Cd.Exp.ref(e, True{}, 1n+Nv.Wds.length(vs)), 0n, r)))))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(a, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(x, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs)),
      Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs))),
        Nv.Wds.length(vs), Cd.Exp.need(e, True{}, 1n+Nv.Wds.length(vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{Nv.Wds.length(vs)}, Cd.Exp.ref(e, True{}, 1n+Nv.Wds.length(vs)), 0n, r)))))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs), +hz: {Ck.Byte.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, Sp.Streams{gs, xs, qs}, most)):
  +e5 : Own.Env5 = Own.Env5{n, top, xs, qs, most}
  +f5 : Own.Fr5 = Own.Fr5{ws, gs_r, pg, vs, cs, bank}
  +m5 : Own.Mc5 = Own.Mc5{c, m, acc, gs}
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +ra = Cd.Exp.ref(a, True{}, t)
  +rx = Cd.Exp.ref(x, ok2, u)
  +re = Cd.Exp.ref(e, True{}, 1n+t)
  +r4 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, re, 0n, r)
  +n2 = Cd.Exp.need(e, True{}, 1n+t, r4)
  +g1 = Cd.Give(Ma.Op.add{}, ra, rx, t, n2)
  +sc1 = Own.need.ok.two.uses(a, True{}, t, x, ok2, u, Ma.Op.add{}, 0, Cd.Word32.k{U32.from_nat(t)}, t, n2, n, nv, hbool, hva, hvx, hiw)
  +hoka = K.p2.fst(Ex.ExpOk(Own.ScrubExp(a), n), K.P2(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(n2), n)), sc1)
  +sc1_r = K.p2.snd(Ex.ExpOk(Own.ScrubExp(a), n), K.P2(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(n2), n)), sc1)
  +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(n2), n), sc1_r)
  +sc2 = Own.need.ok.one.y(e, True{}, 1n+t, Ma.Op.put{}, Cd.Ref.local{t}, 0, Cd.Word32.k{0}, r, n, nv, hbool, hve, K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), Own.InstrWordsOk(Ex.Out.xs(n2), n), sc1_r))
  +hoke = K.p2.fst(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc2)
  +bt = Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n)))
  +fr_out = Own.Fr5.with_ws(f5, Nt.Wds.set(ws, b, w_new))
  (K.p2.snd(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc2),
   with.need2_5(ru, e5, f5, m5, a, True{}, x, ok2, g1, Nt.Wd.adr{a0}, Nt.Wd.num{off}, pc, kc, nv, Step5E(ru, bt, e5, fr_out, r, m5),
     hvs_top, htop_o, hsp, hbool, hu, hva, hvx, hoka, hokx, eva, evx, hsi, hb, at,
     +k12 => +m2 => +pc2 => +kc2 => +al => +ah => +xl => +xh => +hk12 => +s3_12 => +hsi2 => raw => rwx => +rma2 => +rmx2 => +rba_top => +rbx_top => +naa => +nax => _ => +hlvx => +htr_g1 => hb2 => at2p =>
       +ins_add : Cd.Instr = Cd.Instr{Ma.Op.add{}, ra, rx, 0, Cd.Word32.k{U32.from_nat(t)}}
       +e_g1 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(g1), Ex.Out.xs(Cd.Put(Ma.Op.add{}, ra, rx, t, n2)), Con{ins_add, Ex.Out.xs(n2)},
         Ex.out.xs.uses(Cd.Put(Ma.Op.add{}, ra, rx, t, n2), t), Ex.out.xs.ins(n2, ins_add))
       +hb2a : Bl.Block(Con{ins_add, Ex.Out.xs(n2)}, n, m2, pc2, kc2) = (%e_g1 : Bl.Block(_, n, m2, pc2, kc2); hb2)
       +hb_n2 = Own.block.tail(Ma.Op.add{}, ra, rx, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(n2), n, m2, pc2, kc2, hb2a)
       +kc3 = Own.InsKc(ra, rx, pc2, kc2)
       +gg1 = Own.out.top.give.ge(Ma.Op.add{}, ra, rx, t, n2)
       +hvs1 = K.le.trans(1n+t, Ex.Out.top(g1), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), gg1), htr_g1)
       +htop_n2 = K.le.trans(Ex.Out.top(n2), Ex.Out.top(g1), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), gg1), htr_g1)
       +hcomp_add = Exq.compat.ok2(ru, ok2, ra, rx, n, m2, Own.Fr5.fp(e5, f5), al, ah, xl, xh, {==}, hlvx, rma2, rmx2)
       +eal = Own.wd.adr.lo(n, a0, al, ah, raw)
       +exl = Own.wd.num.lo(n, off, xl, xh, rwx)
       with.put_add5(ru, e5, f5, Mc5.step(ru, e5, m5, k12, m2), t, pc2, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, Step5E(ru, bt, e5, fr_out, r, m5), hsi2,
         Ceq.put.add(ru, n, top, Own.Env5.two(e5), Own.Fr5.st(e5, f5), vs, cs, bank, t, Own.InsE(ra, rx, pc2, kc2), Cd.Low8(a0), ah, U32.from_nat(off), xh,
           Sure.Steps(ru, k12, c, most), m2, pc2, acc, gs, xs, qs, most, Own.si5.gs8(e5, f5, m2, hsi2), K.le.refl(t), hvs1, hsp, Own.si5.inv5(e5, f5, m2, hsi2), at2p,
           +m3 => +ws3 => +lw =>
             (%eal : Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m3, pc2, U32.from_nat(Own.Fr5.fp(e5, f5)), 7, Own.InsE(ra, rx, pc2, kc2), U32.from_nat(t), _, ah, U32.from_nat(off), xh);
              %exl : Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m3, pc2, U32.from_nat(Own.Fr5.fp(e5, f5)), 7, Own.InsE(ra, rx, pc2, kc2), U32.from_nat(t), al, ah, _, xh);
              decode.two.low(ru, e5, f5, Ma.Op.add{}, ra, rx, U32.from_nat(t), Ex.Out.xs(n2), m2, m3, ws3, pc2, kc2, al, ah, xl, xh, lw, hsp, hsi2, naa, nax, hcomp_add, rba_top, rbx_top, rma2, rmx2, hb2a))),
         +k3 => +m3 => +hk3 => +s3_3 => +hsi3 => +hhold3 => at3 =>
           +k123 = Nat.add(k12, k3)
           +s3_123 = Kq.trans(m3, m2, m, s3_3, s3_12)
           +at3p = at5.steps_add(ru, e5, f5, m5, k12, k3, m3, U32.add(pc2, 4), at3)
           with.need5(ru, e5, f5, Mc5.step(ru, e5, m5, k123, m3), e, True{}, 1n+t, r4, Nt.Wd.word{8n, byte}, U32.add(pc2, 4), kc3, nv, Step5E(ru, bt, e5, fr_out, r, m5),
             Li.le([t], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hvs1, htop_n2, hsp, hbool, hu, hve, hoke, eve, hsi3,
             Kq.block(Ex.Out.xs(n2), n, m2, m3, U32.add(pc2, 4), kc3, s3_3, hb_n2), at3p,
             +k4 => +m4 => +kc4 => +el => +eh => +hk4 => +s3_4 => _ => _ => +kb4 => +hsi4 => rew => +rme4 => +rbe => +nae => _ => _ => +hut_e => _ => hb4 => at4 =>
               +pc4 = Ex.JumpTarget(U32.add(pc2, 4), Cd.Out.count(n2), Cd.Out.count(r4))
               +ins_put : Cd.Instr = Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t}, re, 0, Cd.Word32.k{0}}
               +hb4a : Bl.Block(Con{ins_put, Ex.Out.xs(r)}, n, m4, pc4, kc4) = (%Ex.out.xs.ins(r, ins_put) : Bl.Block(_, n, m4, pc4, kc4); hb4)
               +hhold4 = Ex.holds.same_slot(m3, m4, 0, Nat.add(t, Own.Fr5.fp(e5, f5)), U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, Ex.keep.below.at(1n+t, t, m3, m4, Own.Fr5.fp(e5, f5), K.le.refl(1n+t), kb4), hhold3)
               +eel = Own.wd.byte.lo(n, byte, el, eh, rew)
               +hcomp_put = Exq.compat.leaves.l(ru, Cd.Ref.local{t}, re, n, m4, Own.Fr5.fp(e5, f5), el, eh, {==}, rme4)
               +k1234 = Nat.add(k123, k4)
               step5.of_cells(ru, Nat.add(Nat.add(Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(x)), 2n), Ex.Exp.budget(e)), 2n, bt,
                 n, top, ws, Nt.Wds.set(ws, b, w_new), gs_r, gs_r, pg, vs, vs, cs, bank, r, c, k1234, m, m4, U32.add(pc4, 4), Own.InsKc(Cd.Ref.local{t}, re, pc4, kc4), acc, Sp.Streams{gs, xs, qs}, most,
                 Li.le([Ex.Exp.budget(a), Ex.Exp.budget(x), Ex.Exp.budget(e)], [],
                   Li.E.a{Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.v{2n}}, Li.E.k{2n}},
                   Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{4n}}}}, Unit{}, {==}),
                 Ct.le.add(k123, Nat.add(Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(x)), 2n), k4, Ex.Exp.budget(e),
                   Ct.le.add(k12, Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(x)), k3, 2n, hk12, hk3), hk4),
                 Kq.trans(m4, m3, m, s3_4, s3_123), Ce.mem.get.set.ne1(ws, b, w_new, hne1), Own.si5.gs8(e5, f5, m4, hsi4), hsi4,
                 Own.block.tail(Ma.Op.put{}, Cd.Ref.local{t}, re, 0, Cd.Word32.k{0}, Ex.Out.xs(r), n, m4, pc4, kc4, hb4a),
                 Ceq.ins.put.byte(ru, n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, a0, off, b, j, byte, w_new, Own.InsE(Cd.Ref.local{t}, re, pc4, kc4), ah, eh,
                   Sure.Steps(ru, k1234, c, most), m4, pc4, acc, gs, xs, qs, most, Own.si5.gs8(e5, f5, m4, hsi4), hvs_top, hsp, htop,
                   epl, hhas, hne1, Own.state_inv.ws_fits31(n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m4, most, hsi4),
                   hput, Own.si5.inv5(e5, f5, m4, hsi4), at5.steps_add(ru, e5, f5, m5, k123, k4, m4, pc4, at4),
                   +m5 => +ws5 => +lw =>
                     (%eel : Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m5, pc4, U32.from_nat(Own.Fr5.fp(e5, f5)), 56, Own.InsE(Cd.Ref.local{t}, re, pc4, kc4), 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, _, eh);
                      decode.two.low(ru, e5, f5, Ma.Op.put{}, Cd.Ref.local{t}, re, 0, Ex.Out.xs(r), m4, m5, ws5, pc4, kc4, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, el, eh, lw, hsp, hsi4, Unit{}, nae, hcomp_put, hvs1, Own.ref_bound.mono(re, Cd.Exp.next(e, True{}, 1n+t), top, hut_e, rbe), hhold4, rme4, hb4a)), hz))))))

def step.flat_get(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +a: Nat, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, True{}, Nv.Wds.length(vs), Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, Nv.Wds.length(vs)), Cd.Ref.any{}, Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, True{}, Nv.Wds.length(vs), Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, Nv.Wds.length(vs)), Cd.Ref.any{}, Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, True{}, Nv.Wds.length(vs), Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, Nv.Wds.length(vs)), Cd.Ref.any{}, Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, Sp.Streams{gs, xs, qs}, most)):
  +e5 : Own.Env5 = Own.Env5{n, top, xs, qs, most}
  +f5 : Own.Fr5 = Own.Fr5{ws, gs_r, pg, vs, cs, bank}
  +m5 : Own.Mc5 = Own.Mc5{c, m, acc, gs}
  +t = Nv.Wds.length(vs)
  +re = Cd.Exp.ref(e, True{}, t)
  +g0 = Cd.Give(Ma.Op.flat_get{}, re, Cd.Ref.any{}, t, r)
  +sc = Own.need.ok.one.uses(e, True{}, t, Ma.Op.flat_get{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}, t, r, n, nv, hbool, hv, hiw)
  (K.p2.snd(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc),
   with.need5(ru, e5, f5, m5, e, True{}, t, g0, Nt.Wd.adr{a}, pc, kc, nv,
     Step5E(ru, Nat.add(Ex.Exp.budget(e), 2n), e5, Own.Fr5.snoc_vs(f5, w), r, m5),
     K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, K.p2.fst(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc), ev, hsi, hb, at,
     +k1 => +m1 => +kc1 => +al => +ah => +hk1 => +s3_1 => _ => _ => _ => +hsi1 => raw => +rma1 => +rba => +naa => _ => _ => +hut => +htr1 => hb1 => at1 =>
       +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, True{}, t, g0)), Cd.Out.count(g0))
       +ins0 : Cd.Instr = Cd.Instr{Ma.Op.flat_get{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}}
       +e_g0 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(g0), Ex.Out.xs(Cd.Put(Ma.Op.flat_get{}, re, Cd.Ref.any{}, t, r)), Con{ins0, Ex.Out.xs(r)},
         Ex.out.xs.uses(Cd.Put(Ma.Op.flat_get{}, re, Cd.Ref.any{}, t, r), t), Ex.out.xs.ins(r, ins0))
       +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%e_g0 : Bl.Block(_, n, m1, pc1, kc1); hb1)
       +hvs1 = K.le.trans(1n+t, Ex.Out.top(g0), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(r), Ex.Out.top(g0)), Own.out.top.give.ge(Ma.Op.flat_get{}, re, Cd.Ref.any{}, t, r)), htr1)
       +eal = Own.wd.adr.lo(n, a, al, ah, raw)
       step5.of_flat(ru, Ex.Exp.budget(e), Nat.add(Ex.Exp.budget(e), 2n), e5, f5, ws, Nt.Wds.snoc(vs, w),
         Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))), r, m5, k1, m1, U32.add(pc1, 4), Own.InsKc(re, Cd.Ref.any{}, pc1, kc1),
         K.le.refl(Nat.add(Ex.Exp.budget(e), 2n)), hk1, s3_1, {==}, hsi1,
         Own.block.tail(Ma.Op.flat_get{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a),
         Ceq.ins.flat_get(ru, n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, a, w, Own.InsE(re, Cd.Ref.any{}, pc1, kc1), ah, Own.InsW0(Ma.Op.flat_get{}, re, pc1, kc1), Own.InsW1(re, pc1, kc1),
           Sure.Steps(ru, k1, c, most), m1, pc1, acc, gs, xs, qs, most, Own.si5.gs8(e5, f5, m1, hsi1), hvs1, hsp, hhas, ew,
           Ic.state_inv.fz(n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), Own.si5.inv5(e5, f5, m1, hsi1), at1,
           +m2 => +ws2 => +lw =>
             (%eal : Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m2, pc1, U32.from_nat(Own.Fr5.fp(e5, f5)), 43, Own.InsE(re, Cd.Ref.any{}, pc1, kc1), U32.from_nat(t), _, ah, Own.InsW0(Ma.Op.flat_get{}, re, pc1, kc1), Own.InsW1(re, pc1, kc1));
              decode.one.low(ru, e5, f5, Ma.Op.flat_get{}, re, U32.from_nat(t), Ex.Out.xs(r), m1, m2, ws2, pc1, kc1, al, ah, lw, hsp, hsi1, naa, Own.ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rba), rma1, hb1a))))))

def step.flat_set(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +e: Nt.Exp, +a0: Nat, +ew: Nt.Wd, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(a, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(e, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(e, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs))), 0n, r)))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Va.Exp.is_valid(a, nv) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +eva: {Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +eve: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +hhas: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(a, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(e, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(e, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs))), 0n, r)))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(a, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(e, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(e, Cd.Exp.ok2(a, True{}, Nv.Wds.length(vs)), Cd.Exp.next(a, True{}, Nv.Wds.length(vs))), 0n, r)))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), n, top,
      Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a0, ew), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}),
      gs_r, pg, vs, cs, bank, r, c, m, acc, Sp.Streams{gs, xs, qs}, most)):
  +e5 : Own.Env5 = Own.Env5{n, top, xs, qs, most}
  +f5 : Own.Fr5 = Own.Fr5{ws, gs_r, pg, vs, cs, bank}
  +m5 : Own.Mc5 = Own.Mc5{c, m, acc, gs}
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +ra = Cd.Exp.ref(a, True{}, t)
  +re = Cd.Exp.ref(e, ok2, u)
  +r2 = Cd.Put(Ma.Op.flat_set{}, ra, re, 0n, r)
  +fws2 = Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a0, ew)
  +fw_new : Nt.Wd = Nt.Wd.flat{fws2, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}
  +ws2 = Nt.Wds.set(ws, Nt.Flat.at(), fw_new)
  +sc = Own.need.ok.two(a, True{}, t, e, ok2, u, Ma.Op.flat_set{}, 0, Cd.Word32.k{0}, r, n, nv, hbool, hva, hve, hiw)
  +hoka = K.p2.fst(Ex.ExpOk(Own.ScrubExp(a), n), K.P2(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(a), n), K.P2(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sc)
  (K.p2.snd(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc1),
   with.need2_5(ru, e5, f5, m5, a, True{}, e, ok2, r2, Nt.Wd.adr{a0}, ew, pc, kc, nv,
     Step5E(ru, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), e5, Own.Fr5.with_ws(f5, ws2), r, m5),
     hvs_top, htop_o, hsp, hbool, hu, hva, hve, hoka, K.p2.fst(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc1), eva, eve, hsi, hb, at,
     +k12 => +m2 => +pc2 => +kc2 => +al => +ah => +el => +eh => +hk12 => +s3_12 => +hsi2 => raw => rew => +rma2 => +rme2 => +rba_top => +rbe_top => +naa => +nae => _ => +hlve => _ => hb2 => at2p =>
       +ins0 : Cd.Instr = Cd.Instr{Ma.Op.flat_set{}, ra, re, 0, Cd.Word32.k{0}}
       +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
       +hcomp = Exq.compat.ok2(ru, ok2, ra, re, n, m2, Own.Fr5.fp(e5, f5), al, ah, el, eh, {==}, hlve, rma2, rme2)
       +eal = Own.wd.adr.lo(n, a0, al, ah, raw)
       +eflen : {Nv.Wds.length(fws2) == Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at()))) : Nat} =
         Equal.cong(Nt.Wd, Nat, z => Nv.Wds.length(Nt.Flat.ws(z)), fw_new, Nt.Mem.get(ws2, Nt.Flat.at()), Equal.sym(Nt.Wd, Nt.Mem.get(ws2, Nt.Flat.at()), fw_new, Own.mem.get.set.at1(ws, fw_new)))
       step5.of_flat(ru, Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(e)), Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)),
         e5, f5, ws2, vs, Nv.Wds.length(fws2), r, m5, k12, m2, U32.add(pc2, 4), Own.InsKc(ra, re, pc2, kc2),
         Li.le([Ex.Exp.budget(a), Ex.Exp.budget(e)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Unit{}, {==}),
         hk12, s3_12, eflen, hsi2, Own.block.tail(Ma.Op.flat_set{}, ra, re, 0, Cd.Word32.k{0}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a),
         Ceq.ins.flat_set(ru, n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, a0, ew, Own.InsE(ra, re, pc2, kc2), ah, el, eh,
           Sure.Steps(ru, k12, c, most), m2, pc2, acc, gs, xs, qs, most, Own.si5.gs8(e5, f5, m2, hsi2), hvs_top, hsp, htop,
           Ic.state_inv.pg1(n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), hhas,
           Own.state_inv.fws_fits31(n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), rew,
           Ic.state_inv.fz(n, top, Own.Env5.two(e5), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), Own.si5.inv5(e5, f5, m2, hsi2), at2p,
           +m3 => +ws3 => +lw =>
             (%eal : Mt.Ins(U32.from_nat(Nat.double(top)), Qr.Rule.zo(ru), m3, pc2, U32.from_nat(Own.Fr5.fp(e5, f5)), 57, Own.InsE(ra, re, pc2, kc2), 0, _, ah, el, eh);
              decode.two.low(ru, e5, f5, Ma.Op.flat_set{}, ra, re, 0, Ex.Out.xs(r), m2, m3, ws3, pc2, kc2, al, ah, el, eh, lw, hsp, hsi2, naa, nae, hcomp, rba_top, rbe_top, rma2, rme2, hb2a))))))

def refval.local.of(+ru: Qr.Rule, +two: U32, +n: Re.Nums, +j: Nat, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +at_i: U32, +m1: Mm.Buffers,
  hh: St.Has(n, Nt.Wd.num{xv}, m1, 0, Nat.add(j, Fr.Fp(Fr.Depth(cs), top, bank))), hl: My.Yes(My.Loads.in(two, St.At(Nat.add(j, Fr.Fp(Fr.Depth(cs), top, bank)))))) ->
  Gwq.RefVal(ru, two, Cd.Ref.local{j}, xv, top, cs, bank, pc_i, at_i, m1):
  (+lo, (+hi, (+hr, h0))) = hh
  +elo = Own.wd.num.lo(n, xv, lo, hi, hr)
  +ehi = Own.wd.num.hi(n, xv, lo, hi, hr)
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +h1 : W.Holds(m1, 0, St.At(Nat.add(j, fp)), U32.from_nat(xv), 0) =
    (%elo : W.Holds(m1, 0, St.At(Nat.add(j, fp)), _, 0); %ehi : W.Holds(m1, 0, St.At(Nat.add(j, fp)), lo, _); h0)
  (O.Mode.local{}, ({==}, ({==},
    (((%St.at.place(j, fp) : My.Yes(My.Loads.in(two, _)); hl), (%St.at.place(j, fp) : O.Two(m1, 0, _, U32.from_nat(xv), 0); h1)), Unit{}))))

def refval.reg.of(+ru: Qr.Rule, +two: U32, +n: Re.Nums, +i: Nat, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +at_i: U32, +m1: Mm.Buffers,
  hh: St.Has(n, Nt.Wd.num{xv}, m1, 0, Nat.add(i, 8n)), hl: My.Yes(My.Loads.in(two, St.At(Nat.add(i, 8n))))) ->
  Gwq.RefVal(ru, two, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, xv, top, cs, bank, pc_i, at_i, m1):
  (+lo, (+hi, (+hr, h0))) = hh
  +elo = Own.wd.num.lo(n, xv, lo, hi, hr)
  +ehi = Own.wd.num.hi(n, xv, lo, hi, hr)
  +h1 : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), U32.from_nat(xv), 0) =
    (%elo : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), _, 0); %ehi : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), lo, _); h0)
  (O.Mode.reg{}, ({==}, ({==},
    (((%Equal.sym(U32, U32.add(U32.add(8, U32.from_nat(i)), 0), U32.add(8, U32.from_nat(i)), H.u32.add.zero(U32.add(8, U32.from_nat(i)))) : My.Yes(My.Loads.in(two, O.Left(_, 1n)));
     %St.at.place(8n, i) : My.Yes(My.Loads.in(two, _));
     %K.add.comm(i, 8n) : My.Yes(My.Loads.in(two, St.At(_))); hl),
    (%Equal.sym(U32, U32.add(U32.add(8, U32.from_nat(i)), 0), U32.add(8, U32.from_nat(i)), H.u32.add.zero(U32.add(8, U32.from_nat(i)))) : O.Two(m1, 0, O.Left(_, 1n), U32.from_nat(xv), 0);
     %St.at.place(8n, i) : O.Two(m1, 0, _, U32.from_nat(xv), 0);
     %K.add.comm(i, 8n) : O.Two(m1, 0, St.At(_), U32.from_nat(xv), 0); h1)), Unit{}))))

def refval.const.of(+ru: Qr.Rule, +two: U32, n: Re.Nums, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +kc_i: U32, +at_i: U32, +extra: List<&2, Cd.Word32>, +m1: Mm.Buffers,
  +eat: {U32.add(pc_i, at_i) == kc_i : U32},
  hk: De.Code(De.Link.words(Re.Pool(n, Cd.Const(U32.from_nat(xv), 0), extra), n, Nil{}), m1, kc_i)) ->
  Gwq.RefVal(ru, two, Cd.Const(U32.from_nat(xv), 0), xv, top, cs, bank, pc_i, at_i, m1):
  match n hk:
    case Re.Nums{_, _, _} Tuple{hlo, Tuple{hhi, _}}:
      (O.Mode.const{}, ({==}, ({==},
        ((%Equal.sym(U32, U32.add(pc_i, at_i), kc_i, eat) : O.Two(m1, 3, _, U32.from_nat(xv), 0); (hlo, hhi)), Unit{}))))

def refval.same_at(+ru: Qr.Rule, +two: U32, +t: Nat, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +at_i: U32, +m: Mm.Buffers, +m1: Mm.Buffers,
  h0: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(xv), 0),
  hsa: Gw.SameAt(m, m1, Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), hl: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank)))))) ->
  Gwq.RefVal(ru, two, Cd.Ref.local{t}, xv, top, cs, bank, pc_i, at_i, m1):
  (hlo0, hhi0) = h0
  (eq_lo, eq_hi) = hsa
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +h1 : W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(xv), 0) =
    (Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, St.At(Nat.add(t, fp))), Me.Read(m, 0, St.At(Nat.add(t, fp))), Some{U32.from_nat(xv)}, eq_lo, hlo0),
     Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, U32.add(St.At(Nat.add(t, fp)), 1)), Me.Read(m, 0, U32.add(St.At(Nat.add(t, fp)), 1)), Some{0}, eq_hi, hhi0))
  (O.Mode.local{}, ({==}, ({==},
    (((%St.at.place(t, fp) : My.Yes(My.Loads.in(two, _)); hl), (%St.at.place(t, fp) : O.Two(m1, 0, _, U32.from_nat(xv), 0); h1)), Unit{}))))

def refval.of_exp(+ru: Qr.Rule, e: Nt.Exp, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m1: Mm.Buffers, +pc_i: U32, +kc_i: U32, +at_i: U32, +extra: List<&2, Cd.Word32>,
  +eat: {U32.add(pc_i, at_i) == kc_i : U32},
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  rmx: Exq.RefMatch(ru, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), n, m, Fr.Fp(Fr.Depth(cs), top, bank), U32.from_nat(xv), 0),
  hk: De.Code(De.Link.words(Re.Pool(n, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), extra), n, Nil{}), m1, kc_i),
  +hi1: Sp.Inv5(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1),
  hsa: Gw.SameAt(m, m1, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))), +hlt: Li.Le(1n+Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +nv: Nat, hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}) ->
  Gwq.RefVal(ru, two, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), xv, top, cs, bank, pc_i, at_i, m1):
  match e ev rmx hk hv:
    case Nt.Exp.loc{+j} ev0 _ _ _:
      ((_, (+hr1, (_, (hloc1, _)))), _) = hi1
      +eget = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, j), Nt.Wds.get(vs, j), Some{Nt.Wd.num{xv}},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(vs, j), List.get(&2, Nt.Wd, vs, j), Rf.wds.get.eq(vs, j)), ev0)
      refval.local.of(ru, two, n, j, xv, top, cs, bank, pc_i, at_i, m1,
        St.word.get(vs, j, n, m1, 0, Fr.Fp(Fr.Depth(cs), top, bank), Nt.Wd.num{xv}, hloc1, eget),
        Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, j, Sp.inv.r4(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, K.le.trans(1n+j, Nv.Wds.length(vs), top, Ex.get.lt.len(vs, j, Nt.Wd.num{xv}, eget), K.le.trans(Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), top, K.le.succ(Nv.Wds.length(vs), Nv.Wds.length(vs), K.le.refl(Nv.Wds.length(vs))), hlt))))
    case Nt.Exp.reg{+i} ev0 _ _ hv0:
      ((_, (_, ((hregs1, _), _))), _) = hi1
      +eget = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, gs_r, i), Nt.Wds.get(gs_r, i), Some{Nt.Wd.num{xv}},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(gs_r, i), List.get(&2, Nt.Wd, gs_r, i), Rf.wds.get.eq(gs_r, i)), ev0)
      refval.reg.of(ru, two, n, i, xv, top, cs, bank, pc_i, at_i, m1,
        St.word.get(gs_r, i, n, m1, 0, 8n, Nt.Wd.num{xv}, hregs1, eget),
        Ms.reg.loads(two, i, hv0))
    case Nt.Exp.imm{+w} ev0 _ hk0 _:
      +ew : {w == Nt.Wd.num{xv} : Nt.Wd} = K.some.inj(Nt.Wd, w, Nt.Wd.num{xv}, ev0)
      %Equal.sym(Nt.Wd, w, Nt.Wd.num{xv}, ew) : Gwq.RefVal(ru, two, Cd.Wd.ref(_), xv, top, cs, bank, pc_i, at_i, m1)
      refval.const.of(ru, two, n, xv, top, cs, bank, pc_i, kc_i, at_i, extra, m1, eat,
        (%ew : De.Code(De.Link.words(Re.Pool(n, Cd.Wd.ref(_), extra), n, Nil{}), m1, kc_i); hk0))
    case Nt.Exp.load{_, _} _ rmx0 _ _:
      refval.same_at(ru, two, Nv.Wds.length(vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, Nv.Wds.length(vs), Sp.inv.r4(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), Sp.inv.room(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hsp, hlt))
    case Nt.Exp.field{_, _, _} _ rmx0 _ _:
      refval.same_at(ru, two, Nv.Wds.length(vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, Nv.Wds.length(vs), Sp.inv.r4(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), Sp.inv.room(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hsp, hlt))
    case Nt.Exp.byte{_, _} _ rmx0 _ _:
      refval.same_at(ru, two, Nv.Wds.length(vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, Nv.Wds.length(vs), Sp.inv.r4(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), Sp.inv.room(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hsp, hlt))
    case Nt.Exp.op{_, _, _} _ rmx0 _ _:
      refval.same_at(ru, two, Nv.Wds.length(vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, Nv.Wds.length(vs), Sp.inv.r4(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), Sp.inv.room(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hsp, hlt))
    case Nt.Exp.if{_, _, _, _, _} _ rmx0 _ _:
      refval.same_at(ru, two, Nv.Wds.length(vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, Nv.Wds.length(vs), Sp.inv.r4(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), Sp.inv.room(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hsp, hlt))

def xarg0.of_exp(+ru: Qr.Rule, +e: Nt.Exp, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +rmx: Exq.RefMatch(ru, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), n, m, Fr.Fp(Fr.Depth(cs), top, bank), U32.from_nat(xv), 0), +hlt: Li.Le(1n+Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +nv: Nat, +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}) ->
  Gwq.XArg0(ru, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), xv, n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m, pc, kc):
  +m1 => hk => hi1 => hsa =>
    refval.of_exp(ru, e, xv, n, top, two, ws, gs_r, pg, cap, ok, vs, cs, bank, m, m1, pc, kc, U32.sub(kc, pc), [Cd.Word32.k{65536}, Cd.Word32.k{0}],
      Bl.u32.sub.cancel(pc, kc), ev, rmx, hk, hi1, hsa, hlt, hsp, nv, hv)

def xarg1.of_exp(+ru: Qr.Rule, +e: Nt.Exp, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +rmx: Exq.RefMatch(ru, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), n, m, Fr.Fp(Fr.Depth(cs), top, bank), U32.from_nat(xv), 0), +hlt: Li.Le(1n+Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +nv: Nat, +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}) ->
  Gwq.XArg1(ru, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), xv, n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m, pc, kc):
  +pc1 = Gw.pc.step(1n, pc)
  +kc1 = Gw.Kc1(Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), pc, kc)
  +at1 = U32.add(U32.sub(kc1, pc1), 0)
  +eat : {U32.add(pc1, at1) == kc1 : U32} =
    Equal.trans(U32, U32.add(pc1, at1), U32.add(pc1, U32.sub(kc1, pc1)), kc1,
      Equal.cong(U32, U32, u => U32.add(pc1, u), at1, U32.sub(kc1, pc1), H.u32.add.zero(U32.sub(kc1, pc1))),
      Bl.u32.sub.cancel(pc1, kc1))
  +m1 => hk => hi1 => hsa =>
    refval.of_exp(ru, e, xv, n, top, two, ws, gs_r, pg, cap, ok, vs, cs, bank, m, m1, pc1, kc1, at1, Nil{}, eat, ev, rmx, hk, hi1, hsa, hlt, hsp, nv, hv)

def GrowStep5(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +gs_r: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  -mk: List<&2, Bool> -> Nt.Made) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks1 =>
    Sigma<&2, &1, Nt.Wd, w_out =>
      Sigma<&2, &1, List<&2, Nt.Wd>, ws2 =>
        Sigma<&2, &1, Nat, pg2 =>
          Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
            Ce.P2T(
              K.P2(Gw.GrantsKept(Sp.grants(io), gs2),
                K.P2(Ic.OpenAllTrue(Md.Says(most), Sp.grants(io), oks1),
                  Step5(ru, bound, n, top, ws2, gs_r, pg2, Nt.Wds.snoc(vs, w_out), cs, bank, r, c, m, acc, Sp.Streams{gs2, Sp.inputs(io), Sp.replies(io)}, most))),
              @+tail: List<&2, Bool> ->
                {mk(List.append(&2, Bool, oks1, tail)) == Nt.Made{w_out, Nt.State{ws2, gs_r, pg2, Md.Max(most), tail}} : Nt.Made})>>>>>

def Grow.Res(+ru: Qr.Rule, b: Bool, n: Re.Nums, top: Nat, two: U32, ws: List<&2, Nt.Wd>, gs: List<&2, Nt.Wd>, pg: Nat, cap: Nat, ok: List<&2, Bool>,
  vs: List<&2, Nt.Wd>, cs: List<&2, Fr.Saved>, bank: Bool, xv: Nat, c: Md.Cfg, m: Mm.Buffers, pc: U32, acc: U32,
  gs_h: List<&2, Maybe<&2, Nat>>, xs: Md.Bytes(), qs: Md.Bytes(), most: U32) -> Type:
  match b:
    case False{}: Gwq.GrowMemResult(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most)
    case True{}: Gwq.GrowFlatResult(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most)

def grow.in_split(+ru: Qr.Rule, +b: Bool, in_lim: Bool, grew: Bool, +b1: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xv: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +io: Sp.Streams, +most: U32,
  +ein: {Nat.is_le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), Md.Max(most)) == in_lim : Bool},
  +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  +hle_most: Bool.pick(Data, grew, Li.Le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), Md.Max(most)), Unit),
  hk_gr: Gw.GrantsKept(gs, Sp.grants(io)),
  og: Gw.OpenGrew(gs, Gw.Gb.pg(b, ws, pg), xv, most, grew),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc1, 48), kc2),
  st2: Gwq.StepP(ru, Nu.n23(), n, top, U32.from_nat(Nat.double(top)),
    Bool.pick(Nt.State, grew, Gw.Gb.st(b, ws, gs_r, pg, Md.Max(most), Nil{}, Nat.add(xv, Gw.Gb.pg(b, ws, pg))), Nt.State{ws, gs_r, pg, Md.Max(most), Nil{}}),
    Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{Gw.Gb.pg(b, ws, pg)}, Nt.Wd.none{})),
    cs, bank, Sure.Steps(ru, k1, c, most), m1, U32.add(pc1, 48), acc, io, most,
    m2 => K.P2(Gw.SizeBound(m2, Gw.Gb.buf(b), most), {W.Size(m2, Gw.Gb.obuf(b)) == W.Size(m1, Gw.Gb.obuf(b)) : Maybe<&2, U32>}))) ->
  GrowStep5(ru, Nat.add(b1, Nu.n23()), n, top, gs_r, vs, cs, bank, r, c, m, acc, Sp.Streams{gs, Sp.inputs(io), Sp.replies(io)}, most,
    oks => Own.Grow.made(b, ws, gs_r, pg, Md.Max(most), oks, xv)):
  match in_lim grew ein hle_most og st2:
    case False{} True{} hno hle _ _:
      K.ff(GrowStep5(ru, Nat.add(b1, Nu.n23()), n, top, gs_r, vs, cs, bank, r, c, m, acc, Sp.Streams{gs, Sp.inputs(io), Sp.replies(io)}, most,
        oks => Own.Grow.made(b, ws, gs_r, pg, Md.Max(most), oks, xv)),
        Equal.trans(Bool, False{}, Nat.is_le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), Md.Max(most)), True{},
          Equal.sym(Bool, Nat.is_le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), Md.Max(most)), False{}, hno), hle))
    case True{} +gr_b ein_b _ og_b Tuple{+k2, Tuple{+m2, Tuple{+hk2, Tuple{+s3_2, Tuple{sb2_2, Tuple{Tuple{hi2, r5_2}, Tuple{ex, at2}}}}}}}:
      +sp = Fr.Depth(cs)
      +two = U32.from_nat(Nat.double(top))
      +hsi2 = Own.grow.state_inv(b, gr_b, n, top, ws, gs_r, pg, vs, cs, bank, xv, m1, m2, most, hsi1, sb2_2, hi2, r5_2, ex)
      ([gr_b], (Bool.pick(Nt.Wd, gr_b, Nt.Wd.num{Gw.Gb.pg(b, ws, pg)}, Nt.Wd.none{}),
        (Bool.pick(List<&2, Nt.Wd>, gr_b, Own.Grow.ws_next(b, ws, xv), ws),
         (Bool.pick(Nat, gr_b, Own.Grow.pg_next(b, pg, xv), pg),
          (Sp.grants(io),
           ((hk_gr, (Own.grow.open_true(True{}, gr_b, gs, Gw.Gb.pg(b, ws, pg), xv, most, ein_b, og_b),
             (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2,
               (Ct.le.add(k1, b1, k2, Nu.n23(), hk1, hk2),
                (Kq.trans(m2, m1, m, s3_2, s3_1),
                 (Kq.block(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, hbr1),
                  (hsi2,
                   %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
                     Sp.InFrame(_, m2, U32.add(pc1, 48), sp, top, bank, two, acc, io);
                   at2)))))))))),
            +tail => Own.grow.made.eq(b, True{}, gr_b, ws, gs_r, pg, Md.Max(most), xv, tail, ein_b, Unit{})))))))
    case False{} False{} hno _ _ Tuple{+k2, Tuple{+m2, Tuple{+hk2, Tuple{+s3_2, Tuple{sb2_2, Tuple{Tuple{hi2, r5_2}, Tuple{ex, at2}}}}}}}:
      +sp = Fr.Depth(cs)
      +two = U32.from_nat(Nat.double(top))
      +hsi2 = Own.grow.state_inv(b, False{}, n, top, ws, gs_r, pg, vs, cs, bank, xv, m1, m2, most, hsi1, sb2_2, hi2, r5_2, ex)
      (Nil{}, (Nt.Wd.none{}, (ws, (pg, (Sp.grants(io),
        ((hk_gr, (Own.open_all_true.nil(most, gs),
          (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2,
            (Ct.le.add(k1, b1, k2, Nu.n23(), hk1, hk2),
             (Kq.trans(m2, m1, m, s3_2, s3_1),
              (Kq.block(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, hbr1),
               (hsi2,
                %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
                  Sp.InFrame(_, m2, U32.add(pc1, 48), sp, top, bank, two, acc, io);
                at2)))))))))),
         +tail => Own.grow.made.eq(b, False{}, False{}, ws, gs_r, pg, Md.Max(most), xv, tail, hno, {==})))))))

def grow.on_out(+ru: Qr.Rule, b: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x: Cd.Ref, +xv: Nat, +t: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hfx: {N.fits(Nu.n32(), xv) == True{} : Bool}, +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +hmost: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +some: {Bool.or(Re.Nums.has_host(n), Nat.is_lt(0n, xv)) == True{} : Bool},
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs, pg, Md.Max(most), vs, cs, bank, m, most),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), acc, io),
  hx0: Gwq.XArg0(ru, x, xv, n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs, pg, Md.Max(most), Nil{}}, vs, cs, bank, m, pc, kc),
  hx1: Gwq.XArg1(ru, x, xv, n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs, pg, Md.Max(most), Nil{}}, vs, cs, bank, m, pc, kc),
  r: Cd.Out, hb: Bl.Block(Gw.Out.xs(Cd.Grow.put(Gw.Gb.buf(b), x, Nv.Wds.length(vs), t, r)), n, m, pc, kc)) ->
  Grow.Res(ru, b, n, top, U32.from_nat(Nat.double(top)), ws, gs, pg, Md.Max(most), Nil{}, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match b r hb:
    case False{} Cd.Out{+rc, +rtop, +rxs} hb0:
      +two = U32.from_nat(Nat.double(top))
      Gwq.grow.mem(ru, n, top, two, ws, gs, pg, Md.Max(most), Nil{}, vs, cs, bank, x, xv, t, rc, rtop, rxs,
        c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hfx,
        Ic.state_inv.gs8(n, top, two, ws, gs, pg, Md.Max(most), vs, cs, bank, m, most, hsi1), hdt, ht_hi, hsp, hmost, some,
        Ic.state_inv.sb1(n, top, two, ws, gs, pg, Md.Max(most), vs, cs, bank, m, most, hsi1),
        Own.state_inv.inv5(n, top, two, ws, gs, pg, Md.Max(most), vs, cs, bank, m, most, hsi1),
        (%Equal.sym(U32, 1, Gw.Gb.buf(False{}), Gw.gb.buf.mem()) : Bl.Block(Gw.Out.xs(Cd.Grow.put(_, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc); hb0), hat, hx0, hx1)
    case True{} Cd.Out{+rc, +rtop, +rxs} hb0:
      +two = U32.from_nat(Nat.double(top))
      Gwq.grow.flat(ru, n, top, two, ws, gs, pg, Md.Max(most), Nil{}, vs, cs, bank, x, xv, t, rc, rtop, rxs,
        c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
        Ic.state_inv.pg1(n, top, two, ws, gs, pg, Md.Max(most), vs, cs, bank, m, most, hsi1), hfx,
        Ic.state_inv.gs8(n, top, two, ws, gs, pg, Md.Max(most), vs, cs, bank, m, most, hsi1), hdt, ht_hi, hsp, hmost, some,
        Ic.state_inv.sb2(n, top, two, ws, gs, pg, Md.Max(most), vs, cs, bank, m, most, hsi1),
        Own.state_inv.inv5(n, top, two, ws, gs, pg, Md.Max(most), vs, cs, bank, m, most, hsi1),
        (%Equal.sym(U32, 2, Gw.Gb.buf(True{}), Gw.gb.buf.flat()) : Bl.Block(Gw.Out.xs(Cd.Grow.put(_, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc); hb0), hat, hx0, hx1)

def step.grow.pack(+ru: Qr.Rule, b: Bool, +b1: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xv: Nat, +rx: Cd.Ref, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  pbr: Sigma<&2, &2, U32, kc2 => Bl.Block(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(Gw.Gb.buf(b), rx, Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r)), Cd.Out.count(r)), kc2)>,
  gr: Grow.Res(ru, b, n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, xv,
    Sure.Steps(ru, k1, c, most), m1, pc1, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most)) ->
  GrowStep5(ru, Nat.add(b1, Nu.n23()), n, top, gs_r, vs, cs, bank, r, c, m, acc, io, most,
    oks => Own.Grow.made(b, ws, gs_r, pg, Md.Max(most), oks, xv)):
  match b pbr gr:
    case False{} Tuple{+kc2, hbr_jt} Tuple{+grew, Tuple{+asked, Tuple{hle_most, Tuple{hk_gr, Tuple{og, st2}}}}}:
      +t = Nv.Wds.length(vs)
      +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.grants(io))
      grow.in_split(ru, False{}, Nat.is_le(Nat.add(xv, pg), Md.Max(most)), grew, b1, n, top, ws, gs_r, pg, vs, cs, bank, xv, r, c, k1, m, m1, pc1, kc2, acc, Sp.grants(io), Sp.Streams{gs_out, Sp.inputs(io), Sp.replies(io)}, most,
        {==}, hk1, s3_1, hle_most, hk_gr, og, hsi1,
        Own.block.norm.pc(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(1, rx, t, 1n+t, r)), Cd.Out.count(r)), U32.add(pc1, 48), kc2,
          Own.jump_target.grow.out(pc1, 1, rx, t, 1n+t, r), hbr_jt), st2)
    case True{} Tuple{+kc2, hbr_jt} Tuple{+grew, Tuple{+asked, Tuple{hle_most, Tuple{hk_gr, Tuple{og, st2}}}}}:
      +t = Nv.Wds.length(vs)
      +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.grants(io))
      grow.in_split(ru, True{}, Nat.is_le(Nat.add(xv, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), Md.Max(most)), grew, b1, n, top, ws, gs_r, pg, vs, cs, bank, xv, r, c, k1, m, m1, pc1, kc2, acc, Sp.grants(io), Sp.Streams{gs_out, Sp.inputs(io), Sp.replies(io)}, most,
        {==}, hk1, s3_1, hle_most, hk_gr, og, hsi1,
        Own.block.norm.pc(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(2, rx, t, 1n+t, r)), Cd.Out.count(r)), U32.add(pc1, 48), kc2,
          Own.jump_target.grow.out(pc1, 2, rx, t, 1n+t, r), hbr_jt), st2)

def step.grow.of(+ru: Qr.Rule, +b: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +xv: Nat, +r: Cd.Out, +o: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hmost: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +asked: {Va.Exp.is_asked(Re.Nums.has_host(n), e) == True{} : Bool}, +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +nv: Nat, +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  +eo: {o == Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r) : Cd.Out},
  ne: Exq.NeedRes(ru, e, False{}, Nv.Wds.length(vs), o,
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, Nt.Wd.num{xv}, Ex.Exp.budget(e), c, m, pc, acc, io, most)) ->
  GrowStep5(ru, Nat.add(Ex.Exp.budget(e), Nu.n23()), n, top, gs_r, vs, cs, bank, r, c, m, acc, io, most,
    oks => Own.Grow.made(b, ws, gs_r, pg, Md.Max(most), oks, xv)):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (+rw, (rmx1, (_, (_, (_, (_, (_, (+htr1, (+hb1, at1)))))))))))))))))))) = ne
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +rx = Cd.Exp.ref(e, False{}, t)
  +g0 = Cd.Grow.put(Gw.Gb.buf(b), rx, t, 1n+t, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t, o)), Cd.Out.count(o))
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +rmx_u : Exq.RefMatch(ru, rx, n, m1, fp, U32.from_nat(xv), 0) =
    (%Own.wd.num.lo(n, xv, xl, xh, rw) : Exq.RefMatch(ru, rx, n, m1, fp, _, 0);
     %Own.wd.num.hi(n, xv, xl, xh, rw) : Exq.RefMatch(ru, rx, n, m1, fp, xl, _); rmx1)
  +ht_hi = K.le.trans(2n+1n+t, Ex.Out.top(g0), top,
    K.p2.fst(Li.Le(2n+1n+t, Ex.Out.top(g0)), K.P2(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(r), Ex.Out.top(g0))), Own.out.top.grow.ge(Gw.Gb.buf(b), rx, t, 1n+t, r)),
    Own.out.top.le.cast(o, g0, top, eo, htr1))
  step.grow.pack(ru, b, Ex.Exp.budget(e), n, top, ws, gs_r, pg, vs, cs, bank, xv, rx, r, c, k1, m, m1, pc1, acc, io, most, hk1, s3_1, hsi1,
    Own.peel.grow(Gw.Gb.buf(b), rx, t, 1n+t, r)(n)(m1)(pc1)(kc1)(Own.block.cast.out(o, g0, n, m1, pc1, kc1, eo, hb1)),
    grow.on_out(ru, b, n, top, ws, gs_r, pg, vs, cs, bank, rx, xv, 1n+t,
      Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most,
      Own.wd.num.fits32(n, xv, xl, xh, rw), K.le.refl(1n+t), ht_hi, hsp, hmost, Own.asked.some(Re.Nums.has_host(n), e, xv, vs, ws, gs_r, pg, asked, Tz.plain(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg, Nt.Wd.num{xv}, ev)), hsi1, at1,
      xarg0.of_exp(ru, e, xv, n, top, two, ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, m1, pc1, kc1, ev, rmx_u, K.le.trans(1n+t, 3n+t, top, Li.le([t], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Unit{}, {==}), ht_hi), hsp, nv, hv),
      xarg1.of_exp(ru, e, xv, n, top, two, ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, m1, pc1, kc1, ev, rmx_u, K.le.trans(1n+t, 3n+t, top, Li.le([t], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Unit{}, {==}), ht_hi), hsp, nv, hv),
      r, Own.block.cast.out.gw(o, g0, n, m1, pc1, kc1, eo, hb1)))

def step.grow.any(+ru: Qr.Rule, +b: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +xv: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hmost: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +asked: {Va.Exp.is_asked(Re.Nums.has_host(n), e) == True{} : Bool}, +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}, +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), acc, io)) ->
  Ce.P2T(Own.InstrWordsOk(Ex.Out.xs(r), n),
    GrowStep5(ru, Nat.add(Ex.Exp.budget(e), Nu.n23()), n, top, gs_r, vs, cs, bank, r, c, m, acc, io, most,
      oks => Own.Grow.made(b, ws, gs_r, pg, Md.Max(most), oks, xv))):
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +g0 = Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, t), t, 1n+t, r)
  +sc = Own.need.ok.grow(Gw.Gb.buf(b), e, t, r, n, nv, hbool, hv, hiw)
  (K.p2.snd(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc),
   step.grow.of(ru, b, n, top, ws, gs_r, pg, vs, cs, bank, e, xv, r, g0, c, m, pc, acc, io, most, hmost, asked, hsp, nv, hv, ev, hsi, {==},
     exp.need.of_code(ru, e, False{}, t, g0, n, top, two, ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, Nt.Wd.num{xv}, c, m, pc, kc, acc, io, most, nv,
       Ic.state_inv.gs8(n, top, two, ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, K.p2.fst(Ex.ExpOk(Own.ScrubExp(e), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc), ev,
       Ic.state_inv.inv(n, top, two, ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb, at)))

def step.grow(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +xv: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hmost: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +asked: {Va.Exp.is_asked(Re.Nums.has_host(n), e) == True{} : Bool}, +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(1, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}, +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(1, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(1, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  Ce.P2T(Own.InstrWordsOk(Ex.Out.xs(r), n),
    GrowStep5(ru, Nat.add(Ex.Exp.budget(e), Nu.n23()), n, top, gs_r, vs, cs, bank, r, c, m, acc, Sp.Streams{gs, xs, qs}, most,
      oks => Nt.State.grow(Nt.State{ws, gs_r, pg, Md.Max(most), oks}, xv))):
  step.grow.any(ru, False{}, n, top, ws, gs_r, pg, vs, cs, bank, e, xv, r, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv, hmost, asked, hvs_top, htop_o, hsp, hbool, hu, hv, ev, hiw, hsi, hb, at)

def step.flat_grow(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +xv: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hmost: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +asked: {Va.Exp.is_asked(Re.Nums.has_host(n), e) == True{} : Bool}, +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(2, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}, +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(2, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, False{}, Nv.Wds.length(vs), Cd.Grow.put(2, Cd.Exp.ref(e, False{}, Nv.Wds.length(vs)), Nv.Wds.length(vs), 1n+Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  Ce.P2T(Own.InstrWordsOk(Ex.Out.xs(r), n),
    GrowStep5(ru, Nat.add(Ex.Exp.budget(e), Nu.n23()), n, top, gs_r, vs, cs, bank, r, c, m, acc, Sp.Streams{gs, xs, qs}, most,
      oks => Nt.State.flat.grow(Nt.State{ws, gs_r, pg, Md.Max(most), oks}, xv))):
  step.grow.any(ru, True{}, n, top, ws, gs_r, pg, vs, cs, bank, e, xv, r, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, nv, hmost, asked, hvs_top, htop_o, hsp, hbool, hu, hv, ev, hiw, hsi, hb, at)

def fields_steps.eq(+ru: Qr.Rule, es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  hev: ExpsEval(ru, es, vals, vs, ws, gs_r, pg)) -> {Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat}:
  match es vals hev:
    case Nil{} Nil{} _:
      {==}
    case Con{_, Nil{}} Con{_, Nil{}} _:
      {==}
    case Con{_, Con{_, er}} Con{_, Con{_, vr}} Tuple{_, Tuple{_, hr}}:
      Equal.cong(Nat, Nat, k => 1n+k, Ce.FieldsSteps(vr), Own.FieldsStepsExp(er), fields_steps.eq(ru, er, vr, vs, ws, gs_r, pg, hr))
    case Nil{} Con{_, _} hf:
      Empty.absurd({Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat}, hf)
    case Con{_, _} Nil{} hf:
      Empty.absurd({Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat}, hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} Tuple{_, hf}:
      Empty.absurd({Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat}, hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} Tuple{_, hf}:
      Empty.absurd({Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat}, hf)

def ref.match.same_above6(+ru: Qr.Rule, r: Cd.Ref, +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool,
  +xl: U32, +xh: U32, +hlv: {Cd.Ref.leaves(r) == True{} : Bool},
  hr0: Fr.Room(m0, top), +hsp: Li.Le(1n+sp, Nu.n16()), rbr: Ex.RefBound(r, top),
  sa6: Ce.SameAbove6(m0, m1), rm: Exq.RefMatch(ru, r, n, m0, Fr.Fp(sp, top, bank), xl, xh)) ->
  Exq.RefMatch(ru, r, n, m1, Fr.Fp(sp, top, bank), xl, xh):
  match r hlv rbr rm:
    case Cd.Ref.local{+i} _ hlt Tuple{hlo, hhi}:
      +fp = Fr.Fp(sp, top, bank)
      +k = Nat.add(i, fp)
      +hlt_end : Li.Le(1n+k, Fr.Frame.end(top)) =
        (%K.add.comm(fp, i) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, i, hsp, hlt))
      +hfk = Fr.room.fits(m0, top, k, hr0, hlt_end)
      +hge6 = Li.le([i, fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
      +pr = Ce.same_above6.read(m0, m1, k, hfk, hge6, sa6)
      (Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, St.At(k)), Me.Read(m0, 0, St.At(k)), Some{xl},
         K.p2.fst({Me.Read(m1, 0, St.At(k)) == Me.Read(m0, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(m1, 0, U32.add(St.At(k), 1)) == Me.Read(m0, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}, pr), hlo),
       Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, U32.add(St.At(k), 1)), Me.Read(m0, 0, U32.add(St.At(k), 1)), Some{xh},
         K.p2.snd({Me.Read(m1, 0, St.At(k)) == Me.Read(m0, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(m1, 0, U32.add(St.At(k), 1)) == Me.Read(m0, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}, pr), hhi))
    case Cd.Ref.const{_, _} _ _ rm0:
      rm0
    case Cd.Ref.cell{+j, +i} hf _ _:
      K.ff(Exq.RefMatch(ru, Cd.Ref.cell{j, i}, n, m1, Fr.Fp(sp, top, bank), xl, xh), hf)
    case Cd.Ref.reg{_} _ _ Tuple{+k, Tuple{er, Tuple{+hk8, Tuple{hlo, hhi}}}}:
      +slot = Nat.add(k, 8n)
      +hfk = N.fits.le(Nu.n31(), slot, Nu.n32(), Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{Nu.n32()}, (Va.small(k, hk8), Unit{}), {==}), {==})
      +hge6 = Li.le([k], [], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Unit{}, {==})
      +pr = Ce.same_above6.read(m0, m1, slot, hfk, hge6, sa6)
      (k, (er, (hk8,
        (Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, St.At(slot)), Me.Read(m0, 0, St.At(slot)), Some{xl},
           K.p2.fst({Me.Read(m1, 0, St.At(slot)) == Me.Read(m0, 0, St.At(slot)) : Maybe<&2, U32>}, {Me.Read(m1, 0, U32.add(St.At(slot), 1)) == Me.Read(m0, 0, U32.add(St.At(slot), 1)) : Maybe<&2, U32>}, pr), hlo),
         Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, U32.add(St.At(slot), 1)), Me.Read(m0, 0, U32.add(St.At(slot), 1)), Some{xh},
           K.p2.snd({Me.Read(m1, 0, St.At(slot)) == Me.Read(m0, 0, St.At(slot)) : Maybe<&2, U32>}, {Me.Read(m1, 0, U32.add(St.At(slot), 1)) == Me.Read(m0, 0, U32.add(St.At(slot), 1)) : Maybe<&2, U32>}, pr), hhi)))))
    case Cd.Ref.any{} _ _ _:
      Unit{}

def decode.new(+ru: Qr.Rule, +two: U32, +t: Nt.Cell, +len_es: Nat, +len_vals: Nat, +d_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +ws1: List<&2, Lo.Low>, +pc: U32, +kc: U32, +fp: Nat,
  +elen: {len_vals == len_es : Nat},
  +s3: Kq.Same3(m0, m1), +lw: Lo.Lows(ws1, m1, m2),
  +hb: Bl.Block(Ex.Out.xs(Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(t, False{}, True{})}, d_loc, r)), n, m0, pc, kc)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 49, 0, U32.from_nat(d_loc), Cd.Cell.asks(t), 0, Cd.Low8(len_vals), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))):
  +rx = Cd.Const(Cd.Cell.asks(t), 0)
  +ry : Cd.Ref = Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(t, False{}, True{})}
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.new{}, rx, ry, 0, Cd.Word32.k{U32.from_nat(d_loc)}}
  +e_g = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(Cd.Give(Ma.Op.new{}, rx, ry, d_loc, r)),
    Ex.Out.xs(Cd.Put(Ma.Op.new{}, rx, ry, d_loc, r)), Con{ins0, Ex.Out.xs(r)},
    Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, rx, ry, d_loc, r), d_loc), Ex.out.xs.ins(r, ins0))
  +hb0 : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m0, pc, kc) = (%e_g : Bl.Block(_, n, m0, pc, kc); hb)
  +s3_02 = Kq.trans(m2, m1, m0, Kq.low(ws1, m1, m2, lw), s3)
  +rmx : Exq.RefMatch(ru, rx, n, m2, fp, Cd.Cell.asks(t), 0) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{Cd.Cell.asks(t)}), Cd.Cell.asks(t), Ex.number.k(n, Cd.Cell.asks(t))),
     Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0)))
  +rmy : Exq.RefMatch(ru, ry, n, m2, fp, Cd.Low8(len_es), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{Cd.Low8(len_es)}), Cd.Low8(len_es), Ex.number.k(n, Cd.Low8(len_es))), {==})
  %Equal.sym(Nat, len_vals, len_es, elen) : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 49, 0, U32.from_nat(d_loc), Cd.Cell.asks(t), 0, Cd.Low8(_), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))
  %Ex.number.k(n, U32.from_nat(d_loc)) : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 49, 0, _, Cd.Cell.asks(t), 0, Cd.Low8(len_es), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))
  decode.ins.two(ru, two, Ma.Op.new{}, rx, ry, Cd.Word32.k{U32.from_nat(d_loc)}, Ex.Out.xs(r), n, m2, pc, kc, fp,
    Cd.Cell.asks(t), 0, Cd.Low8(len_es), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), Unit{}, Unit{}, Unit{}, rmx, rmy, Unit{}, Unit{},
    Kq.block(Con{ins0, Ex.Out.xs(r)}, n, m0, m2, pc, kc, s3_02, hb0))

def reg8.ref_match(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>,
  +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m)) ->
  Exq.RefMatch(ru, Cd.Ref.reg{8}, n, m, Fr.Fp(Fr.Depth(cs), top, bank), Cd.Low8(h), U32.shrn(U32.from_nat(h), Nu.n29())):
  (_, (_, ((((+lo8, (+hi8, (+hr8, h8))), _), _), _))) = hi
  +elo8 = Own.wd.adr.lo(n, h, lo8, hi8, hr8)
  +ehi8 = Equal.trans(U32, hi8, Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(h), Nu.n29())}), U32.shrn(U32.from_nat(h), Nu.n29()),
    K.p2.snd({lo8 == Re.Number(n, Cd.Word32.k{Cd.Low8(h)}) : U32}, {hi8 == Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(h), Nu.n29())}) : U32},
      K.p2.snd(Re.Ok(n, Nt.Wd.adr{h}), K.P2({lo8 == Re.Number(n, Cd.Word32.k{Cd.Low8(h)}) : U32}, {hi8 == Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(h), Nu.n29())}) : U32}), hr8)),
    Ex.number.k(n, U32.shrn(U32.from_nat(h), Nu.n29())))
  +hh0 : W.Holds(m, 0, St.At(8n), Cd.Low8(h), U32.shrn(U32.from_nat(h), Nu.n29())) =
    (%elo8 : W.Holds(m, 0, St.At(8n), _, U32.shrn(U32.from_nat(h), Nu.n29())); %ehi8 : W.Holds(m, 0, St.At(8n), lo8, _); h8)
  (0n, ({==}, ({==}, hh0)))

def step.cell.q0.step2(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Kq.Same3(m, m1),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  +hut_x: Li.Le(Cd.Exp.next(x, False{}, Nv.Wds.length(vs)), top),
  hrx: Re.Is(n, wx, xl, xh),
  +rmx1: Exq.RefMatch(ru, Cd.Exp.ref(x, False{}, Nv.Wds.length(vs)), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, False{}, Nv.Wds.length(vs)), Cd.Exp.next(x, False{}, Nv.Wds.length(vs))),
  +nax: Ex.NotAny(Cd.Exp.ref(x, False{}, Nv.Wds.length(vs))),
  +hlvx: {Cd.Ref.leaves(Cd.Exp.ref(x, False{}, Nv.Wds.length(vs))) == True{} : Bool},
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most),
  ne: Exq.NeedRes(ru, y, True{}, Cd.Exp.next(x, False{}, Nv.Wds.length(vs)),
    Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, Cd.Exp.next(x, False{}, Nv.Wds.length(vs))), Cd.Ref.any{}, 1n,
      Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, Nv.Wds.length(vs)), 0n,
        Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, Nv.Wds.length(vs), r))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, 4294967295, io, most), +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (+hry, (+rmy2, (+rby, (+nay, (_, (_, (+hut_y, (+htr2, (+hb2, at2)))))))))))))))))))) = ne
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, False{}, t)
  +rx = Cd.Exp.ref(x, False{}, t)
  +ry = Cd.Exp.ref(y, True{}, u)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
  +r_st = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0n, gnew)
  +r_ce = Cd.Put(Ma.Op.cell{}, ry, Cd.Ref.any{}, 1n, r_st)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, True{}, u, r_ce)), Cd.Out.count(r_ce))
  +i_ce : Cd.Instr = Cd.Instr{Ma.Op.cell{}, ry, Cd.Ref.any{}, 0, Cd.Word32.k{1}}
  +i_st : Cd.Instr = Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0, Cd.Word32.k{0}}
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}}
  +hb_ce : Bl.Block(Con{i_ce, Ex.Out.xs(r_st)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r_st, i_ce) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +kc_st = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(ry, U32.sub(kc2, pc2)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(ry, U32.sub(kc2, pc2)))))))
  +hb_st0 = Own.block.tail(Ma.Op.cell{}, ry, Cd.Ref.any{}, 0, Cd.Word32.k{1}, Ex.Out.xs(r_st), n, m2, pc2, kc2, hb_ce)
  +hb_st : Bl.Block(Con{i_st, Ex.Out.xs(gnew)}, n, m2, U32.add(pc2, 4), kc_st) = (%Ex.out.xs.ins(gnew, i_st) : Bl.Block(_, n, m2, U32.add(pc2, 4), kc_st); hb_st0)
  +kc_nw = U32.add(kc_st, Bl.Mode.consts(Cd.Ref.mode(Cd.Ref.reg{8}, U32.sub(kc_st, U32.add(pc2, 4))), Cd.Ref.mode(rx, U32.add(U32.sub(kc_st, U32.add(pc2, 4)), Cd.Mode.size(Cd.Ref.mode(Cd.Ref.reg{8}, U32.sub(kc_st, U32.add(pc2, 4))))))))
  +hb_nw0 = Own.block.tail(Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m2, U32.add(pc2, 4), kc_st, hb_st)
  +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew), Ex.Out.xs(Cd.Put(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r), t), Ex.out.xs.ins(r, i_nw))
  +hb_nw1 : Bl.Block(Con{i_nw, Ex.Out.xs(r)}, n, m2, U32.add(U32.add(pc2, 4), 4), kc_nw) = (%e_nw : Bl.Block(_, n, m2, U32.add(U32.add(pc2, 4), 4), kc_nw); hb_nw0)
  +epc8 : {U32.add(U32.add(pc2, 4), 4) == U32.add(pc2, 8) : U32} =
    Gr.eq([], [pc2], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{4n}}}, Gr.G.n{Li.E.k{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{8n}}}, {==})
  +epc12 : {U32.add(U32.add(pc2, 8), 4) == U32.add(pc2, 12) : U32} =
    Gr.eq([], [pc2], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{8n}}}, Gr.G.n{Li.E.k{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{12n}}}, {==})
  +hb_nw : Bl.Block(Ex.Out.xs(gnew), n, m2, U32.add(pc2, 8), kc_nw) = (%epc8 : Bl.Block(Ex.Out.xs(gnew), n, m2, _, kc_nw); hb_nw0)
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(Cd.Const(16, 0), U32.sub(kc_nw, U32.add(pc2, 8))), Cd.Ref.mode(Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, U32.add(U32.sub(kc_nw, U32.add(pc2, 8)), Cd.Mode.size(Cd.Ref.mode(Cd.Const(16, 0), U32.sub(kc_nw, U32.add(pc2, 8))))))))
  +hb_r0 = Own.block.tail(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m2, U32.add(pc2, 8), kc_nw, (%epc8 : Bl.Block(Con{i_nw, Ex.Out.xs(r)}, n, m2, _, kc_nw); hb_nw1))
  +hbr2 : Bl.Block(Ex.Out.xs(r), n, m2, U32.add(pc2, 12), kc_r) = (%epc12 : Bl.Block(Ex.Out.xs(r), n, m2, _, kc_r); hb_r0)
  +hsi2 = Own.state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Sp.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2)
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(r), Ex.Out.top(gnew)), Own.out.top.give.ge(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r))
  +er_top = Equal.trans(Nat, Ex.Out.top(r_ce), Ex.Out.top(r_st), Ex.Out.top(gnew), Ex.out.top.ins(r_st, i_ce), Ex.out.top.ins(gnew, i_st))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%er_top : Li.Le(_, top); htr2))
  +rmx2 = Exq.ref.match.keep_below(ru, rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +rbx_top = Own.ref_bound.mono(rx, u, top, hut_x, rbx)
  +rby_top = Own.ref_bound.mono(ry, Cd.Exp.next(y, True{}, u), top, hut_y, rby)
  +hcomp_y = Exq.compat.any.r(ru, ry, n, m2, fp, yl, yh, rmy2)
  +hcomp_x = Exq.compat.leaves.l(ru, Cd.Ref.reg{8}, rx, n, m2, fp, xl, xh, {==}, rmx2)
  +hreg8_2 = reg8.ref_match(ru, n, top, two, ws, h, gs_rest, pg, Md.Max(most), Nil{}, vs, cs, bank, m2, hi2)
  +k12 = Nat.add(k1, k2)
  +s3_12 = Kq.trans(m2, m1, m, s3_2, s3_1)
  +at2p : Sp.At(Sure.Steps(ru, k12, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, io) =
    (%Equal.sym(Md.Cfg, Sure.Steps(ru, k12, c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) : Sp.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, io); at2)
  step5.of_cells(ru, Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), 6n, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)),
    n, top, ws, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, r, c, k12, m, m2, U32.add(pc2, 12), kc_r, 4294967295, io, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{6n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{6n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, Own.mem.get.put.gt1([wx, wy], ws, h, hgt1),
    Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), hsi2, hbr2,
    Ceq.cell.q0.step(ru, n, top, two, ws, h, gs_rest, pg, Md.Max(most), Nil{}, vs, cs, bank,
      wx, xl, xh, wy, Own.InsE(ry, Cd.Ref.any{}, pc2, kc2), yl, yh, Own.InsW0(Ma.Op.cell{}, ry, pc2, kc2), Own.InsW1(ry, pc2, kc2), 0,
      Sure.Steps(ru, k12, c, most), m2, pc2, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2),
      hvs_top, hsp, hgt1, hlen, Own.state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2),
      hfy, hrx, hry, Own.state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, 1) : Mt.Ins(two, Qr.Rule.zo(ru), m3, pc2, U32.from_nat(fp), 59, Own.InsE(ry, Cd.Ref.any{}, pc2, kc2), _, yl, yh, Own.InsW0(Ma.Op.cell{}, ry, pc2, kc2), Own.InsW1(ry, pc2, kc2));
         decode.ins.one(ru, two, Ma.Op.cell{}, ry, Cd.Word32.k{1}, Ex.Out.xs(r_st), n, m3, pc2, kc2, fp, yl, yh, nay, hcomp_y,
           Exq.ref.match.low(ru, ry, n, ws3, m2, m3, sp, top, bank, yl, yh, lw, hr2, hsp, rby_top, rmy2), Ex.ref.may(two, ry, m2, top, sp, bank, Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, rby_top),
           Kq.block(Con{i_ce, Ex.Out.xs(r_st)}, n, m2, m3, pc2, kc2, Kq.low(ws3, m2, m3, lw), hb_ce))),
      +m3 => +s3_23 => +sa6_23 => +ws3 => +m4 => +lw =>
        +sa6_24 = Ce.same_above6.trans(m2, m3, m4, sa6_23, Ce.same_above6.low(ws3, m3, m4, lw))
        +s3_24 = Kq.trans(m4, m3, m2, Kq.low(ws3, m3, m4, lw), s3_23)
        (%Own.ins_e.reg_leaves(8, rx, U32.add(pc2, 4), kc_st, hlvx) : Mt.Ins(two, Qr.Rule.zo(ru), m4, U32.add(pc2, 4), U32.from_nat(fp), 55, _, 0, Cd.Low8(h), U32.shrn(U32.from_nat(h), Nu.n29()), xl, xh);
         %Ex.number.k(n, 0) : Mt.Ins(two, Qr.Rule.zo(ru), m4, U32.add(pc2, 4), U32.from_nat(fp), 55, Own.InsE(Cd.Ref.reg{8}, rx, U32.add(pc2, 4), kc_st), _, Cd.Low8(h), U32.shrn(U32.from_nat(h), Nu.n29()), xl, xh);
         decode.ins.two(ru, two, Ma.Op.store{}, Cd.Ref.reg{8}, rx, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m4, U32.add(pc2, 4), kc_st, fp,
           Cd.Low8(h), U32.shrn(U32.from_nat(h), Nu.n29()), xl, xh, Unit{}, nax, hcomp_x,
           ref.match.same_above6(ru, Cd.Ref.reg{8}, n, m2, m4, sp, top, bank, Cd.Low8(h), U32.shrn(U32.from_nat(h), Nu.n29()), {==}, hr2, hsp, Unit{}, sa6_24, hreg8_2),
           ref.match.same_above6(ru, rx, n, m2, m4, sp, top, bank, xl, xh, hlvx, hr2, hsp, rbx_top, sa6_24, rmx2), Unit{}, Ex.ref.may(two, rx, m2, top, sp, bank, Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, rbx_top),
           Kq.block(Con{i_st, Ex.Out.xs(gnew)}, n, m2, m4, U32.add(pc2, 4), kc_st, s3_24, hb_st))),
      +m3 => +s3_23 => +ws3 => +m4 => +lw =>
        decode.new(ru, two, Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, 2n, t, r, n, m2, m3, m4, ws3, U32.add(pc2, 8), kc_nw, fp, {==}, s3_23, lw, hb_nw), hz))

def step.cell.q0.step1(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool}, +hoky: Ex.ExpOk(Own.ScrubExp(y), n),
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  nx: Exq.NeedRes(ru, x, False{}, Nv.Wds.length(vs),
    Cd.Exp.need(y, True{}, Cd.Exp.next(x, False{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, Cd.Exp.next(x, False{}, Nv.Wds.length(vs))), Cd.Ref.any{}, 1n,
        Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, Nv.Wds.length(vs)), 0n,
          Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, Nv.Wds.length(vs), r)))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, 4294967295, io, most), +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (hrx, (rmx1, (+rbx, (+nax, (+hlvx, (+htu, (+hut_x, (+htr1, (+hb1, at1)))))))))))))))))))) = nx
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, False{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
  +r_ce = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, t), 0n, gnew))
  +r1 = Cd.Exp.need(y, True{}, u, r_ce)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.cell.q0.step2(ru, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, xl, xh, r, c, k1, m, m1, pc1, io, most,
    hk1, s3_1, hsp, hgt1, hlen, hfy, hut_x, hrx, rmx1, rbx, nax, hlvx, hsi1,
    exp.need.of_code(ru, y, True{}, u, r_ce, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}, vs, cs, bank, wy,
      Sure.Steps(ru, k1, c, most), m1, pc1, kc1, 4294967295, io, most, nv,
      Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1),
      htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1), hz)

def step.cell.q0(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Pf.CellFieldsQ0(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsQ0(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Pf.CellFieldsQ0(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io), +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
      Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
      cs, bank, r, c, m, 4294967295, io, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, False{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
  +r1 = Cd.Exp.need(y, True{}, u, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, t), 0n, gnew)))
  +sc = Own.need.ok.cell.q0(x, y, t, r, n, nv, hbool, hvx, hvy, hiw)
  +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +hoky = K.p2.fst(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc1)
  +hiw_r = K.p2.snd(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(r), n), sc1)
  (hiw_r,
   step.cell.q0.step1(ru, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, io, most, nv,
     hsp, hbool, hu, hvy, hoky, evy, hgt1, hlen, hfy, hsi,
     exp.need.of_code(ru, x, False{}, t, r1, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, 4294967295, io, most, nv,
       Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hvx, hokx, evx,
       Ic.state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb, at), hz))

def step.cell.two.step2(+ru: Qr.Rule, +ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Kq.Same3(m, m1),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), [wx, wy]),
  +hut_x: Li.Le(Cd.Exp.next(x, True{}, Nv.Wds.length(vs)), top),
  +hrx : Re.Is(n, wx, xl, xh),
  +rmx1: Exq.RefMatch(ru, Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs))),
  +nax: Ex.NotAny(Cd.Exp.ref(x, True{}, Nv.Wds.length(vs))),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most),
  ne: Exq.NeedRes(ru, y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs))), 0n,
      Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, 4294967295, io, most), +hq: {Qo.Cell.ok(ru, ct, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (+hry, (+rmy2, (+rby, (+nay, (+hlvy, (_, (+hut_y, (+htr2, (+hb2, at2)))))))))))))))))))) = ne
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +r_c2 = Cd.Put(Ma.Op.cell_two{}, rx, ry, 0n, gnew)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, ok2, u, r_c2)), Cd.Out.count(r_c2))
  +i_c2 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{0}}
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}}
  +hb_c2 : Bl.Block(Con{i_c2, Ex.Out.xs(gnew)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(gnew, i_c2) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +kc_nw = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(rx, U32.sub(kc2, pc2)), Cd.Ref.mode(ry, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(rx, U32.sub(kc2, pc2)))))))
  +hb_nw = Own.block.tail(Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m2, pc2, kc2, hb_c2)
  +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew), Ex.Out.xs(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r), t), Ex.out.xs.ins(r, i_nw))
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, U32.add(pc2, 4))), Cd.Ref.mode(Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, U32.add(U32.sub(kc_nw, U32.add(pc2, 4)), Cd.Mode.size(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, U32.add(pc2, 4))))))))
  +hbr2 = Own.block.tail(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m2, U32.add(pc2, 4), kc_nw, (%e_nw : Bl.Block(_, n, m2, U32.add(pc2, 4), kc_nw); hb_nw))
  +hsi2 = Own.state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Sp.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2)
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(r), Ex.Out.top(gnew)), Own.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%Ex.out.top.ins(gnew, i_c2) : Li.Le(_, top); htr2))
  +rmx2 = Exq.ref.match.keep_below(ru, rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +rbx_top = Own.ref_bound.mono(rx, u, top, hut_x, rbx)
  +rby_top = Own.ref_bound.mono(ry, Cd.Exp.next(y, ok2, u), top, hut_y, rby)
  +hcomp = Exq.compat.ok2(ru, ok2, rx, ry, n, m2, fp, xl, xh, yl, yh, {==}, hlvy, rmx2, rmy2)
  +k12 = Nat.add(k1, k2)
  +s3_12 = Kq.trans(m2, m1, m, s3_2, s3_1)
  +at2p : Sp.At(Sure.Steps(ru, k12, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, io) =
    (%Equal.sym(Md.Cfg, Sure.Steps(ru, k12, c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) : Sp.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, io); at2)
  +hge2 = K.lt.le(1n, h, hgt1)
  +hlen_q : Li.Le(2n+h, Q.times2(13n, pg)) = (%Fr.mul.times2(13n, pg) : Li.Le(2n+h, _); hlen)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +hvs_le = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +asks = Cd.Cell.asks(ct)
  +hasks = Ce.cell.asks.cases(ct)
  +fbit1 = Ce.fields.fbit.head(U32.is_eq(asks, 16), wx, [wy], n, xl, xh, hfl, hrx)
  +hfl1 = Ce.fields.fl.tail(U32.is_eq(asks, 16), wx, [wy], hfl)
  +fbit2 = Ce.fields.fbit.head(U32.is_eq(asks, 16), wy, Nil{}, n, yl, yh, hfl1, hry)
  +hacc1 = Ce.fields.acc.step(asks, 4294967295, xh, True{}, Nt.Wd.is_data(wx), Ce.cell.asks.acc0(ct), fbit1, hasks)
  +hacc12 : Ce.FieldsAcc(asks, U32.and(4294967295, U32.and(xh, yh)), Bool.and(True{}, Nt.Wd.all_data([wx, wy]))) =
    (%Equal.sym(Bool, Bool.and(Nt.Wd.is_data(wy), True{}), Nt.Wd.is_data(wy), Ce.bool.and.true(Nt.Wd.is_data(wy))) : Ce.FieldsAcc(asks, U32.and(4294967295, U32.and(xh, yh)), Bool.and(Nt.Wd.is_data(wx), _));
     %Ce.u32.and.assoc(4294967295, xh, yh) : Ce.FieldsAcc(asks, _, Bool.and(Nt.Wd.is_data(wx), Nt.Wd.is_data(wy)));
     Ce.fields.acc.step(asks, U32.and(4294967295, xh), yh, Nt.Wd.is_data(wx), Nt.Wd.is_data(wy), hacc1, fbit2, hasks))
  +st_c2 = Ceq.cell.step.drop(ru, n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank,
    Sure.Steps(ru, k12, c, most), m2, U32.add(pc2, 4), U32.and(4294967295, U32.and(xh, yh)), io, most,
    {N.fits(Nu.n31(), Nv.Wds.length(Nt.Mem.put([wx, wy], ws, h))) == True{} : Bool},
    Ceq.cell_two.step(ru, n, top, two, ws, h, gs_rest, pg, Md.Max(most), Nil{}, vs, cs, bank, 0n, wx, Own.InsE(rx, ry, pc2, kc2), xl, xh, wy, yl, yh,
      Sure.Steps(ru, k12, c, most), m2, pc2, 4294967295, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2),
      hvs_le, hsp, htop, hge2, hlen_q, Own.state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2),
      hrx, hry, Own.state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, 0) : Mt.Ins(two, Qr.Rule.zo(ru), m3, pc2, U32.from_nat(fp), 60, Own.InsE(rx, ry, pc2, kc2), _, xl, xh, yl, yh);
         decode.ins.two(ru, two, Ma.Op.cell_two{}, rx, ry, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m3, pc2, kc2, fp, xl, xh, yl, yh, nax, nay, hcomp,
           Exq.ref.match.low(ru, rx, n, ws3, m2, m3, sp, top, bank, xl, xh, lw, hr2, hsp, rbx_top, rmx2),
           Exq.ref.match.low(ru, ry, n, ws3, m2, m3, sp, top, bank, yl, yh, lw, hr2, hsp, rby_top, rmy2), Ex.ref.may(two, rx, m2, top, sp, bank, Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, rbx_top), Ex.ref.may(two, ry, m2, top, sp, bank, Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, rby_top),
           Kq.block(Con{i_c2, Ex.Out.xs(gnew)}, n, m2, m3, pc2, kc2, Kq.low(ws3, m2, m3, lw), hb_c2))), Tz.puts.two(Qr.Rule.zo(ru), h, 0n, 0n, hz)))
  step5.of_cells(ru, Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), 4n, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)),
    n, top, ws, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, k12, m, m2, U32.add(U32.add(pc2, 4), 4), kc_r, 4294967295, io, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{4n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{6n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, Own.mem.get.put.gt1([wx, wy], ws, h, hgt1),
    Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), hsi2, hbr2,
    Ceq.cell.general.step.of(ru, ct, [wx, wy], n, top, two, ws, h, gs_rest, pg, Md.Max(most), Nil{}, vs, cs, bank, 0,
      Sure.Steps(ru, k12, c, most), m2, pc2, io, most,
      (Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), (hvs_top, hsp)), hlen_q, hheld, hnot_q0, (U32.and(4294967295, U32.and(xh, yh)), (hacc12, st_c2)),
      +m3 => +s3_23 => +ws3 => +m4 => +lw =>
        decode.new(ru, two, ct, 2n, 2n, t, r, n, m2, m3, m4, ws3, U32.add(pc2, 4), kc_nw, fp, {==}, s3_23, lw, hb_nw), hq))

def step.cell.two.step1(+ru: Qr.Rule, +ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool}, +hoky: Ex.ExpOk(Own.ScrubExp(y), n),
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), [wx, wy]),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  nx: Exq.NeedRes(ru, x, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs))), 0n,
        Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, 4294967295, io, most), +hq: {Qo.Cell.ok(ru, ct, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (hrx, (rmx1, (+rbx, (+nax, (_, (+htu, (+hut_x, (+htr1, (+hb1, at1)))))))))))))))))))) = nx
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +r_c2 = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), 0n, gnew)
  +r1 = Cd.Exp.need(y, ok2, u, r_c2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.cell.two.step2(ru, ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, xl, xh, r, c, k1, m, m1, pc1, io, most,
    hk1, s3_1, hsp, hgt1, hlen, hheld, hnot_q0, hfl, hut_x, hrx, rmx1, rbx, nax, hsi1,
    exp.need.of_code(ru, y, ok2, u, r_c2, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}, vs, cs, bank, wy,
      Sure.Steps(ru, k1, c, most), m1, pc1, kc1, 4294967295, io, most, nv,
      Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1),
      htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1), hq, hz)

def step.cell.two(+ru: Qr.Rule, +ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Pf.CellFieldsTwo(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, 2n, [wx, wy]) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsTwo(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Pf.CellFieldsTwo(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io), +hq: {Qo.Cell.ok(ru, ct, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
      Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
      cs, bank, r, c, m, 4294967295, io, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +r1 = Cd.Exp.need(y, ok2, u, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), 0n, gnew))
  +sc = Own.need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.cell_two{}, 0, Cd.Word32.k{0}, gnew, n, nv, hbool, hvx, hvy, hiw)
  +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(gnew), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(gnew), n)), sc)
  +hoky = K.p2.fst(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(gnew), n), sc1)
  +hiw_gn = K.p2.snd(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(gnew), n), sc1)
  +gn_ok = Own.gnew.ok(ct, 2n, t, r, n, hiw_gn)
  +hwk = K.p2.fst(Own.Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), Own.InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hiw_r = K.p2.snd(Own.Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), Own.InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hheld = Own.cell.fits.held(ct, [wx, wy], n, hwk, hfits)
  +hfl = Own.cell.fits.flagged(ct, [wx, wy], hnot_q0, hfits)
  (hiw_r,
   step.cell.two.step1(ru, ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, io, most, nv,
     hsp, hbool, hu, hvy, hoky, evy, hgt1, hlen, hheld, hnot_q0, hfl, hsi,
     exp.need.of_code(ru, x, True{}, t, r1, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, 4294967295, io, most, nv,
       Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hvx, hokx, evx,
       Ic.state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb, at), hq, hz))

def RefsOk(+ru: Qr.Rule, es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +t_loc: Nat, +top: Nat) -> Data:
  match es vals:
    case Nil{} Nil{}:
      Unit
    case Con{+e, er} Con{+w, wr}:
      +re = Cd.Exp.ref(e, False{}, t_loc)
      +u = Cd.Exp.next(e, False{}, t_loc)
      Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
        K.P2(Re.Is(n, w, xl, xh),
          K.P2(Exq.RefMatch(ru, re, n, m, fp, xl, xh),
            K.P2(Ex.RefBound(re, u),
              K.P2(Li.Le(u, top),
                K.P2(Ex.NotAny(re),
                  K.P2({Cd.Ref.leaves(re) == True{} : Bool},
                    RefsOk(ru, er, wr, n, m, fp, u, top)))))))>>
    case _ _:
      Empty

def ExpsNeedRes(+ru: Qr.Rule, es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +t_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +pc_end = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exps.need(es, t_loc, r)), Cd.Out.count(r))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, Own.ExpsNeedBudget(es)),
      K.P2(Kq.Same3(m, m2),
        K.P2(Ex.SameMem(sp, top, bank, m, m2),
          K.P2(Ex.SameRegs(m, m2),
            K.P2(Ex.KeepBelow(t_loc, m, m2, fp),
              K.P2(Ic.StateInv(n, top, two, ws, gs_r, pg, Md.Max(most), vs, cs, bank, m2, most),
                K.P2(Li.Le(Ex.Out.top(r), top),
                  K.P2(RefsOk(ru, es, vals, n, m2, fp, t_loc, top),
                    K.P2(Bl.Block(Ex.Out.xs(r), n, m2, pc_end, kc2),
                      Sp.At(Sure.Steps(ru, k, c, most), m2, pc_end, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io))))))))))>>>

def exps.need.all.join(+ru: Qr.Rule, +e: Nt.Exp, +er: List<&2, Nt.Exp>, +w: Nt.Wd, +wr: List<&2, Nt.Wd>,
  +t_loc: Nat, +r: Cd.Out, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +pc1: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +xl: U32, +xh: U32, +hk1: L.Le(k1, Ex.Exp.budget(e)), +s3_1: Kq.Same3(m, m1),
  +sm1: Ex.SameMem(Fr.Depth(cs), top, bank, m, m1), +sr1: Ex.SameRegs(m, m1),
  +kb1: Ex.KeepBelow(t_loc, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)),
  +htu: Li.Le(t_loc, Cd.Exp.next(e, False{}, t_loc)), +hut: Li.Le(Cd.Exp.next(e, False{}, t_loc), top),
  +epc1: {pc1 == Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r))), Cd.Out.count(Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r))) : U32},
  rw: Re.Is(n, w, xl, xh),
  rmx1: Exq.RefMatch(ru, Cd.Exp.ref(e, False{}, t_loc), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rbx: Ex.RefBound(Cd.Exp.ref(e, False{}, t_loc), Cd.Exp.next(e, False{}, t_loc)),
  +nax: Ex.NotAny(Cd.Exp.ref(e, False{}, t_loc)), +hlvx: {Cd.Ref.leaves(Cd.Exp.ref(e, False{}, t_loc)) == True{} : Bool},
  res2: ExpsNeedRes(ru, er, wr, Cd.Exp.next(e, False{}, t_loc), r, n, top, ws, gs_r, pg, vs, cs, bank, Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most)) ->
  ExpsNeedRes(ru, Con{e, er}, Con{w, wr}, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, io, most):
  (+k2, (+m2, (+kc2, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (hsi2, (htr2, (hro2, (hb2, at2)))))))))))) = res2
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +u = Cd.Exp.next(e, False{}, t_loc)
  +r1 = Cd.Exps.need(er, u, r)
  +pc_end = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r))
  +epc_end : {Ex.JumpTarget(pc1, Cd.Out.count(r1), Cd.Out.count(r)) == pc_end : U32} =
    Equal.trans(U32, Ex.JumpTarget(pc1, Cd.Out.count(r1), Cd.Out.count(r)),
      Ex.JumpTarget(Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r1)), Cd.Out.count(r1), Cd.Out.count(r)),
      pc_end,
      Equal.cong(U32, U32, p0 => Ex.JumpTarget(p0, Cd.Out.count(r1), Cd.Out.count(r)), pc1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r1)), epc1),
      Ex.jump.trans(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r1), Cd.Out.count(r)))
  +rmx2 = Exq.ref.match.keep_below(ru, Cd.Exp.ref(e, False{}, t_loc), n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  (Nat.add(k1, k2), (m2, (kc2,
    (Ct.le.add(k1, Ex.Exp.budget(e), k2, Own.ExpsNeedBudget(er), hk1, hk2),
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Ex.same_mem.trans(sp, top, bank, m, m1, m2, sm1, sm2),
       (Ex.same_regs.trans(m, m1, m2, sr1, sr2),
        (Ex.keep.below.trans(t_loc, m, m1, m2, fp, kb1, Ex.keep.below.mono(t_loc, u, m1, m2, fp, htu, kb2)),
         (hsi2,
          (htr2,
           ((xl, (xh, (rw, (rmx2, (rbx, (hut, (nax, (hlvx, hro2)))))))),
            ((%epc_end : Bl.Block(Ex.Out.xs(r), n, m2, _, kc2); hb2),
             (%epc_end : Sp.At(Sure.Steps(ru, Nat.add(k1, k2), c, most), m2, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
              %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
                Sp.At(_, m2, Ex.JumpTarget(pc1, Cd.Out.count(r1), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
              at2)))))))))))))

def exps.need.all.step(+ru: Qr.Rule, +e: Nt.Exp, +er: List<&2, Nt.Exp>, +w: Nt.Wd, +wr: List<&2, Nt.Wd>,
  +t_loc: Nat, +r: Cd.Out, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  ne: Exq.NeedRes(ru, e, False{}, t_loc, Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, io, most),
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Li.Le(t_loc, Cd.Exp.next(e, False{}, t_loc)) -> Li.Le(Cd.Exp.next(e, False{}, t_loc), top) ->
    Li.Le(Ex.Out.top(Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r)), top) ->
    Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most) ->
    Bl.Block(Ex.Out.xs(Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r)), n, m1, pc1, kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), acc, io) ->
    ExpsNeedRes(ru, er, wr, Cd.Exp.next(e, False{}, t_loc), r, n, top, ws, gs_r, pg, vs, cs, bank, Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most)) ->
  ExpsNeedRes(ru, Con{e, er}, Con{w, wr}, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (+sr1, (+kb1, (+hi1, (rw, (rmx1, (+rbx, (+nax, (+hlvx, (+htu, (+hut, (+htr1, (+hb1, at1)))))))))))))))))))) = ne
  +two = U32.from_nat(Nat.double(top))
  +u = Cd.Exp.next(e, False{}, t_loc)
  +r1 = Cd.Exps.need(er, u, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r1))
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws, gs_r, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  exps.need.all.join(ru, e, er, w, wr, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, k1, m, m1, pc, pc1, acc, io, most,
    xl, xh, hk1, s3_1, sm1, sr1, kb1, htu, hut, {==}, rw, rmx1, rbx, nax, hlvx,
    go(k1)(m1)(pc1)(kc1)(htu)(hut)(htr1)(hsi1)(hb1)(at1))

def exps.need.all(+ru: Qr.Rule, es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +t_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_t: Li.Le(Nv.Wds.length(vs), t_loc), +ht_top: Li.Le(t_loc, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exps.need(es, t_loc, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +hok: Own.ExpsOk(es, n),
  +hev: ExpsEval(ru, es, vals, vs, ws, gs_r, pg),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exps.need(es, t_loc, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), acc, io)) ->
  ExpsNeedRes(ru, es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, io, most):
  match es vals htop_o hv hok hev hb:
    case Nil{} Nil{} hto _ _ _ hb0:
      +sp = Fr.Depth(cs)
      +fp = Fr.Fp(sp, top, bank)
      +two = U32.from_nat(Nat.double(top))
      (0n, (m, (kc, ({==}, (Kq.refl(m), (Ex.same_mem.refl(sp, top, bank, m), (Ex.same_regs.refl(m), (Ex.keep.refl(t_loc, m, fp),
        (hsi, (hto, (Unit{},
          ((%Equal.sym(U32, Ex.JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, Ex.jump.refl(pc, Cd.Out.count(r))) : Bl.Block(Ex.Out.xs(r), n, m, _, kc); hb0),
           (%Equal.sym(U32, Ex.JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, Ex.jump.refl(pc, Cd.Out.count(r))) : Sp.At(c, m, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io); at)))))))))))))
    case Con{+e, +er} Con{+w, +wr} hto hv0 Tuple{hoke, hokr} Tuple{ev, hevr} hb0:
      +two = U32.from_nat(Nat.double(top))
      +u = Cd.Exp.next(e, False{}, t_loc)
      +hve = K.and.l(Va.Exp.is_valid(e, nv), Va.Exp.all_valid(er, nv), hv0)
      +hvr = K.and.r(Va.Exp.is_valid(e, nv), Va.Exp.all_valid(er, nv), hv0)
      exps.need.all.step(ru, e, er, w, wr, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, io, most, hsi,
        exp.need.of_code(ru, e, False{}, t_loc, Cd.Exps.need(er, u, r), n, top, two, ws, gs_r, pg, Md.Max(most), Nil{}, vs, cs, bank, w, c, m, pc, kc, acc, io, most, nv,
          Ic.state_inv.gs8(n, top, two, ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi),
          hvs_t, ht_top, hto, hsp, hbool, hu, hve, hoke, ev,
          Ic.state_inv.inv(n, top, two, ws, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb0, at),
        +k1 => +m1 => +pc1 => +kc1 => htu => hut => htr1 => hsi1 => hb1 => at1 =>
          exps.need.all(ru, er, wr, u, r, n, top, ws, gs_r, pg, vs, cs, bank, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, nv,
            K.le.trans(Nv.Wds.length(vs), t_loc, u, hvs_t, htu), hut, htr1, hsp, hbool, hu, hvr, hokr, hevr, hsi1, hb1, at1))
    case Nil{} Con{_, _} _ _ _ hf _:
      Empty.absurd(ExpsNeedRes(ru, es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, io, most), hf)
    case Con{_, _} Nil{} _ _ _ hf _:
      Empty.absurd(ExpsNeedRes(ru, es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, io, most), hf)

def fields.ins.build.cons2(+ru: Qr.Rule, +two: U32, +e1: Nt.Exp, +e2: Nt.Exp, +er: List<&2, Nt.Exp>, +w1: Nt.Wd, +w2: Nt.Wd, +wr: List<&2, Nt.Wd>,
  +i: Nat, +t_loc: Nat, +r: Cd.Out, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32, +sp: Nat, +top: Nat, +bank: Bool,
  +l1: U32, +h1: U32, +l2: U32, +h2: U32,
  +r40: F.At(m0, 3, 4, two), +hr0: Fr.Room(m0, top), +hsp: Li.Le(1n+sp, Nu.n16()),
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2),
  +rm1: Exq.RefMatch(ru, Cd.Exp.ref(e1, False{}, t_loc), n, m0, Fr.Fp(sp, top, bank), l1, h1),
  +rm2: Exq.RefMatch(ru, Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc)), n, m0, Fr.Fp(sp, top, bank), l2, h2),
  +rb1: Ex.RefBound(Cd.Exp.ref(e1, False{}, t_loc), top), +rb2: Ex.RefBound(Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc)), top),
  +na1: Ex.NotAny(Cd.Exp.ref(e1, False{}, t_loc)), +na2: Ex.NotAny(Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc))),
  +hlv1: {Cd.Ref.leaves(Cd.Exp.ref(e1, False{}, t_loc)) == True{} : Bool},
  +hlv2: {Cd.Ref.leaves(Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc))) == True{} : Bool},
  +hb0: Bl.Block(Con{Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(e1, False{}, t_loc), Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc)), 0, Cd.Word32.k{U32.from_nat(i)}}, Ex.Out.xs(Cd.Fields.put(er, 2n+i, Cd.Exp.next(e2, False{}, Cd.Exp.next(e1, False{}, t_loc)), r))}, n, m0, pc, kc),
  rec: Sigma<&2, &1, U32, kc_end =>
    Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Ce.FieldsSteps(wr)), 2n)), kc_end),
      Ceq.FieldsIns(ru, two, wr, n, m0, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), 2n+i))>) ->
  Sigma<&2, &1, U32, kc_end =>
    Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(1n+Ce.FieldsSteps(wr)), 2n)), kc_end),
      Ceq.FieldsIns(ru, two, Con{w1, Con{w2, wr}}, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>:
  (+kc_end, (hbr_end, fi_rest)) = rec
  +fp = Fr.Fp(sp, top, bank)
  +u = Cd.Exp.next(e1, False{}, t_loc)
  +v = Cd.Exp.next(e2, False{}, u)
  +r1 = Cd.Exp.ref(e1, False{}, t_loc)
  +r2 = Cd.Exp.ref(e2, False{}, u)
  +rf = Cd.Fields.put(er, 2n+i, v, r)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, r1, r2, 0, Cd.Word32.k{U32.from_nat(i)}}
  +hcomp = Exq.compat.leaves.l(ru, r1, r2, n, m0, fp, l2, h2, hlv1, rm2)
  (kc_end,
    ((%Ce.u32.add.mul4(pc, Ce.FieldsSteps(wr)) : Bl.Block(Ex.Out.xs(r), n, m0, _, kc_end); hbr_end),
     (Own.InsE(r1, r2, pc, kc), (l1, (h1, (l2, (h2, (hr1, (hr2,
       (+m1 => +s3_01 => +sa6_01 => +ws1 => +m2 => +lw =>
          +s3_02 = Kq.trans(m2, m1, m0, Kq.low(ws1, m1, m2, lw), s3_01)
          +sa6_02 = Ce.same_above6.trans(m0, m1, m2, sa6_01, Ce.same_above6.low(ws1, m1, m2, lw))
          (%Ex.number.k(n, U32.from_nat(i)) : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 60, Own.InsE(r1, r2, pc, kc), _, l1, h1, l2, h2);
           decode.ins.two(ru, two, Ma.Op.cell_two{}, r1, r2, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(rf), n, m2, pc, kc, fp, l1, h1, l2, h2, na1, na2, hcomp,
             ref.match.same_above6(ru, r1, n, m0, m2, sp, top, bank, l1, h1, hlv1, hr0, hsp, rb1, sa6_02, rm1),
             ref.match.same_above6(ru, r2, n, m0, m2, sp, top, bank, l2, h2, hlv2, hr0, hsp, rb2, sa6_02, rm2), Ex.ref.may(two, r1, m0, top, sp, bank, r40, hr0, hsp, rb1), Ex.ref.may(two, r2, m0, top, sp, bank, r40, hr0, hsp, rb2),
             Kq.block(Con{ins0, Ex.Out.xs(rf)}, n, m0, m2, pc, kc, s3_02, hb0))),
        fi_rest))))))))))

def fields.ins.build(+ru: Qr.Rule, +two: U32, es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +i: Nat, +t_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32, +sp: Nat, +top: Nat, +bank: Bool,
  +r40: F.At(m0, 3, 4, two), +hr0: Fr.Room(m0, top), +hsp: Li.Le(1n+sp, Nu.n16()),
  hro: RefsOk(ru, es, vals, n, m0, Fr.Fp(sp, top, bank), t_loc, top),
  hb: Bl.Block(Ex.Out.xs(Cd.Fields.put(es, i, t_loc, r)), n, m0, pc, kc)) ->
  Sigma<&2, &1, U32, kc_end =>
    Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end),
      Ceq.FieldsIns(ru, two, vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>:
  match es vals hro hb:
    case Nil{} Nil{} _ hb0:
      (kc, ((%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : Bl.Block(Ex.Out.xs(r), n, m0, _, kc); hb0), Unit{}))
    case Con{+e, Nil{}} Con{+w, Nil{}} Tuple{+xl, Tuple{+xh, Tuple{hr, Tuple{+rm, Tuple{+rb, Tuple{+hut, Tuple{+na, Tuple{+hlv, _}}}}}}}} hb0:
      +fp = Fr.Fp(sp, top, bank)
      +re = Cd.Exp.ref(e, False{}, t_loc)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}
      +hb1 : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m0, pc, kc) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m0, pc, kc); hb0)
      +kc2 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(re, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(re, U32.sub(kc, pc)))))))
      +hbr = Own.block.tail(Ma.Op.cell{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m0, pc, kc, hb1)
      +rb_top = Own.ref_bound.mono(re, Cd.Exp.next(e, False{}, t_loc), top, hut, rb)
      +hcomp = Exq.compat.any.r(ru, re, n, m0, fp, xl, xh, rm)
      (kc2,
        (hbr,
         (Own.InsE(re, Cd.Ref.any{}, pc, kc), (xl, (xh, (Own.InsW0(Ma.Op.cell{}, re, pc, kc), (Own.InsW1(re, pc, kc), (hr,
           +m1 => +s3_01 => +sa6_01 => +ws1 => +m2 => +lw =>
             +s3_02 = Kq.trans(m2, m1, m0, Kq.low(ws1, m1, m2, lw), s3_01)
             +sa6_02 = Ce.same_above6.trans(m0, m1, m2, sa6_01, Ce.same_above6.low(ws1, m1, m2, lw))
             (%Ex.number.k(n, U32.from_nat(i)) : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 59, Own.InsE(re, Cd.Ref.any{}, pc, kc), _, xl, xh, Own.InsW0(Ma.Op.cell{}, re, pc, kc), Own.InsW1(re, pc, kc));
              decode.ins.one(ru, two, Ma.Op.cell{}, re, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m2, pc, kc, fp, xl, xh, na, hcomp,
                ref.match.same_above6(ru, re, n, m0, m2, sp, top, bank, xl, xh, hlv, hr0, hsp, rb_top, sa6_02, rm), Ex.ref.may(two, re, m0, top, sp, bank, r40, hr0, hsp, rb_top),
                Kq.block(Con{ins0, Ex.Out.xs(r)}, n, m0, m2, pc, kc, s3_02, hb1)))))))))))
    case Con{+e1, Con{+e2, +er}} Con{+w1, Con{+w2, +wr}} Tuple{+l1, Tuple{+h1, Tuple{hr1, Tuple{+rm1, Tuple{+rb1, Tuple{+hut1, Tuple{+na1, Tuple{+hlv1, Tuple{+l2, Tuple{+h2, Tuple{hr2, Tuple{+rm2, Tuple{+rb2, Tuple{+hut2, Tuple{+na2, Tuple{+hlv2, hro_r}}}}}}}}}}}}}}}} hb0:
      +u = Cd.Exp.next(e1, False{}, t_loc)
      +v = Cd.Exp.next(e2, False{}, u)
      +r1 = Cd.Exp.ref(e1, False{}, t_loc)
      +r2 = Cd.Exp.ref(e2, False{}, u)
      +rf = Cd.Fields.put(er, 2n+i, v, r)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, r1, r2, 0, Cd.Word32.k{U32.from_nat(i)}}
      +hb1 : Bl.Block(Con{ins0, Ex.Out.xs(rf)}, n, m0, pc, kc) = (%Ex.out.xs.ins(rf, ins0) : Bl.Block(_, n, m0, pc, kc); hb0)
      +kc2 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(r1, U32.sub(kc, pc)), Cd.Ref.mode(r2, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(r1, U32.sub(kc, pc)))))))
      +hbr = Own.block.tail(Ma.Op.cell_two{}, r1, r2, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(rf), n, m0, pc, kc, hb1)
      fields.ins.build.cons2(ru, two, e1, e2, er, w1, w2, wr, i, t_loc, r, n, m0, pc, kc, sp, top, bank, l1, h1, l2, h2, r40, hr0, hsp,
        hr1, hr2, rm1, rm2, Own.ref_bound.mono(r1, u, top, hut1, rb1), Own.ref_bound.mono(r2, v, top, hut2, rb2), na1, na2, hlv1, hlv2, hb1,
        fields.ins.build(ru, two, er, wr, 2n+i, v, r, n, m0, U32.add(pc, 4), kc2, sp, top, bank, r40, hr0, hsp, hro_r, hbr))
    case Nil{} Con{_, _} hf _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end), Ceq.FieldsIns(ru, two, vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>, hf)
    case Con{_, _} Nil{} hf _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end), Ceq.FieldsIns(ru, two, vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>, hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, hf}}}}}}}} _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end), Ceq.FieldsIns(ru, two, vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>, hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, hf}}}}}}}} _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end), Ceq.FieldsIns(ru, two, vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>, hf)

def step.cell.gen.fin(+ru: Qr.Rule, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Own.ExpsNeedBudget(es)), +s3_1: Kq.Same3(m, m1),
  +elen: {Nv.Wds.length(vals) == List.length(&2, Nt.Exp, es) : Nat},
  +efs: {Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat},
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), vals),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most),
  at1: Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io),
  fb: Sigma<&2, &1, U32, kc_nw =>
    Ce.P2T(Bl.Block(Ex.Out.xs(Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)), n, m1, U32.add(pc1, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_nw),
      Ceq.FieldsIns(ru, U32.from_nat(Nat.double(top)), vals, n, m1, pc1, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 0n))>, +hq: {Qo.Cell.ok(ru, ct, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  Step5(ru, Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)), n, top,
    Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+kc_nw, (+hb_nw, fi)) = fb
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +pc_nw = U32.add(pc1, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n))
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}}
  +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew), Ex.Out.xs(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r), t), Ex.out.xs.ins(r, i_nw))
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, pc_nw)), Cd.Ref.mode(Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, U32.add(U32.sub(kc_nw, pc_nw), Cd.Mode.size(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, pc_nw)))))))
  +hbr1 = Own.block.tail(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m1, pc_nw, kc_nw, (%e_nw : Bl.Block(_, n, m1, pc_nw, kc_nw); hb_nw))
  step5.of_cells(ru, Own.ExpsNeedBudget(es), Nat.add(Nat.double(Ce.FieldsSteps(vals)), 2n),
    Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)),
    n, top, ws, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, k1, m, m1, U32.add(pc_nw, 4), kc_r, 4294967295, io, most,
    (%Equal.sym(Nat, Ce.FieldsSteps(vals), Own.FieldsStepsExp(es), efs) : L.Le(Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(_), 2n)), Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n))); K.le.refl(Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)))),
    hk1, s3_1, Own.mem.get.put.gt1(vals, ws, h, hgt1),
    Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), hsi1, hbr1,
    Ceq.cell.general.step(ru, ct, vals, n, top, two, ws, h, gs_rest, pg, Md.Max(most), Nil{}, vs, cs, bank, 0,
      Sure.Steps(ru, k1, c, most), m1, pc1, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1),
      hvs_top, hsp, hgt1, hlen, Own.state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1),
      hheld, hnot_q0, hfl, Own.state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), at1, fi,
      +m2 => +s3_12 => +ws2 => +m3 => +lw =>
        decode.new(ru, two, ct, len_es, Nv.Wds.length(vals), t, r, n, m1, m2, m3, ws2, pc_nw, kc_nw, fp, elen, s3_12, lw, hb_nw), hq, hz))

def step.cell.gen.of(+ru: Qr.Rule, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +io: Sp.Streams, +most: U32,
  +elen: {Nv.Wds.length(vals) == List.length(&2, Nt.Exp, es) : Nat},
  +efs: {Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat},
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), vals),
  en: ExpsNeedRes(ru, es, vals, Nv.Wds.length(vs),
    Cd.Fields.put(es, 0n, Nv.Wds.length(vs),
      Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)),
    n, top, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vs, cs, bank, c, m, pc, 4294967295, io, most), +hq: {Qo.Cell.ok(ru, ct, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  Step5(ru, Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)), n, top,
    Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+k1, (+m1, (+kc1, (+hk1, (+s3_1, (_, (_, (_, (+hsi1, (+ht_fp, (hro, (hb1, at1)))))))))))) = en
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +rf = Cd.Fields.put(es, 0n, t, gnew)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exps.need(es, t, rf)), Cd.Out.count(rf))
  +hr1 = Sp.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1,
    Ic.state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1))
  +r41 = Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1,
    Ic.state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1))
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(r), Ex.Out.top(gnew)),
    Own.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%Own.out.top.fields_put.eq(es, 0n, t, gnew) : Li.Le(_, top); ht_fp))
  step.cell.gen.fin(ru, ct, es, vals, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, k1, m, m1, pc1, io, most,
    hk1, s3_1, elen, efs, hvs_top, hsp, hgt1, hlen, hheld, hnot_q0, hfl, hsi1, at1,
    fields.ins.build(ru, two, es, vals, 0n, t, gnew, n, m1, pc1, kc1, sp, top, bank, r41, hr1, hsp, hro, hb1), hq, hz)

def step.cell.gen(+ru: Qr.Rule, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Pf.CellFieldsGen(es, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +elen: {Nv.Wds.length(vals) == List.length(&2, Nt.Exp, es) : Nat},
  +hev: ExpsEval(ru, es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, Nv.Wds.length(vals), vals) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsGen(es, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Pf.CellFieldsGen(es, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io), +hq: {Qo.Cell.ok(ru, ct, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)), n, top,
      Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
      cs, bank, r, c, m, 4294967295, io, most)):
  +t = Nv.Wds.length(vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +rf = Cd.Fields.put(es, 0n, t, gnew)
  +sc = Own.exps.need.ok(es, t, rf, n, nv, hbool, hv, hiw, Own.InstrWordsOk(Ex.Out.xs(gnew), n),
    hi_rf => Own.fields.put.ok(es, 0n, t, gnew, n, hi_rf))
  +hoks = K.p2.fst(Own.ExpsOk(es, n), Own.InstrWordsOk(Ex.Out.xs(gnew), n), sc)
  +hiw_gn = K.p2.snd(Own.ExpsOk(es, n), Own.InstrWordsOk(Ex.Out.xs(gnew), n), sc)
  +gn_ok = Own.gnew.ok(ct, len_es, t, r, n, hiw_gn)
  +hwk = K.p2.fst(Own.Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), Own.InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hiw_r = K.p2.snd(Own.Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), Own.InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hheld = Own.cell.fits.held(ct, vals, n, hwk, hfits)
  +hfl = Own.cell.fits.flagged(ct, vals, hnot_q0, hfits)
  +efs = fields_steps.eq(ru, es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, hev)
  (hiw_r,
   step.cell.gen.of(ru, ct, es, vals, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, io, most,
     elen, efs, hsp, hgt1, hlen, hheld, hnot_q0, hfl,
     exps.need.all(ru, es, vals, t, rf, n, top, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vs, cs, bank, c, m, pc, kc, 4294967295, io, most, nv,
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, hoks, hev, hsi, hb, at), hq, hz))

def step.cell.two.dispatch(+ru: Qr.Rule, +ct: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, [x, y], Nv.Wds.length(vs), r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, 2n, [wx, wy]) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, [x, y], Nv.Wds.length(vs), r)), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, [x, y], Nv.Wds.length(vs), r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io),
  sw: Either<&2, &1,
    K.P2({ct == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(ct, [x, y], Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)) == Pf.CellFieldsQ0(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)) : Cd.Out}),
    K.P2({Ce.Cell.not_q0(ct) == True{} : Bool}, {Cd.Cell.fields(ct, [x, y], Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)) == Pf.CellFieldsTwo(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)) : Cd.Out})>, +hq: {Qo.Cell.ok(ru, ct, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
      Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
      cs, bank, r, c, m, 4294967295, io, most)):
  match sw:
    case Inl{Tuple{+ect, +ecf}}:
      +t = Nv.Wds.length(vs)
      +gn_q0 = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
      +hfits_q0 : {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy]) == True{} : Bool} = (%ect : {Nt.Cell.fits(_, 2n, [wx, wy]) == True{} : Bool}; hfits)
      +htop_q0 : Li.Le(Ex.Out.top(Pf.CellFieldsQ0(x, y, t, gn_q0)), top) =
        (%ect : Li.Le(Ex.Out.top(Pf.CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), top);
         %ecf : Li.Le(Ex.Out.top(_), top); htop_o)
      +hiw_q0 : Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsQ0(x, y, t, gn_q0)), n) =
        (%ect : Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), n);
         %ecf : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw)
      +hb_q0 : Bl.Block(Ex.Out.xs(Pf.CellFieldsQ0(x, y, t, gn_q0)), n, m, pc, kc) =
        (%ect : Bl.Block(Ex.Out.xs(Pf.CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), n, m, pc, kc);
         %ecf : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
      %Equal.sym(Nt.Cell, ct, Nt.Cell.pair{Bk.Quan.Q0{}}, ect) :
        K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5(ru, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{_, Nt.Cell.is_data(_, [wx, wy]), h, True{}}), cs, bank, r, c, m, 4294967295, io, most))
      step.cell.q0(ru, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, kc, io, most, nv,
        hvs_top, htop_q0, hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hlen, Own.cell.fits.q0.flagged(wx, wy, hfits_q0), hiw_q0, hsi, hb_q0, at, hz)
    case Inr{Tuple{+hnot_q0, +ecf}}:
      +t = Nv.Wds.length(vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      step.cell.two(ru, ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, kc, io, most, nv,
        hvs_top, (%ecf : Li.Le(Ex.Out.top(_), top); htop_o), hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hlen, hnot_q0, hfits,
        (%ecf : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw), hsi, (%ecf : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb), at, hq, hz)

def step.cell(+ru: Qr.Rule, +ct: Nt.Cell, es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, es, Nv.Wds.length(vs), r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +elen: {Nv.Wds.length(vals) == List.length(&2, Nt.Exp, es) : Nat},
  +hev: ExpsEval(ru, es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, Nv.Wds.length(vals), vals) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, es, Nv.Wds.length(vs), r)), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, es, Nv.Wds.length(vs), r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs), +hq: {Qo.Cell.ok(ru, ct, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5(ru, Own.CellBudget(es), n, top,
      Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
      cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)):
  match es vals htop_o hv elen hev hlen hfits hiw hb hz:
    case Nil{} Nil{} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0 +hz0:
      +t = Nv.Wds.length(vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Pf.cell_fields.eq.nil(ct, t, gn)
      step.cell.gen(ru, ct, Nil{}, Nil{}, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        Own.cell.fits.not_q0(ct, Nil{}, {==}, hf0), hf0, (%eq : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at, hq, hz0)
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0 +hz0:
      +t = Nv.Wds.length(vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Pf.cell_fields.eq.one(ct, x, t, gn)
      +ez : {Nat.add(Ex.Exp.budget(x), 0n) == Ex.Exp.budget(x) : Nat} = K.add.zero(Ex.Exp.budget(x))
      %ez :
        K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5(ru, Nat.add(_, 4n), n, top, Nt.Mem.put([wx], ws, h), Con{Nt.Wd.adr{Nat.add(1n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx]), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most))
      step.cell.gen(ru, ct, [x], [wx], n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        Own.cell.fits.not_q0(ct, [wx], {==}, hf0), hf0, (%eq : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at, hq, hz0)
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hv0 _ Tuple{evx, Tuple{evy, _}} hl0 hf0 hiw0 hb0 +hz0:
      +t = Nv.Wds.length(vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0)
      +hvy = K.and.l(Va.Exp.is_valid(y, nv), True{}, K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0))
      step.cell.two.dispatch(ru, ct, x, y, wx, wy, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_top, hto, hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hl0, hf0, hiw0, hsi, hb0, at, Own.cell_fields.eq.two.not_q0(ct, x, y, t, gn), hq, hz0)
    case Con{+x, Con{+y, Con{+z, +er}}} Con{+wx, Con{+wy, Con{+wz, +vr}}} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0 +hz0:
      +t = Nv.Wds.length(vs)
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, er}}}
      +vs0 : List<&2, Nt.Wd> = Con{wx, Con{wy, Con{wz, vr}}}
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es0))}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Pf.cell_fields.eq.many(ct, x, y, z, er, t, gn)
      step.cell.gen(ru, ct, es0, vs0, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        Own.cell.fits.not_q0(ct, vs0, {==}, hf0), hf0, (%eq : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at, hq, hz0)
    case Nil{} Con{_, _} _ _ _ hf _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5(ru, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, _} Nil{} _ _ _ hf _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5(ru, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} _ _ _ Tuple{_, hf} _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5(ru, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} _ _ _ Tuple{_, hf} _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5(ru, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, Con{_, Nil{}}} Con{_, Con{_, Con{_, _}}} _ _ _ Tuple{_, Tuple{_, hf}} _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5(ru, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, Con{_, Con{_, _}}} Con{_, Con{_, Nil{}}} _ _ _ Tuple{_, Tuple{_, hf}} _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5(ru, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
