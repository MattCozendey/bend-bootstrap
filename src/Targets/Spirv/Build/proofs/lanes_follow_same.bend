import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr

# What the steps of Follow.law have in common
# ===========================================
#
# For the step laws of ./lanes_follow_way.bend. A step that does not go bad is the one of the model (same); the variables of the machine one by one (form); what the host writes at the words that the program does not read changes nothing
# of what the model and the lane have in common (sim)

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Good(c: Md.Cfg) -> Data:
  {Tu.is_bad(c) == False{} : Bool}

def if.same(ok: Bool, +c: Md.Cfg, h: Good(Su.Turn.if(ok, c))) -> {Su.Turn.if(ok, c) == c : Md.Cfg}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K.ft({Su.Turn.if(False{}, c) == c : Md.Cfg}, h)

def if.ok(ok: Bool, +c: Md.Cfg, h: Good(Su.Turn.if(ok, c))) -> Yes(ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      K.ft(Yes(False{}), h)

def same.if(mk: Bool, +q: Qr.Rule, +c: Md.Cfg, +most: U32, h: Good(Qr.Step.if(mk, q, c, most))) -> {Qr.Step.if(mk, q, c, most) == Bool.pick(Md.Cfg, mk, Mk.Mark(c), Su.Step(c, most)) : Md.Cfg}:
  match mk:
    case True{}:
      if.same(Mk.Mark.may(Qr.Rule.zo(q), c, Mk.Mark(c)), Mk.Mark(c), h)
    case False{}:
      if.same(Qr.Guard(q, c, Su.Step(c, most), most), Su.Step(c, most), h)

# LEMMA
def same(+q: Qr.Rule, +c: Md.Cfg, +most: U32, h: Good(Qr.Step(q, c, most))) -> {Qr.Step(q, c, most) == Mk.Step(c, most) : Md.Cfg}:
  same.if(Mk.Cfg.mark(c), q, c, most, h)

# LEMMA
def guard(+q: Qr.Rule, +c: Md.Cfg, +most: U32, +e: {Mk.Cfg.mark(c) == False{} : Bool}, h: Good(Qr.Step(q, c, most))) -> Yes(Qr.Guard(q, c, Su.Step(c, most), most)):
  if.ok(Qr.Guard(q, c, Su.Step(c, most), most), Su.Step(c, most), (%e : Good(Qr.Step.if(_, q, c, most)); h))

def plain(+c: Md.Cfg, +most: U32, +e: {Mk.Cfg.mark(c) == False{} : Bool}) -> {Mk.Step(c, most) == Su.Step(c, most) : Md.Cfg}:
  %Equal.sym(Bool, Mk.Cfg.mark(c), False{}, e) : {Bool.pick(Md.Cfg, _, Mk.Mark(c), Su.Step(c, most)) == Su.Step(c, most) : Md.Cfg}
  {==}

# The variables
# -------------

def Long(us: Tr.Vs()) -> Bool:
  Nat.is_eq(List.length(&2, U32, us), 28n)

def Form(+us: Tr.Vs(), +m: Mm.Buffers) -> Data:
  Sigma<&2, &2, T.Kept, z => Sigma<&2, &2, Lv.Other, o => K.P2({us == Lv.Vars(z, o) : Tr.Vs()}, {Lv.Mem(z) == m : Mm.Buffers})>>

def long(+us: Tr.Vs(), h: Gt.Full(us)) -> Yes(Nat.is_eq(List.length(&2, U32, Gt.Shape(us)), 28n)):
  Equal.cong(Tr.Vs(), Bool, x => Nat.is_eq(List.length(&2, U32, x), 28n), Gt.Shape(us), Gt.First(), h)

def form.at(us: Tr.Vs(), +m: Mm.Buffers, h: Yes(Nat.is_eq(List.length(&2, U32, Gt.Shape(us)), 28n))) -> Form(us, m):
  match us:
    case Nil{}:
      K.ff(Form(Nil{}, m), h)
    case Con{run, Nil{}}:
      K.ff(Form(Con{run, Nil{}}, m), h)
    case Con{run, Con{left, Nil{}}}:
      K.ff(Form(Con{run, Con{left, Nil{}}}, m), h)
    case Con{run, Con{left, Con{pc, Nil{}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Nil{}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Nil{}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Nil{}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Nil{}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Nil{}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Nil{}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Nil{}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Nil{}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Nil{}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Nil{}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Nil{}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Nil{}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Nil{}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Nil{}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Nil{}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Nil{}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Nil{}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Nil{}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Nil{}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Nil{}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Nil{}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Nil{}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Nil{}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Nil{}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Nil{}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Nil{}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Nil{}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Nil{}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Nil{}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Nil{}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Nil{}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Nil{}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Nil{}}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Nil{}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Nil{}}}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Nil{}}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Nil{}}}}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Nil{}}}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Nil{}}}}}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Nil{}}}}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Nil{}}}}}}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, m), h)
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Con{fe, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Con{fe, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, m), h)
    case [+run, +left, +pc, +next, +fp, +alt, +sp, +two, +acc, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm]:
      (T.Kept{run, left, pc, fp, alt, sp, two, acc, m}, (Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, ({==}, {==})))
    case Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Con{fe, Con{fm, Con{x, rest}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      K.ff(Form(Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Con{fe, Con{fm, Con{x, rest}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, m), h)

def form(+us: Tr.Vs(), +m: Mm.Buffers, h: Gt.Full(us)) -> Form(us, m):
  form.at(us, m, long(us, h))

# the same, with the registers of d
def At(+us: Tr.Vs(), +m: Mm.Buffers, d: S.Cpu, +two: U32, +run: U32, +left: U32, +o: Lv.Other) -> Data:
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      {us == Lv.Vars(T.Kept{run, left, pc, fp, alt, sp, two, acc, m}, o) : Tr.Vs()}

def at.eq(+us: Tr.Vs(), +m: Mm.Buffers, +two: U32, +run: U32, +zr: U32, +zl: U32, +zp: U32, +zf: U32, +za: U32, +zs: U32, +zt: U32, +zc: U32, +o: Lv.Other, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, e: {us == Lv.Vars(T.Kept{zr, zl, zp, zf, za, zs, zt, zc, m}, o) : Tr.Vs()},
  q: Gc.And({Some{zp} == Some{pc} : Mu()}, Gc.And({Some{zf} == Some{fp} : Mu()}, Gc.And({Some{za} == Some{alt} : Mu()}, Gc.And({Some{zs} == Some{sp} : Mu()}, {Some{zc} == Some{acc} : Mu()})))), t: {Some{zt} == Some{two} : Mu()}, r: {Some{zr} == Some{run} : Mu()}) -> {us == Lv.Vars(T.Kept{run, zl, pc, fp, alt, sp, two, acc, m}, o) : Tr.Vs()}:
  (q1, q5) = q
  (q2, q6) = q5
  (q3, q7) = q6
  (q4, q8) = q7
  %K.some.inj(U32, zr, run, r) : {us == Lv.Vars(T.Kept{_, zl, pc, fp, alt, sp, two, acc, m}, o) : Tr.Vs()}
  %K.some.inj(U32, zp, pc, q1) : {us == Lv.Vars(T.Kept{zr, zl, _, fp, alt, sp, two, acc, m}, o) : Tr.Vs()}
  %K.some.inj(U32, zf, fp, q2) : {us == Lv.Vars(T.Kept{zr, zl, zp, _, alt, sp, two, acc, m}, o) : Tr.Vs()}
  %K.some.inj(U32, za, alt, q3) : {us == Lv.Vars(T.Kept{zr, zl, zp, zf, _, sp, two, acc, m}, o) : Tr.Vs()}
  %K.some.inj(U32, zs, sp, q4) : {us == Lv.Vars(T.Kept{zr, zl, zp, zf, za, _, two, acc, m}, o) : Tr.Vs()}
  %K.some.inj(U32, zt, two, t) : {us == Lv.Vars(T.Kept{zr, zl, zp, zf, za, zs, _, acc, m}, o) : Tr.Vs()}
  %K.some.inj(U32, zc, acc, q8) : {us == Lv.Vars(T.Kept{zr, zl, zp, zf, za, zs, zt, _, m}, o) : Tr.Vs()}
  e

def at.of(z: T.Kept, o: Lv.Other, d: S.Cpu, +us: Tr.Vs(), +m: Mm.Buffers, +two: U32, +run: U32, +e: {us == Lv.Vars(z, o) : Tr.Vs()}, c: S.Vars.cpu(us, d), t: S.Vars.has(us, Ma.Two(), two), r: S.Vars.has(us, Ma.Run(), run)) ->
  Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o2 => At(us, m, d, two, run, left, o2)>>:
  match z o d:
    case T.Kept{+zr, +zl, +zp, +zf, +za, +zs, +zt, +zc, +zm} Lv.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm} S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      (zl, (Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, at.eq(us, m, two, run, zr, zl, zp, zf, za, zs, zt, zc, Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, pc, fp, alt, sp, acc, e,
        (%e : S.Vars.cpu(_, S.Cpu{pc, fp, alt, sp, acc}); c), (%e : S.Vars.has(_, Ma.Two(), two); t), (%e : S.Vars.has(_, Ma.Run(), run); r))))

def at.split(+us: Tr.Vs(), +m: Mm.Buffers, +d: S.Cpu, +two: Nat, +run: U32, f: Form(us, m), +c: S.Vars.cpu(us, d), +t: S.Vars.has(us, Ma.Two(), Gr.U(two)), +r: S.Vars.has(us, Ma.Run(), run)) -> Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => At(us, m, d, Gr.U(two), run, left, o)>>:
  (+z, f1) = f
  (+o, f2) = f1
  (e, _) = f2
  at.of(z, o, d, us, m, Gr.U(two), run, e, c, t, r)

# LEMMA
def at(+us: Tr.Vs(), +m: Mm.Buffers, +d: S.Cpu, +two: Nat, +run: U32, f: Tr.From(two, us, d), +r: S.Vars.has(us, Ma.Run(), run)) -> Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => At(us, m, d, Gr.U(two), run, left, o)>>:
  (full, f1) = f
  (c, t) = f1
  at.split(us, m, d, two, run, form(us, m, full), c, t, r)

# The buffers of the model
# ------------------------
#
# The host writes some of the first words of control of the model: those that the program never reads, and the status as it is

def Ok(ws: List<&2, Lo.Low>, +a: Bool, +b: Bool) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Lo.Low{+i, _}, rest}:
      K.P2(Gc.Alt(Yes(F.Free(i, a, b)), {i == 0 : U32}), Ok(rest, a, b))

def lows.at(ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +c: U32, h: Lo.Lows(ws, m, z), +g: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(z, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  match ws:
    case Nil{}:
      Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffer>, d => Mm.Buffers.at(d, c), z, m, Equal.sym(Mm.Buffers, m, z, h))
    case Con{Lo.Low{+i, +x}, +rest}:
      (+d, h1) = h
      (_, h2) = h1
      (w, h3) = h2
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, c), Mm.Buffers.at(d, c), Mm.Buffers.at(m, c), lows.at(rest, d, z, c, h3, g), Sa.at.stays(m, 0, i, x, d, c, w, g))

def apart.if(e: Bool, +i: U32, +j: U32, +a: Bool, +b: Bool, +he: {U32.is_eq(j, i) == e : Bool}, k: Gc.Alt(Yes(F.Free(i, a, b)), {i == 0 : U32}), +f: {F.Free(j, a, b) == False{} : Bool}, +nz: {U32.is_eq(j, 0) == False{} : Bool}) -> Yes(Bool.not(e)):
  match e k:
    case False{} _:
      {==}
    case True{} Inl{t}:
      K.ft(Yes(False{}), Equal.trans(Bool, True{}, F.Free(j, a, b), False{}, (%Equal.sym(U32, j, i, Q.eq.of(j, i, he)) : {True{} == F.Free(_, a, b) : Bool}; Equal.sym(Bool, F.Free(i, a, b), True{}, t)), f))
    case True{} Inr{z}:
      K.ft(Yes(False{}), (%nz : {True{} == _ : Bool}; (%z : {True{} == U32.is_eq(j, _) : Bool}; Equal.sym(Bool, U32.is_eq(j, i), True{}, he))))

def lows.keep(ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +j: U32, +a: Bool, +b: Bool, h: Lo.Lows(ws, m, z), ok: Ok(ws, a, b), +f: {F.Free(j, a, b) == False{} : Bool}, +nz: {U32.is_eq(j, 0) == False{} : Bool}) -> {Me.Read(z, 0, j) == Me.Read(m, 0, j) : Mu()}:
  match ws:
    case Nil{}:
      Equal.cong(Mm.Buffers, Mu(), d => Me.Read(d, 0, j), z, m, Equal.sym(Mm.Buffers, m, z, h))
    case Con{Lo.Low{+i, +x}, +rest}:
      (+d, h1) = h
      (_, h2) = h1
      (w, h3) = h2
      (k, ks) = ok
      Equal.trans(Mu(), Me.Read(z, 0, j), Me.Read(d, 0, j), Me.Read(m, 0, j), lows.keep(rest, d, z, j, a, b, h3, ks, f, nz), W.other(m, 0, i, x, d, 0, j, w, apart.if(U32.is_eq(j, i), i, j, a, b, {==}, k, f, nz)))

def word.zero(zo: Bool, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +j: U32, +a: Bool, +b: Bool, +h: Lo.Lows(ws, m, z), +ok: Ok(ws, a, b), +z0: {Me.Read(z, 0, 0) == Me.Read(m, 0, 0) : Mu()}, +e: {U32.is_eq(j, 0) == zo : Bool}, +f: {F.Free(j, a, b) == False{} : Bool}, o: L.Wd(L.Pt{m, v, a, b}, j)) -> L.Wd(L.Pt{z, v, a, b}, j):
  match zo o:
    case _ Inl{t}:
      Inl{t}
    case True{} Inr{s}:
      Inr{Equal.trans(Mu(), Me.Read(z, 0, j), Me.Read(m, 0, j), Me.Read(v, 0, j), (%Equal.sym(U32, j, 0, Q.eq.of(j, 0, e)) : {Me.Read(z, 0, _) == Me.Read(m, 0, _) : Mu()}; z0), s)}
    case False{} Inr{s}:
      Inr{Equal.trans(Mu(), Me.Read(z, 0, j), Me.Read(m, 0, j), Me.Read(v, 0, j), lows.keep(ws, m, z, j, a, b, h, ok, f, e), s)}

def word.one(fr: Bool, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +j: U32, +a: Bool, +b: Bool, +h: Lo.Lows(ws, m, z), +ok: Ok(ws, a, b), +z0: {Me.Read(z, 0, 0) == Me.Read(m, 0, 0) : Mu()}, +f: {F.Free(j, a, b) == fr : Bool}, o: L.Wd(L.Pt{m, v, a, b}, j)) -> L.Wd(L.Pt{z, v, a, b}, j):
  match fr:
    case True{}:
      Inl{f}
    case False{}:
      word.zero(U32.is_eq(j, 0), ws, m, z, v, j, a, b, h, ok, z0, {==}, f, o)

def words(n: Nat, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +a: Bool, +b: Bool, +h: Lo.Lows(ws, m, z), +ok: Ok(ws, a, b), +z0: {Me.Read(z, 0, 0) == Me.Read(m, 0, 0) : Mu()}, o: Sa.All(~L.Pt, ~L.Wd, L.Pt{m, v, a, b}, n)) -> Sa.All(~L.Pt, ~L.Wd, L.Pt{z, v, a, b}, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (x, y) = o
      (word.one(F.Free(Gr.U(p), a, b), ws, m, z, v, Gr.U(p), a, b, h, ok, z0, {==}, x), words(p, ws, m, z, v, a, b, h, ok, z0, y))

def mems(n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +e: {Mm.Buffers.at(z, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}, h: L.Mems(n, hs, m, v)) -> L.Mems(n, hs, z, v):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (x, y) = h
      ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 1), Mm.Buffers.at(m, 1), e) : Sa.Opt(Sa.Else(Me.Read(v, 1, Gr.U(p)), Sa.Fst(hs, Gr.U(p))), Sa.Raw.of(_, Gr.U(p))); x), mems(p, hs, m, z, v, e, y))

def size.to(+m: Mm.Buffers, +z: Mm.Buffers, +c: U32, +x: Mu(), e: {W.Size(z, c) == W.Size(m, c) : Mu()}, h: {x == W.Size(m, c) : Mu()}) -> {x == W.Size(z, c) : Mu()}:
  Equal.trans(Mu(), x, W.Size(m, c), W.Size(z, c), h, Equal.sym(Mu(), W.Size(z, c), W.Size(m, c), e))

def pages.to(+m: Mm.Buffers, +z: Mm.Buffers, +c: U32, +p: U32, +e: {W.Size(z, c) == W.Size(m, c) : Mu()}, h: F.Pages(m, c, p)) -> F.Pages(z, c, p):
  (a, b) = h
  (a, Equal.trans(Mu(), W.Size(z, c), W.Size(m, c), Some{U32.mul(p, 16384)}, e, b))

def told.to(+m: Mm.Buffers, +z: Mm.Buffers, +i: U32, e: F.Word.same(m, z, i), h: F.Untold(m, i)) -> F.Untold(z, i):
  Equal.trans(Mu(), Me.Read(z, 0, i), Me.Read(m, 0, i), Some{65536}, e, h)

def word.to(+m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +i: U32, e: F.Word.same(m, z, i), h: F.Word.same(m, v, i)) -> F.Word.same(z, v, i):
  Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(m, 0, i), Me.Read(z, 0, i), h, Equal.sym(Mu(), Me.Read(z, 0, i), Me.Read(m, 0, i), e))

def two.to(+m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +e: F.Word.same(m, z, 38), h: Lr.Two(m, v)) -> Lr.Two(z, v):
  match h:
    case Inl{a}:
      Inl{word.to(m, z, v, 38, e, a)}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{a}}:
      Inr{Inr{told.to(m, z, 38, e, a)}}

def thirty.to(+m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +p: U32, +q: U32, +e: F.Word.same(m, z, 34), h: Lr.Thirty(m, v, p, q)) -> Lr.Thirty(z, v, p, q):
  match h:
    case Inl{a}:
      Inl{word.to(m, z, v, 34, e, a)}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{a}}}:
      Inr{Inr{Inr{told.to(m, z, 34, e, a)}}}

def one.to(+m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +s1: F.Size.same(m, z, 1), +e: F.Word.same(m, z, 34), h: Lr.One(m, v)) -> Lr.One(z, v):
  (+p, h1) = h
  (+q, h2) = h1
  (l, h3) = h2
  (h4, t) = h3
  (a, b) = h4
  (p, (q, (l, ((pages.to(m, z, 1, p, s1, a), b), thirty.to(m, z, v, p, q, e, t)))))

def pages.like(host: Bool, +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +s1: F.Size.same(m, z, 1), +s2: F.Size.same(m, z, 2), +e4: F.Word.same(m, z, 34), +e8: F.Word.same(m, z, 38), h: F.Pages.like(host, m, v)) -> F.Pages.like(host, z, v):
  match host h:
    case True{} Tuple{Tuple{a, b}, c}:
      ((size.to(m, z, 2, W.Size(v, 2), s2, a), two.to(m, z, v, e8, b)), one.to(m, z, v, s1, e4, c))
    case False{} Tuple{a, b}:
      (word.to(m, z, v, 34, e4, a), word.to(m, z, v, 38, e8, b))

def even(host: Bool, +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +s1: F.Size.same(m, z, 1), h: L.Even(host, m, v)) -> L.Even(host, z, v):
  match host h:
    case True{} Inl{a}:
      Inl{size.to(m, z, 1, W.Size(v, 1), s1, a)}
    case True{} Inr{b}:
      Inr{b}
    case False{} _:
      Unit{}

def less(+m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +b: U32, +s: F.Size.same(m, z, b), h: Sa.Less(m, v, b)) -> Sa.Less(z, v, b):
  (+p, h1) = h
  (e, l) = h1
  (p, (Equal.trans(Mu(), W.Size(z, b), W.Size(m, b), Some{p}, s, e), l))

def lesses(+m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +s0: F.Size.same(m, z, 0), +s1: F.Size.same(m, z, 1), +s2: F.Size.same(m, z, 2), h: Sa.Lesses(m, v)) -> Sa.Lesses(z, v):
  (a, h1) = h
  (b, c) = h1
  (less(m, z, v, 0, s0, a), (less(m, z, v, 1, s1, b), less(m, z, v, 2, s2, c)))

def mats(+n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +a1: {Mm.Buffers.at(z, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}, +a2: {Mm.Buffers.at(z, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, +s0: F.Size.same(m, z, 0), +s1: F.Size.same(m, z, 1), +s2: F.Size.same(m, z, 2), h: L.Mats(n, hs, m, v)) -> L.Mats(n, hs, z, v):
  (a, h1) = h
  (b, c) = h1
  (mems(n, hs, m, z, v, a1, a), ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 2), Mm.Buffers.at(m, 2), a2) : {Sa.Words.of(_) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}; b), lesses(m, z, v, s0, s1, s2, c)))

def fixed(+two: Nat, +n: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +a3: {Mm.Buffers.at(z, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, +s0: F.Size.same(m, z, 0), +e1: F.Word.same(m, z, 1), h: L.Fixed(two, n, m, v)) -> L.Fixed(two, n, z, v):
  (a, h1) = h
  (b, h2) = h1
  (c, h3) = h2
  (d, h4) = h3
  (g, l) = h4
  (Equal.trans(Mu(), W.Size(z, 0), W.Size(m, 0), Some{Gr.U(Sl.Slice.size(two))}, s0, a), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), a3, b), (Equal.trans(Mu(), Me.Read(z, 0, 1), Me.Read(m, 0, 1), Some{0}, e1, c),
    ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 3), Mm.Buffers.at(m, 3), a3) : {W.Read.at(_, 4) == Some{Gr.U(two)} : Mu()}; d), (Lo.big.move(m, z, g, s0), l)))))

# LEMMA
def sim(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +h: Lo.Lows(ws, m, z), +ok: Ok(ws, F.Asked(v), waits), +z0: {Me.Read(z, 0, 0) == Me.Read(m, 0, 0) : Mu()}, +e1: F.Word.same(m, z, 1), s: L.Sim(host, two, n, waits, hs, m, v)) -> L.Sim(host, two, n, waits, hs, z, v):
  (a, s1) = s
  (b, s2) = s1
  (b1, b2) = b
  (c, d) = s2
  +n0 = {Lo.size(ws, m, z, 0, h) : F.Size.same(m, z, 0)}
  +n1 = {Lo.size(ws, m, z, 1, h) : F.Size.same(m, z, 1)}
  +n2 = {Lo.size(ws, m, z, 2, h) : F.Size.same(m, z, 2)}
  (words(Sl.Slice.size(two), ws, m, z, v, F.Asked(v), waits, h, ok, z0, a), ((pages.like(host, m, z, v, n1, n2, Lo.other(ws, m, z, 0, 34, h, {==}), Lo.other(ws, m, z, 0, 38, h, {==}), b1), even(host, m, z, v, n1, b2)),
    (mats(n, hs, m, z, v, lows.at(ws, m, z, 1, h, {==}), lows.at(ws, m, z, 2, h, {==}), n0, n1, n2, c), fixed(two, n, m, z, v, lows.at(ws, m, z, 3, h, {==}), n0, e1, d))))

# no word of ws is the word j
def Off(ws: List<&2, Lo.Low>, +j: U32) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Lo.Low{+i, _}, rest}:
      K.P2(Yes(W.Apart(0, i, 0, j)), Off(rest, j))

def lows.off(ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +j: U32, h: Lo.Lows(ws, m, z), o: Off(ws, j)) -> F.Word.same(m, z, j):
  match ws:
    case Nil{}:
      Equal.cong(Mm.Buffers, Mu(), d => Me.Read(d, 0, j), z, m, Equal.sym(Mm.Buffers, m, z, h))
    case Con{Lo.Low{+i, +x}, +rest}:
      (+d, h1) = h
      (_, h2) = h1
      (w, h3) = h2
      (k, ks) = o
      Equal.trans(Mu(), Me.Read(z, 0, j), Me.Read(d, 0, j), Me.Read(m, 0, j), lows.off(rest, d, z, j, h3, ks), W.other(m, 0, i, x, d, 0, j, w, k))

