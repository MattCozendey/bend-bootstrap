# Each frame that the source program has is a place
# =================================================
#
# A turn starts with no frame. So each frame of a def that waits was pushed at some step of the turn, by the code of a block.
# This step is a path of the law (../../../Pair/partner.bend), and the frame is the place there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/waits.bend as Wt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/walk_flow.bend as Wf
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../shared/target.bend as Tg
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ./joined_call.bend as J
import ./state.bend as Sa

def Bs() -> Data:
  List<&2, Fl.Block>

def Fms() -> Data:
  List<&2, Fl.Frame>

# x is one of the frames fs
def In(+x: Fl.Frame, fs: Fms()) -> Data:
  match fs:
    case Nil{}:
      Empty
    case Con{+f, rest}:
      Either<&2, &2, {f == x : Fl.Frame}, In(x, rest)>

def Fn.is_own(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, _}:
      True{}
    case Nt.Fn.rt{_}:
      False{}

def Frame.is_own(x: Fl.Frame) -> Bool:
  match x:
    case Fl.Frame{f, _}:
      Fn.is_own(f)

# its function comes from a def, and not from the runtime
def Own(+x: Fl.Frame) -> Data:
  {Frame.is_own(x) == True{} : Bool}

def At(+x: Fl.Frame, +t: Fl.Step) -> Data:
  In(x, Ss.Step.frames(t))

def no.frame(-G: Type, h: Empty) -> G:
  Empty.absurd(G, h)

# What the end of a block does with the frames
# --------------------------------------------

def in.start(z: Bool, +x: Fl.Frame, +c: Fl.Code, +vs: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.start(z, c, vs, fs))) -> In(x, fs):
  match z:
    case True{}:
      h
    case False{}:
      no.frame(In(x, fs), h)

def in.enter(b: Maybe<&2, Fl.Block>, +x: Fl.Frame, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.enter(b, w, vs, fs))) -> In(x, fs):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      in.start(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), x, c, vs, fs, h)
    case None{}:
      no.frame(In(x, fs), h)

def in.app.if(y: Bool, z: Bool, +x: Fl.Frame, +c: Fl.Code, +vs: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.app.if(y, z, c, vs, fs))) -> In(x, fs):
  match y:
    case True{}:
      in.start(z, x, c, vs, fs, h)
    case False{}:
      no.frame(In(x, fs), h)

def in.app.enter(b: Maybe<&2, Fl.Block>, +x: Fl.Frame, +d: Bool, +vs: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.app.enter(b, d, vs, fs))) -> In(x, fs):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      in.app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), x, c, vs, fs, h)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      no.frame(In(x, fs), h)
    case None{}:
      no.frame(In(x, fs), h)

def in.ret(+bs: Bs(), +x: Fl.Frame, +v: Fl.Val, fs: Fms(), h: At(x, Fl.Step.ret(bs, v, fs))) -> In(x, fs):
  match fs:
    case Nil{}:
      h
    case Con{Fl.Frame{+f, +vs}, +rest}:
      Inr{in.enter(Fl.Block.find(bs, f), x, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest, h)}

# a frame of the runtime is not own
def in.rt(+f: Fl.Frame, +x: Fl.Frame, +own: Own(x), +fs: Fms(), no: {Frame.is_own(f) == False{} : Bool}, h: In(x, Con{f, fs})) -> In(x, fs):
  match h:
    case Inl{+e}:
      K.ft(In(x, fs), Equal.trans(Bool, True{}, Frame.is_own(f), False{}, Equal.sym(Bool, Frame.is_own(f), True{}, (%Equal.sym(Fl.Frame, f, x, e) : Own(_); own)), no))
    case Inr{i}:
      i

def rt.a(q: Bk.Quan, +vs: Fl.Val) -> {Frame.is_own(Fl.Frame{Fl.Rt.pair_a(q), vs}) == False{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def rt.b(q: Bk.Quan, +vs: Fl.Val) -> {Frame.is_own(Fl.Frame{Fl.Rt.pair_b(q), vs}) == False{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def rt.apply(t: Bool, +vs: Fl.Val) -> {Frame.is_own(Fl.Frame{Fl.Rt.apply(t), vs}) == False{} : Bool}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

def in.pair(z: Bool, +x: Fl.Frame, +own: Own(x), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.eval.pair(z, q, a, b, fs))) -> In(x, fs):
  match z:
    case True{}:
      in.rt(Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}}, x, own, fs, rt.b(q, Fl.Val.con{a, Fl.Val.nil{}}), h)
    case False{}:
      in.rt(Fl.Frame{Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}}, x, own, fs, rt.a(q, Fl.Val.con{b, Fl.Val.nil{}}), h)

def in.two(t: Maybe<&2, Fl.Two>, +bs: Bs(), +x: Fl.Frame, +own: Own(x), +v: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.eval.two(bs, t, v, fs))) -> In(x, fs):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      in.pair(Cd.Quan.is_dead(q), x, own, q, a, b, fs, h)
    case None{}:
      in.ret(bs, x, v, fs, h)

def in.not(v: Fl.Val, +bs: Bs(), +x: Fl.Frame, +own: Own(x), +fs: Fms(), h: At(x, Fl.Step.eval.if(False{}, bs, v, fs))) -> In(x, fs):
  match v:
    case Fl.Val.exp{+f, +vs}:
      in.enter(Fl.Block.find(bs, f), x, Fl.Way.exp{}, vs, fs, h)
    case Fl.Val.lab{+a}:
      in.two(Fl.Val.two(Fl.Val.lab{a}), bs, x, own, Fl.Val.lab{a}, fs, h)
    case Fl.Val.rfl{}:
      in.two(Fl.Val.two(Fl.Val.rfl{}), bs, x, own, Fl.Val.rfl{}, fs, h)
    case Fl.Val.opq{}:
      in.two(Fl.Val.two(Fl.Val.opq{}), bs, x, own, Fl.Val.opq{}, fs, h)
    case Fl.Val.tup{+a, +b, +c}:
      in.two(Fl.Val.two(Fl.Val.tup{a, b, c}), bs, x, own, Fl.Val.tup{a, b, c}, fs, h)
    case Fl.Val.ctor{+a, +b}:
      in.two(Fl.Val.two(Fl.Val.ctor{a, b}), bs, x, own, Fl.Val.ctor{a, b}, fs, h)
    case Fl.Val.nat{+a}:
      in.two(Fl.Val.two(Fl.Val.nat{a}), bs, x, own, Fl.Val.nat{a}, fs, h)
    case Fl.Val.u32{+a}:
      in.two(Fl.Val.two(Fl.Val.u32{a}), bs, x, own, Fl.Val.u32{a}, fs, h)
    case Fl.Val.word{+a, +b}:
      in.two(Fl.Val.two(Fl.Val.word{a, b}), bs, x, own, Fl.Val.word{a, b}, fs, h)
    case Fl.Val.odd{+a}:
      in.two(Fl.Val.two(Fl.Val.odd{a}), bs, x, own, Fl.Val.odd{a}, fs, h)
    case Fl.Val.fun{+a, +b}:
      in.two(Fl.Val.two(Fl.Val.fun{a, b}), bs, x, own, Fl.Val.fun{a, b}, fs, h)
    case Fl.Val.nil{}:
      in.two(Fl.Val.two(Fl.Val.nil{}), bs, x, own, Fl.Val.nil{}, fs, h)
    case Fl.Val.con{+a, +b}:
      in.two(Fl.Val.two(Fl.Val.con{a, b}), bs, x, own, Fl.Val.con{a, b}, fs, h)

def in.eval(z: Bool, +bs: Bs(), +x: Fl.Frame, +own: Own(x), +v: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.eval.if(z, bs, v, fs))) -> In(x, fs):
  match z:
    case True{}:
      in.ret(bs, x, v, fs, h)
    case False{}:
      in.not(v, bs, x, own, fs, h)

def in.app(f: Fl.Val, +bs: Bs(), +x: Fl.Frame, +d: Bool, +y: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.app(bs, d, f, y, fs))) -> In(x, fs):
  match f:
    case Fl.Val.fun{+g, +vs}:
      in.app.enter(Fl.Block.find(bs, g), x, d, Fl.Val.con{y, vs}, fs, h)
    case Fl.Val.lab{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.rfl{}:
      no.frame(In(x, fs), h)
    case Fl.Val.opq{}:
      no.frame(In(x, fs), h)
    case Fl.Val.tup{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.ctor{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nat{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.u32{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.word{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.odd{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.exp{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nil{}:
      no.frame(In(x, fs), h)
    case Fl.Val.con{_, _}:
      no.frame(In(x, fs), h)

def in.apply.if(z: Bool, t: Bool, +bs: Bs(), +x: Fl.Frame, +own: Own(x), +f: Fl.Val, +y: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.apply.if(z, t, bs, f, y, fs))) -> In(x, fs):
  match z t:
    case True{} True{}:
      in.app(f, bs, x, True{}, y, fs, h)
    case True{} False{}:
      in.app(f, bs, x, True{}, y, fs, h)
    case False{} False{}:
      in.app(f, bs, x, False{}, y, fs, h)
    case False{} True{}:
      in.rt(Fl.Frame{Fl.Rt.app(), Fl.Val.con{f, Fl.Val.nil{}}}, x, own, fs, {==}, h)

def in.rest(xs: Fl.Val, +x: Fl.Frame, +own: Own(x), +t: Bool, +fs: Fms(), h: In(x, Fl.Step.apply.rest(t, xs, fs))) -> In(x, fs):
  match xs:
    case Fl.Val.nil{}:
      h
    case Fl.Val.lab{+a}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.lab{a}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.lab{a}, Fl.Val.nil{}}), h)
    case Fl.Val.rfl{}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}), h)
    case Fl.Val.opq{}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}), h)
    case Fl.Val.tup{+a, +b, +c}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.tup{a, b, c}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.tup{a, b, c}, Fl.Val.nil{}}), h)
    case Fl.Val.ctor{+a, +b}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.ctor{a, b}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.ctor{a, b}, Fl.Val.nil{}}), h)
    case Fl.Val.nat{+a}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.nat{a}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.nat{a}, Fl.Val.nil{}}), h)
    case Fl.Val.u32{+a}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.u32{a}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.u32{a}, Fl.Val.nil{}}), h)
    case Fl.Val.word{+a, +b}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.word{a, b}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.word{a, b}, Fl.Val.nil{}}), h)
    case Fl.Val.odd{+a}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.odd{a}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.odd{a}, Fl.Val.nil{}}), h)
    case Fl.Val.fun{+a, +b}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.fun{a, b}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.fun{a, b}, Fl.Val.nil{}}), h)
    case Fl.Val.exp{+a, +b}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.exp{a, b}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.exp{a, b}, Fl.Val.nil{}}), h)
    case Fl.Val.con{+a, +b}:
      in.rt(Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.con{a, b}, Fl.Val.nil{}}}, x, own, fs, rt.apply(t, Fl.Val.con{Fl.Val.con{a, b}, Fl.Val.nil{}}), h)

def in.apply.lab(y: Fl.Val, +bs: Bs(), +x: Fl.Frame, +own: Own(x), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +fs: Fms(), h: At(x, Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs))) -> In(x, fs):
  match y:
    case Fl.Val.con{+a, +rest}:
      in.rest(rest, x, own, t, fs, in.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, x, own, f, a, Fl.Step.apply.rest(t, rest, fs), h))
    case Fl.Val.lab{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.rfl{}:
      no.frame(In(x, fs), h)
    case Fl.Val.opq{}:
      no.frame(In(x, fs), h)
    case Fl.Val.tup{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.ctor{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nat{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.u32{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.word{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.odd{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.fun{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.exp{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nil{}:
      no.frame(In(x, fs), h)

def in.apply.con(a: Fl.Val, +bs: Bs(), +x: Fl.Frame, +own: Own(x), +t: Bool, +f: Fl.Val, +y: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, fs))) -> In(x, fs):
  match a:
    case Fl.Val.lab{+q}:
      in.apply.lab(y, bs, x, own, t, f, q, fs, h)
    case Fl.Val.rfl{}:
      no.frame(In(x, fs), h)
    case Fl.Val.opq{}:
      no.frame(In(x, fs), h)
    case Fl.Val.tup{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.ctor{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nat{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.u32{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.word{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.odd{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.fun{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.exp{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nil{}:
      no.frame(In(x, fs), h)
    case Fl.Val.con{_, _}:
      no.frame(In(x, fs), h)

def in.apply(xs: Fl.Val, +bs: Bs(), +x: Fl.Frame, +own: Own(x), +t: Bool, +f: Fl.Val, +fs: Fms(), h: At(x, Fl.Step.apply(bs, t, f, xs, fs))) -> In(x, fs):
  match xs:
    case Fl.Val.nil{}:
      in.ret(bs, x, f, fs, h)
    case Fl.Val.con{+a, +y}:
      in.apply.con(a, bs, x, own, t, f, y, fs, h)
    case Fl.Val.lab{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.rfl{}:
      no.frame(In(x, fs), h)
    case Fl.Val.opq{}:
      no.frame(In(x, fs), h)
    case Fl.Val.tup{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.ctor{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nat{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.u32{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.word{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.odd{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.fun{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.exp{_, _}:
      no.frame(In(x, fs), h)

def in.min.of(m: Maybe<Bk.Term>, +bs: Bs(), +x: Fl.Frame, +fs: Fms(), h: At(x, Fl.Step.min.of(m, bs, fs))) -> In(x, fs):
  match m:
    case Some{Bk.Term.Lab{+k}}:
      in.ret(bs, x, Fl.Val.lab{k}, fs, h)
    case Some{Bk.Term.Var{_}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Ref{_}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Ann{_, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Let{_, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Typ{_}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Min{_, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.All{_, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Lam{_, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.App{_, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Sig{_, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Tup{_, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Prj{_}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Enu{_}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Mat{_, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Efq{}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Eql{_, _, _}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Rfl{}}:
      no.frame(In(x, fs), h)
    case Some{Bk.Term.Rwt{_, _, _}}:
      no.frame(In(x, fs), h)
    case None{}:
      no.frame(In(x, fs), h)

def in.min.lab(+i: List<&2, Word(8n)>, b: Fl.Val, +bs: Bs(), +x: Fl.Frame, +fs: Fms(), h: At(x, Fl.Step.min(Fl.Val.lab{i}, b, bs, fs))) -> In(x, fs):
  match b:
    case Fl.Val.lab{+j}:
      in.min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, x, fs, h)
    case Fl.Val.rfl{}:
      no.frame(In(x, fs), h)
    case Fl.Val.opq{}:
      no.frame(In(x, fs), h)
    case Fl.Val.tup{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.ctor{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nat{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.u32{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.word{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.odd{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.fun{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.exp{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nil{}:
      no.frame(In(x, fs), h)
    case Fl.Val.con{_, _}:
      no.frame(In(x, fs), h)

def in.min(a: Fl.Val, +b: Fl.Val, +bs: Bs(), +x: Fl.Frame, +fs: Fms(), h: At(x, Fl.Step.min(a, b, bs, fs))) -> In(x, fs):
  match a:
    case Fl.Val.lab{+i}:
      in.min.lab(i, b, bs, x, fs, h)
    case Fl.Val.rfl{}:
      no.frame(In(x, fs), h)
    case Fl.Val.opq{}:
      no.frame(In(x, fs), h)
    case Fl.Val.tup{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.ctor{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nat{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.u32{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.word{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.odd{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.fun{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.exp{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nil{}:
      no.frame(In(x, fs), h)
    case Fl.Val.con{_, _}:
      no.frame(In(x, fs), h)

def in.with(m: Maybe<&2, Fl.Val>, +x: Fl.Frame, +fs: Fms(), -k: Fl.Val -> Fl.Step, go: @+v: Fl.Val -> At(x, k(v)) -> In(x, fs), h: At(x, Fl.Step.with(m, k))) -> In(x, fs):
  match m:
    case Some{+v}:
      go(v, h)
    case None{}:
      no.frame(In(x, fs), h)

def in.with2(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +x: Fl.Frame, +fs: Fms(), -k: Fl.Val -> Fl.Val -> Fl.Step, go: @+v: Fl.Val -> @+w: Fl.Val -> At(x, k(v)(w)) -> In(x, fs), h: At(x, Fl.Step.with2(m, n, k))) -> In(x, fs):
  match m n:
    case Some{+v} Some{+w}:
      go(v, w, h)
    case Some{_} None{}:
      no.frame(In(x, fs), h)
    case None{} Some{_}:
      no.frame(In(x, fs), h)
    case None{} None{}:
      no.frame(In(x, fs), h)

def in.leaves(c: Fl.Code, +l: A.T(Ex.Leaver(c)), +bs: Bs(), +x: Fl.Frame, +own: Own(x), +e: Fl.Val, +fs: Fms(), h: At(x, Fl.State.step.of(bs, Fl.State{c, e, fs}))) -> In(x, fs):
  match c:
    case Fl.Code.ret{+a}:
      in.with(Fl.Atom.val(e, a), x, fs, v => Fl.Step.ret(bs, v, fs), +v => i => in.ret(bs, x, v, fs, i), h)
    case Fl.Code.eval{+a}:
      in.with(Fl.Atom.val(e, a), x, fs, v => Fl.Step.eval(bs, v, fs), +v => i => in.eval(Fl.Val.is_data(v), bs, x, own, v, fs, i), h)
    case Fl.Code.app{+d, +a, +b}:
      in.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x, fs, v => w => Fl.Step.app(bs, d, v, w, fs), +v => +w => i => in.app(v, bs, x, d, w, fs, i), h)
    case Fl.Code.apply{+t, +a, +b}:
      in.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x, fs, v => w => Fl.Step.apply(bs, t, v, w, fs), +v => +w => i => in.apply(w, bs, x, own, t, v, fs, i), h)
    case Fl.Code.jump{+f, +as}:
      in.with(Fl.Atom.vals(e, as), x, fs, vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs), +vs => i => in.enter(Fl.Block.find(bs, f), x, Fl.Way.run{}, vs, fs, i), h)
    case Fl.Code.min{+a, +b}:
      in.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x, fs, v => w => Fl.Step.min(v, w, bs, fs), +v => +w => i => in.min(v, w, bs, x, fs, i), h)
    case Fl.Code.stuck{}:
      no.frame(In(x, fs), h)
    case Fl.Code.op{_, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.push{_, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.open{_, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.split{_, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.unpair{_, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.pair{_, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.data{_, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.rfl{_, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.mat{_, _, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.norm{_, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.more{_, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.num{_, _, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.test{_, _, _, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.len{_, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.at{_, _, _, _, _}:
      K.ff(In(x, fs), l)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.ff(In(x, fs), l)

# One step
# --------

# the step t of a run is the push of the frame x
def Pushes(+t: Fl.Step, +x: Fl.Frame) -> Data:
  {Pa.Step.fork(t) == Some{Pa.Place{x, [0n]}} : Maybe<&2, Pa.Place>}

def Came(+c: Fl.Code, +e: Fl.Val, +fs: Fms(), +x: Fl.Frame) -> Data:
  Either<&2, &2, In(x, fs), Pushes(Fl.Step.next{Fl.State{c, e, fs}}, x)>

def came.act(o: Ac.Act, +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +x: Fl.Frame, h: At(x, Ac.Act.step(o, e, fs))) -> Came(c, e, fs, x):
  match o:
    case Ac.Act.stay{_}:
      Inl{h}
    case Ac.Act.bind{_, _}:
      Inl{h}
    case Ac.Act.stuck{}:
      no.frame(Came(c, e, fs, x), h)
    case Ac.Act.wrong{}:
      no.frame(Came(c, e, fs, x), h)

def came.inner(+bs: Bs(), +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +x: Fl.Frame, i: Ac.Instr(bs, c, Nil{}, e, c0 => k0 => Ac.Good(Ac.Want.kid{c}, c0, k0)), h: At(x, Fl.State.step(bs, Fl.State{c, e, fs}))) -> Came(c, e, fs, x):
  (+o, (_, f)) = i
  came.act(o, c, e, fs, x, (%f(e, A.same.refl(Nil{}, e), fs) : At(x, _); h))

def push.is(+f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +fs: Fms(), +x: Fl.Frame, +vs: Fl.Val, +q: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, h: In(x, Con{Fl.Frame{f, vs}, fs})) -> Came(Fl.Code.push{f, as, d}, e, fs, x):
  match h:
    case Inl{g}:
      Inr{(%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(e, as), Some{vs}, q) : {Maybe.bind(&2, Fl.Val, Pa.Place, _, ws => Some{Pa.Place{Fl.Frame{f, ws}, [0n]}}) == Some{Pa.Place{x, [0n]}} : Maybe<&2, Pa.Place>};
        Equal.cong(Fl.Frame, Maybe<&2, Pa.Place>, z => Some{Pa.Place{z, [0n]}}, Fl.Frame{f, vs}, x, g))}
    case Inr{i}:
      Inl{i}

def came.push(m: Maybe<&2, Fl.Val>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +fs: Fms(), +x: Fl.Frame, +q: {Fl.Atom.vals(e, as) == m : Maybe<&2, Fl.Val>}, h: At(x, Fl.Step.with(m, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}))) ->
  Came(Fl.Code.push{f, as, d}, e, fs, x):
  match m:
    case Some{+vs}:
      push.is(f, as, d, e, fs, x, vs, q, h)
    case None{}:
      no.frame(Came(Fl.Code.push{f, as, d}, e, fs, x), h)

def came.if(z: Bool, +c: Fl.Code, +l: A.T(Ex.Leaver(c)), +bs: Bs(), +e: Fl.Val, +fs: Fms(), +x: Fl.Frame, +own: Own(x), h: At(x, Fl.State.step.if(z, bs, Fl.State{c, e, fs}))) -> Came(c, e, fs, x):
  match z:
    case True{}:
      Inl{in.leaves(c, l, bs, x, own, e, fs, h)}
    case False{}:
      no.frame(Came(c, e, fs, x), h)

def came.way(+bs: Bs(), +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +x: Fl.Frame, +own: Own(x), w: P.Way(c), h: At(x, Fl.State.step(bs, Fl.State{c, e, fs}))) -> Came(c, e, fs, x):
  match w:
    case Inl{Tuple{+t, _}}:
      came.inner(bs, c, e, fs, x, Ac.inner(bs, Nil{}, e, Ac.Want.kid{c}, c, t, Wt.nexts.kid(c)), h)
    case Inr{Inl{+t}}:
      came.if(Fl.State.is_fine(Fl.State{c, e, fs}), c, t, bs, e, fs, x, own, h)
    case Inr{Inr{Tuple{+f, Tuple{+as, Tuple{+d, +q}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{f, as, d}, q) : Came(_, e, fs, x)
      came.push(Fl.Atom.vals(e, as), f, as, d, e, fs, x, {==}, (%q : At(x, Fl.State.step(bs, Fl.State{_, e, fs})); h))

# a frame after a step was there before it, or the step pushes it
def came(+bs: Bs(), u: Fl.State, +x: Fl.Frame, +own: Own(x), h: At(x, Fl.State.step(bs, u))) -> Either<&2, &2, At(x, Fl.Step.next{u}), Pushes(Fl.Step.next{u}, x)>:
  match u:
    case Fl.State{+c, +e, +fs}:
      came.way(bs, c, e, fs, x, own, P.way(c), h)

# A run
# -----

# some step of the run from s pushes x
def Born(+bs: Bs(), +s: Fl.Step, +x: Fl.Frame) -> Data:
  J.Ex(Nat, j => Pushes(Fl.State.run(j, bs, s), x))

def born.came(+bs: Bs(), +u: Fl.State, +x: Fl.Frame, h: Either<&2, &2, At(x, Fl.Step.next{u}), Pushes(Fl.Step.next{u}, x)>) -> Either<&2, &2, At(x, Fl.Step.next{u}), Born(bs, Fl.Step.next{u}, x)>:
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{(0n, b)}

def born.next(+bs: Bs(), +u: Fl.State, +x: Fl.Frame, +own: Own(x), h: Either<&2, &2, At(x, Fl.State.step(bs, u)), Born(bs, Fl.State.step(bs, u), x)>) -> Either<&2, &2, At(x, Fl.Step.next{u}), Born(bs, Fl.Step.next{u}, x)>:
  match h:
    case Inl{i}:
      born.came(bs, u, x, came(bs, u, x, own, i))
    case Inr{Tuple{+j, b}}:
      Inr{(1n+j, b)}

def born(m: Nat, +bs: Bs(), s: Fl.Step, +x: Fl.Frame, +own: Own(x), h: At(x, Fl.State.run(m, bs, s))) -> Either<&2, &2, At(x, s), Born(bs, s, x)>:
  match m s:
    case 0n Fl.Step.next{+u}:
      Inl{h}
    case 1n+(+n) Fl.Step.next{+u}:
      born.next(bs, u, x, own, born(n, bs, Fl.State.step(bs, u), x, own, h))
    case 0n Fl.Step.done{+v}:
      no.frame(Either<&2, &2, At(x, Fl.Step.done{v}), Born(bs, Fl.Step.done{v}, x)>, h)
    case 0n Fl.Step.stuck{}:
      no.frame(Either<&2, &2, At(x, Fl.Step.stuck{}), Born(bs, Fl.Step.stuck{}, x)>, h)
    case 0n Fl.Step.wrong{}:
      no.frame(Either<&2, &2, At(x, Fl.Step.wrong{}), Born(bs, Fl.Step.wrong{}, x)>, h)
    case 1n+(+n) Fl.Step.done{+v}:
      no.frame(Either<&2, &2, At(x, Fl.Step.done{v}), Born(bs, Fl.Step.done{v}, x)>, h)
    case 1n+(+n) Fl.Step.stuck{}:
      no.frame(Either<&2, &2, At(x, Fl.Step.stuck{}), Born(bs, Fl.Step.stuck{}, x)>, h)
    case 1n+(+n) Fl.Step.wrong{}:
      no.frame(Either<&2, &2, At(x, Fl.Step.wrong{}), Born(bs, Fl.Step.wrong{}, x)>, h)

def start.none(k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), +x: Fl.Frame, h: At(x, Fl.Step.next{Fs.Turn.start(k, i)})) -> Empty:
  match k:
    case None{}:
      h
    case Some{_}:
      h

def born.turn(+bs: Bs(), +k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), +x: Fl.Frame, h: Either<&2, &2, At(x, Fl.Step.next{Fs.Turn.start(k, i)}), Born(bs, Fl.Step.next{Fs.Turn.start(k, i)}, x)>) -> Born(bs, Fl.Step.next{Fs.Turn.start(k, i)}, x):
  match h:
    case Inl{a}:
      no.frame(Born(bs, Fl.Step.next{Fs.Turn.start(k, i)}, x), start.none(k, i, x, a))
    case Inr{b}:
      b

# The turns before
# ----------------

def fork.turn(t: Nat, +n: Nat, +bs: Bs(), +k0: Maybe<&2, Fl.Val>, +i0: Tg.Bytes(), rs: List<&2, Tg.Bytes()>, +us: List<&2, Tg.Bytes()>, asked: List<&2, Tg.Bytes()>, +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(), +steps: Nat, +p: Pa.Place,
  h: Sa.Turns.at(t, n, bs, k0, i0, rs, us, asked, k, j), +e: {Pa.Step.fork(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == Some{p} : Maybe<&2, Pa.Place>}) -> {Pa.Turn.fork(bs, n, t, steps, k0, i0, rs) == Some{p} : Maybe<&2, Pa.Place>}:
  match t rs asked:
    case 0n +vs Nil{}:
      match h:
        case Tuple{+a, Tuple{+b, _}}:
          %Equal.sym(Maybe<&2, Fl.Val>, k0, k, a) : {Pa.Step.fork(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(_, i0)})) == Some{p} : Maybe<&2, Pa.Place>}
          %Equal.sym(Tg.Bytes(), i0, j, b) : {Pa.Step.fork(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, _)})) == Some{p} : Maybe<&2, Pa.Place>}
          e
    case 1n+(+m) Con{+r, +rest} Con{+a, +more}:
      match h:
        case Tuple{+f, Tuple{+q, +w}}:
          %Equal.sym(Fs.Turn, Fs.Flow.turn(n, bs, k0, i0), Fs.Turn.ask{a, f}, q) : {Pa.Turn.after(_, next => Pa.Turn.fork(bs, n, m, steps, Some{next}, r, rest)) == Some{p} : Maybe<&2, Pa.Place>}
          fork.turn(m, n, bs, Some{f}, r, rest, us, more, k, j, steps, p, w, e)
    case 0n +vs Con{_, _}:
      no.frame({Pa.Turn.fork(bs, n, 0n, steps, k0, i0, vs) == Some{p} : Maybe<&2, Pa.Place>}, h)
    case 1n+(+m) Nil{} +more:
      no.frame({Pa.Turn.fork(bs, n, 1n+m, steps, k0, i0, Nil{}) == Some{p} : Maybe<&2, Pa.Place>}, h)
    case 1n+(+m) Con{+r, +rest} Nil{}:
      no.frame({Pa.Turn.fork(bs, n, 1n+m, steps, k0, i0, Con{r, rest}) == Some{p} : Maybe<&2, Pa.Place>}, h)

# The law
# -------

# some path of the run r leads to the frame x
def Is.place(r: Ro.Run, +x: Fl.Frame) -> Data:
  match r:
    case Ro.Run{+q, _, +i, +rs}:
      J.Ex(Pa.Path, path => {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{x, [0n]}} : Maybe<&2, Pa.Place>})

def Blocks(r: Ro.Run) -> Bs():
  match r:
    case Ro.Run{q, _, _, _}:
      Fs.Prog.blocks(q)

def place.born(+q: Fs.Prog, +y: Tg.Bytes(), +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +t: Nat, +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +asked: List<&2, Tg.Bytes()>, +n: Nat, +x: Fl.Frame,
  +w: Sa.Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j), h: Born(Fs.Prog.blocks(q), Fl.Step.next{Fs.Turn.start(k, j)}, x)) -> Is.place(Ro.Run{q, y, i, rs}, x):
  (+steps, +b) = h
  (Pa.Path.turn{n, t, steps}, fork.turn(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j, steps, Pa.Place{x, [0n]}, w, b))

# where the source program is, but not that the last step is a real one
def Is.at(r: Ro.Run, p: Sa.Place, +s: Fl.Step) -> Data:
  match r p:
    case Ro.Run{+q, _, +i, +rs} Sa.Place{+t, +m, +k, +j, +us, +asked}:
      J.Ex(Nat, +n => K.P2(Sa.Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j), {Fl.State.run(m, Fs.Prog.blocks(q), Fl.Step.next{Fs.Turn.start(k, j)}) == s : Fl.Step}))

def is.at(r: Ro.Run, p: Sa.Place, +s: Fl.Step, at: Sa.Run.at(r, p, s)) -> Is.at(r, p, s):
  match r p:
    case Ro.Run{+q, +y, +i, +rs} Sa.Place{+t, +m, +k, +j, +us, +asked}:
      match at:
        case Tuple{+n, Tuple{w, Tuple{e, _}}}:
          (n, (w, e))

def frame.place(r: Ro.Run, p: Sa.Place, +s: Fl.Step, +x: Fl.Frame, +own: Own(x), +at: Is.at(r, p, s), +h: At(x, s)) -> Is.place(r, x):
  match r p:
    case Ro.Run{+q, +y, +i, +rs} Sa.Place{+t, +m, +k, +j, +us, +asked}:
      match at:
        case Tuple{+n, Tuple{+w, +e}}:
          +bs = Fs.Prog.blocks(q)
          place.born(q, y, i, rs, t, k, j, us, asked, n, x, w, born.turn(bs, k, j, x, born(m, bs, Fl.Step.next{Fs.Turn.start(k, j)}, x, own, (%Equal.sym(Fl.Step, Fl.State.run(m, bs, Fl.Step.next{Fs.Turn.start(k, j)}), s, e) : At(x, _); h))))

# LAW: where the source program is, each frame of a def that waits is a place
def a_frame_is_a_place(+r: Ro.Run, +p: Sa.Place, +s: Fl.Step, +x: Fl.Frame, +own: Own(x), +at: Sa.Run.at(r, p, s), +h: At(x, s)) -> Is.place(r, x):
  frame.place(r, p, s, x, own, is.at(r, p, s, at), h)

# after more steps the program is further in the same turn
def Place.more(p: Sa.Place, n: Nat) -> Sa.Place:
  match p:
    case Sa.Place{t, m, k, j, us, asked}:
      Sa.Place{t, Nat.add(m, n), k, j, us, asked}

def run.on(r: Ro.Run, p: Sa.Place, +s: Fl.Step, +m: Nat, +u: Fl.Step, +at: Is.at(r, p, s), +e: {Fl.State.run(m, Blocks(r), s) == u : Fl.Step}) -> Is.at(r, Place.more(p, m), u):
  match r p:
    case Ro.Run{+q, +y, +i, +rs} Sa.Place{+t, +m0, +k, +j, +us, +asked}:
      match at:
        case Tuple{+n, Tuple{+w, +g}}:
          +bs = Fs.Prog.blocks(q)
          +s0 = {Fl.Step.next{Fs.Turn.start(k, j)} : Fl.Step}
          (n, (w, Equal.trans(Fl.Step, Fl.State.run(Nat.add(m0, m), bs, s0), Fl.State.run(m, bs, Fl.State.run(m0, bs, s0)), u, Wf.run.add(m0, m, bs, s0),
            (%Equal.sym(Fl.Step, Fl.State.run(m0, bs, s0), s, g) : {Fl.State.run(m, bs, _) == u : Fl.Step}; e))))

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sub.one(+a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, 1n+b), 1n) == Nat.add(a, b) : Nat}:
  %Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)) : {Nat.sub(_, 1n) == Nat.add(a, b) : Nat}
  sub.zero(Nat.add(a, b))

# the program goes on after m steps, and then does one more
def run.step(r: Ro.Run, p: Sa.Place, +m: Nat, +u: Fl.State, +v: Fl.Step, a: Is.at(r, Place.more(p, m), Fl.Step.next{u}), b: Is.at(r, Place.more(p, 1n+m), v)) -> Sa.Run.at(r, Place.more(p, 1n+m), v):
  match r p:
    case Ro.Run{+q, +y, +i, +rs} Sa.Place{+t, +m0, +k, +j, +us, +asked}:
      match a b:
        case Tuple{+n0, Tuple{+w0, +g0}} Tuple{+n, Tuple{+w, +g}}:
          +bs = Fs.Prog.blocks(q)
          +s0 = {Fl.Step.next{Fs.Turn.start(k, j)} : Fl.Step}
          (n, (w, (g, (%Equal.sym(Nat, Nat.sub(Nat.add(m0, 1n+m), 1n), Nat.add(m0, m), sub.one(m0, m)) : Ss.T(Rf.is_next(Fl.State.run(_, bs, s0)));
            %Equal.sym(Fl.Step, Fl.State.run(Nat.add(m0, m), bs, s0), Fl.Step.next{u}, g0) : Ss.T(Rf.is_next(_)); {==}))))

# LAW: after a block the program is at its call, and has done 1+m steps more in the same turn
def run.to(+r: Ro.Run, +p: Sa.Place, +s: Fl.Step, +d: Ss.Call, +at: Sa.Run.at(r, p, s), t: J.To(Blocks(r), s, d)) -> J.Ex(Nat, m => Sa.Run.at(r, Place.more(p, 1n+m), Ss.Call.step(Blocks(r), d))):
  match t:
    case Tuple{+m, Tuple{+u, Tuple{+g, Tuple{_, +e}}}}:
      +a = is.at(r, p, s, at)
      (m, run.step(r, p, m, u, Ss.Call.step(Blocks(r), d), run.on(r, p, s, m, Fl.Step.next{u}, a, g), run.on(r, p, s, 1n+m, Ss.Call.step(Blocks(r), d), a, e)))

# The frames of a call
# --------------------

def In.call(+x: Fl.Frame, m: Ta.MC()) -> Data:
  match m:
    case Some{+c}:
      In(x, L.Call.frames(c))
    case None{}:
      Empty

def give.in(+x: Fl.Frame, +v: Fl.Val, fs: Fms(), h: In(x, L.Call.frames(Ss.Give.call(v, fs)))) -> In(x, fs):
  match fs:
    case Nil{}:
      h
    case Con{Fl.Frame{+f, +vs}, +rest}:
      Inr{h}

def eval.in(z: Bool, v: Fl.Val, +x: Fl.Frame, +fs: Fms(), h: In(x, L.Call.frames(Ss.Eval.call(z, v, fs)))) -> In(x, fs):
  match z v:
    case True{} +v0:
      give.in(x, v0, fs, h)
    case False{} Fl.Val.lab{_}:
      h
    case False{} Fl.Val.rfl{}:
      h
    case False{} Fl.Val.opq{}:
      h
    case False{} Fl.Val.tup{_, _, _}:
      h
    case False{} Fl.Val.ctor{_, _}:
      h
    case False{} Fl.Val.nat{_}:
      h
    case False{} Fl.Val.u32{_}:
      h
    case False{} Fl.Val.word{_, _}:
      h
    case False{} Fl.Val.odd{_}:
      h
    case False{} Fl.Val.fun{_, _}:
      h
    case False{} Fl.Val.exp{_, _}:
      h
    case False{} Fl.Val.nil{}:
      h
    case False{} Fl.Val.con{_, _}:
      h

def app.in(f: Fl.Val, +d: Bool, +y: Fl.Val, +x: Fl.Frame, +fs: Fms(), h: In.call(x, Ss.App.call(d, f, y, fs))) -> In(x, fs):
  match f:
    case Fl.Val.fun{_, _}:
      h
    case Fl.Val.lab{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.rfl{}:
      no.frame(In(x, fs), h)
    case Fl.Val.opq{}:
      no.frame(In(x, fs), h)
    case Fl.Val.tup{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.ctor{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nat{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.u32{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.word{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.odd{_}:
      no.frame(In(x, fs), h)
    case Fl.Val.exp{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Val.nil{}:
      no.frame(In(x, fs), h)
    case Fl.Val.con{_, _}:
      no.frame(In(x, fs), h)

def min.in(s: Fl.Step, +x: Fl.Frame, +fs: Fms(), h: In.call(x, Ss.Min.call(s, fs))) -> In(x, fs):
  match s:
    case Fl.Step.done{+v}:
      give.in(x, v, fs, h)
    case Fl.Step.next{_}:
      no.frame(In(x, fs), h)
    case Fl.Step.stuck{}:
      no.frame(In(x, fs), h)
    case Fl.Step.wrong{}:
      no.frame(In(x, fs), h)

def map.in(m: Maybe<&2, Fl.Val>, +x: Fl.Frame, +fs: Fms(), -k: Fl.Val -> Ss.Call, go: @+v: Fl.Val -> In(x, L.Call.frames(k(v))) -> In(x, fs), h: In.call(x, Maybe.map(&2, Fl.Val, Ss.Call, k, m))) -> In(x, fs):
  match m:
    case Some{+v}:
      go(v, h)
    case None{}:
      no.frame(In(x, fs), h)

def bind.in(m: Maybe<&2, Fl.Val>, +x: Fl.Frame, +fs: Fms(), -k: Fl.Val -> Ta.MC(), go: @+v: Fl.Val -> In.call(x, k(v)) -> In(x, fs), h: In.call(x, Maybe.bind(&2, Fl.Val, Ss.Call, m, k))) -> In(x, fs):
  match m:
    case Some{+v}:
      go(v, h)
    case None{}:
      no.frame(In(x, fs), h)

def tail.in(c: Fl.Code, +x: Fl.Frame, +e: Fl.Val, +fs: Fms(), h: In.call(x, Ss.Tail.call(Fl.State{c, e, fs}))) -> In(x, fs):
  match c:
    case Fl.Code.ret{+a}:
      map.in(Fl.Atom.val(e, a), x, fs, v => Ss.Give.call(v, fs), +v => i => give.in(x, v, fs, i), h)
    case Fl.Code.eval{+a}:
      map.in(Fl.Atom.val(e, a), x, fs, +v => Ss.Eval.call(Fl.Val.is_data(v), v, fs), +v => i => eval.in(Fl.Val.is_data(v), v, x, fs, i), h)
    case Fl.Code.app{+d, +a, +b}:
      bind.in(Fl.Atom.val(e, a), x, fs, g => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.App.call(d, g, z, fs)),
        +g => i => bind.in(Fl.Atom.val(e, b), x, fs, z => Ss.App.call(d, g, z, fs), +z => j => app.in(g, d, z, x, fs, j), i), h)
    case Fl.Code.apply{+t, +a, +b}:
      bind.in(Fl.Atom.val(e, a), x, fs, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t, g, xs, fs}, Fl.Atom.val(e, b)),
        +g => i => map.in(Fl.Atom.val(e, b), x, fs, xs => Ss.Call.apply{t, g, xs, fs}, +z => j => j, i), h)
    case Fl.Code.jump{+f, +as}:
      map.in(Fl.Atom.vals(e, as), x, fs, vs => Ss.Call.block{f, Fl.Way.run{}, vs, fs}, +v => i => i, h)
    case Fl.Code.min{+a, +b}:
      bind.in(Fl.Atom.val(e, a), x, fs, y => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.Min.call(Fl.Step.min(y, z, Nil{}, Nil{}), fs)),
        +y => i => bind.in(Fl.Atom.val(e, b), x, fs, z => Ss.Min.call(Fl.Step.min(y, z, Nil{}, Nil{}), fs), +z => j => min.in(Fl.Step.min(y, z, Nil{}, Nil{}), x, fs, j), i), h)
    case Fl.Code.stuck{}:
      no.frame(In(x, fs), h)
    case Fl.Code.op{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.push{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.open{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.split{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.unpair{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.pair{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.data{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.rfl{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.mat{_, _, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.norm{_, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.arm{_, _, _, _, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.more{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.num{_, _, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.test{_, _, _, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.len{_, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.at{_, _, _, _, _}:
      no.frame(In(x, fs), h)
    case Fl.Code.put{_, _, _, _, _, _}:
      no.frame(In(x, fs), h)

def frames.before(u: Fl.State, +d: Ss.Call, +x: Fl.Frame, +e: {Ss.Tail.call(u) == Some{d} : Ta.MC()}, h: In(x, L.Call.frames(d))) -> At(x, Fl.Step.next{u}):
  match u:
    case Fl.State{+c, +y, +fs}:
      tail.in(c, x, y, fs, (%Equal.sym(Ta.MC(), Ss.Tail.call(Fl.State{c, y, fs}), Some{d}, e) : In.call(x, _); h))

# LAW: the source program comes from s to the call d: then each frame of a def that waits for d is a place. So is one that the last block pushed
def a_frame_of_a_call_is_a_place(+r: Ro.Run, +p: Sa.Place, +s: Fl.Step, +d: Ss.Call, +x: Fl.Frame, +own: Own(x), +at: Sa.Run.at(r, p, s), t: J.To(Blocks(r), s, d), +h: In(x, L.Call.frames(d))) -> Is.place(r, x):
  match t:
    case Tuple{+m, Tuple{+u, Tuple{+e, Tuple{+g, _}}}}:
      frame.place(r, Place.more(p, m), Fl.Step.next{u}, x, own, run.on(r, p, s, m, Fl.Step.next{u}, is.at(r, p, s, at), e), frames.before(u, d, x, g, h))
