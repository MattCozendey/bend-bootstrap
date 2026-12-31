# When a main goes wrong, so does its source program
# ==================================================
#
# The frames below a call are those of the source program, with the frame of a join over some (Rows.role of state.bend). A block does not look at them, and
# at the frame of a join Flow is stuck. FACT call: when the blocks bs of a role are wrong from the call c on its frames, they are wrong from c on the
# frames of the source program. FACT source: so the source program is wrong from there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Wasm/tuning.bend as Tune
import ../main.bend as Ma
import ./joined_call.bend as J
import ./more_run.bend as M
import ./role_call.bend as Rc
import ./state.bend as Sa
import ./value_joined.bend as Vj

def Ends(+n: Nat, +bs: M.Bs(), +s: Fl.Step) -> Data:
  {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}

def Not.wrong(s: Fl.Step) -> Data:
  match s:
    case Fl.Step.wrong{}:
      Empty
    case _:
      Unit

def no.next(+bs: M.Bs(), -G: Type, +u: Fl.State, h: Ends(0n, bs, Fl.Step.next{u})) -> G:
  Empty.absurd(G, (%h : Not.wrong(_); Unit{}))

def no.stuck(n: Nat, +bs: M.Bs(), -G: Type, h: Ends(n, bs, Fl.Step.stuck{})) -> G:
  match n:
    case 0n:
      Empty.absurd(G, (%h : Not.wrong(_); Unit{}))
    case 1n+_:
      Empty.absurd(G, (%h : Not.wrong(_); Unit{}))

def one.more(+bs: M.Bs(), +u: Fl.State, h: Vj.Wrong(bs, Fl.State.step(bs, u))) -> Vj.Wrong(bs, Fl.Step.next{u}):
  (+n, e) = h
  (1n+n, e)

# Other frames
# ------------

# what comes back to the frames f and fs with n steps goes wrong on g and gs too
def Backs(+bs: M.Bs(), +f: Fl.Frame, +fs: M.Fs(), +g: Fl.Frame, +gs: M.Fs()) -> Type:
  @+v: Fl.Val -> @+n: Nat -> Ends(n, bs, Fl.Step.ret(bs, v, Con{f, fs})) -> Vj.Wrong(bs, Fl.Step.ret(bs, v, Con{g, gs}))

def other(n: Nat, o: Ex.Out, +bs: M.Bs(), +f: Fl.Frame, +fs: M.Fs(), +g: Fl.Frame, +gs: M.Fs(), back: Backs(bs, f, fs, g, gs), +h: Ends(n, bs, Ex.Out.step(bs, o, f, fs))) -> Vj.Wrong(bs, Ex.Out.step(bs, o, g, gs)):
  match n o:
    case +n0 Ex.Out.back{+y}:
      back(y)(n0)(h)
    case +n0 Ex.Out.stuck{}:
      no.stuck(n0, bs, Vj.Wrong(bs, Fl.Step.stuck{}), h)
    case _ Ex.Out.wrong{}:
      (0n, {==})
    case 0n Ex.Out.on{+c, +e, +js}:
      no.next(bs, Vj.Wrong(bs, Fl.Step.next{Fl.State{c, e, Ex.Below(js, g, gs)}}), Fl.State{c, e, Ex.Below(js, f, fs)}, h)
    case 1n+(+m) Ex.Out.on{+c, +e, +js}:
      one.more(bs, Fl.State{c, e, Ex.Below(js, g, gs)}, (%Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, g, gs)}), Ex.Out.step(bs, Lp.Does(bs, c, e, js), g, gs), Lp.does(bs, c, e, js, g, gs)) : Vj.Wrong(bs, _);
        other(m, Lp.Does(bs, c, e, js), bs, f, fs, g, gs, back, (%Lp.does(bs, c, e, js, f, fs) : Ends(m, bs, _); h))))

# the call c on the frames f and fs
def starts(+bs: M.Bs(), +c: Ss.Call, +n: Nat, +f: Fl.Frame, +fs: M.Fs(), +g: Fl.Frame, +gs: M.Fs(), back: Backs(bs, f, fs, g, gs), +h: Ends(n, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})))) -> Vj.Wrong(bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs}))):
  +z = Lp.starts.out(bs, c, Lp.starts(bs, c))
  %Equal.sym(Fl.Step, Ss.Call.step(bs, L.Call.over(c, Con{g, gs})), Ex.Out.step(bs, z, g, gs), Lp.starts.at(bs, c, Lp.starts(bs, c), g, gs)) : Vj.Wrong(bs, _)
  other(n, z, bs, f, fs, g, gs, back, (%Lp.starts.at(bs, c, Lp.starts(bs, c), f, fs) : Ends(n, bs, _); h))

# The frames of a main
# --------------------

# the frame of a join has the stuck block
def Has.join(+bs: M.Bs(), +b: Nat) -> Data:
  {Fl.Block.find(bs, Nt.Fn.rt{Ma.Code.join(b)}) == Some{Sa.Stub(Ma.Code.join(b), Fl.Way.frame{}, 2n)} : Maybe<&2, Fl.Block>}

def join.not(+bs: M.Bs(), +b: Nat, +j: Has.join(bs, b), +g: Nt.Fn, +v: Fl.Val, +fs: M.Fs(), -G: Type, n: Nat, h: Ends(n, bs, Fl.Step.ret(bs, v, Con{Sa.Join.frame(b, g), fs}))) -> G:
  match n:
    case 0n:
      no.next(bs, G, Fl.State{Fl.Code.stuck{}, Fl.Val.con{v, Fl.Val.con{Sa.Fun.val(g), Fl.Val.nil{}}}, fs}, (%j : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.con{Sa.Fun.val(g), Fl.Val.nil{}}}, fs) == Fl.Step.wrong{} : Fl.Step}; h))
    case 1n+(+m):
      no.stuck(m, bs, G, (%j : {Fl.State.run(1n+m, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.con{Sa.Fun.val(g), Fl.Val.nil{}}}, fs)) == Fl.Step.wrong{} : Fl.Step}; h))

# what comes back to the frames of rs
def Rows(+bs: M.Bs(), +b: Nat, +rs: Rc.Rows()) -> Type:
  @+v: Fl.Val -> @+n: Nat -> Ends(n, bs, Fl.Step.ret(bs, v, Sa.Rows.role(b, rs))) -> Vj.Wrong(bs, Fl.Step.ret(bs, v, Sa.Rows.real(rs)))

# a call on the frames of rs
def on(rs: Rc.Rows(), +bs: M.Bs(), +b: Nat, +c: Ss.Call, +n: Nat, back: Rows(bs, b, rs), +h: Ends(n, bs, Ss.Call.step(bs, L.Call.over(c, Sa.Rows.role(b, rs))))) -> Vj.Wrong(bs, Ss.Call.step(bs, L.Call.over(c, Sa.Rows.real(rs)))):
  match rs:
    case Nil{}:
      (n, h)
    case Con{Sa.Row{+f, None{}}, +rest}:
      starts(bs, c, n, f, Sa.Rows.role(b, rest), f, Sa.Rows.real(rest), back, h)
    case Con{Sa.Row{+f, Some{Sa.Held{+g, +x, +k, +o, +m}}}, +rest}:
      starts(bs, c, n, Sa.Join.frame(b, g), Con{f, Sa.Rows.role(b, rest)}, f, Sa.Rows.real(rest), back, h)

def rows(rs: Rc.Rows(), +bs: M.Bs(), +b: Nat, +j: Has.join(bs, b)) -> Rows(bs, b, rs):
  match rs:
    case Nil{}:
      +v => +n => +h => (n, h)
    case Con{Sa.Row{Fl.Frame{+f, +vs}, None{}}, +rest}:
      +v => +n => +h => on(rest, bs, b, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, Nil{}}, n, rows(rest, bs, b, j), h)
    case Con{Sa.Row{+f, Some{Sa.Held{+g, +x, +k, +o, +m}}}, +rest}:
      +v => +n => +h => join.not(bs, b, j, g, v, Con{f, Sa.Rows.role(b, rest)}, Vj.Wrong(bs, Fl.Step.ret(bs, v, Con{f, Sa.Rows.real(rest)})), n, h)

# FACT
def call(+bs: M.Bs(), +b: Nat, +j: Has.join(bs, b), +c: Ss.Call, +rs: Rc.Rows(), h: Vj.Wrong(bs, Ss.Call.step(bs, L.Call.over(c, Sa.Rows.role(b, rs))))) -> Vj.Wrong(bs, Ss.Call.step(bs, L.Call.over(c, Sa.Rows.real(rs)))):
  (+n, +e) = h
  on(rs, bs, b, c, n, rows(rs, bs, b, j), e)

# The source program
# ------------------

def less.if(z: Bool, +i: Nat, +bs: M.Bs(), +cs: M.Bs(), +g: Rc.Has(bs, cs), +c: Ss.Call, +q: {M.Step.is_wrong(Fl.State.run(i, bs, Ss.Call.step(bs, c))) == z : Bool}, +e: Ends(i, cs, Ss.Call.step(cs, c))) -> Vj.Wrong(bs, Ss.Call.step(bs, c)):
  match z:
    case True{}:
      (i, Rc.is.wrong(Fl.State.run(i, bs, Ss.Call.step(bs, c)), q))
    case False{}:
      +l = {Rc.call.more(c, bs, cs, Rc.grows(bs, cs, g), M.run.on(M.Step.is_wrong(Ss.Call.step(bs, c)), i, bs, Ss.Call.step(bs, c), {==}, q)) : {Ss.Call.step(bs, c) == Ss.Call.step(cs, c) : Fl.Step}}
      (i, Equal.trans(Fl.Step, Fl.State.run(i, bs, Ss.Call.step(bs, c)), Fl.State.run(i, cs, Ss.Call.step(bs, c)), Fl.Step.wrong{}, Rc.run.more(i, bs, cs, g, Ss.Call.step(bs, c), q), (%Equal.sym(Fl.Step, Ss.Call.step(bs, c), Ss.Call.step(cs, c), l) : Ends(i, cs, _); e)))

def less(+bs: M.Bs(), +cs: M.Bs(), +g: Rc.Has(bs, cs), +c: Ss.Call, h: Vj.Wrong(cs, Ss.Call.step(cs, c))) -> Vj.Wrong(bs, Ss.Call.step(bs, c)):
  (+i, +e) = h
  less.if(M.Step.is_wrong(Fl.State.run(i, bs, Ss.Call.step(bs, c))), i, bs, cs, g, c, {==}, e)

def both(+bs: M.Bs(), +s: Fl.Step, h: Vj.Else(bs, s, bs, s, Fl.Step.wrong{})) -> Vj.Wrong(bs, s):
  match h:
    case Inl{w}:
      w
    case Inr{w}:
      w

# FACT: the role is wrong from the call c on its frames, so the source program p is wrong from c on its own
def source(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Rc.Has(Js.New(~limits, p), bs), +b: Nat, +j: Has.join(bs, b), +c: Ss.Call, +rs: Rc.Rows(), h: Vj.Wrong(bs, Ss.Call.step(bs, L.Call.over(c, Sa.Rows.role(b, rs))))) -> Vj.Wrong(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, Sa.Rows.real(rs)))):
  +d = L.Call.over(c, Sa.Rows.real(rs))
  both(Js.Raw(p), Ss.Call.step(Js.Raw(p), d), Vj.new.raw(~limits, p, Ss.Call.step(Js.Raw(p), d), Ss.Call.step(Js.Mid(~limits, p), d), Ss.Call.step(Js.New(~limits, p), d), Fl.Step.wrong{}, {==}, J.same.call(~limits, p, ok, d),
    less(Js.New(~limits, p), bs, has, d, call(bs, b, j, c, rs, h))))

# with the limits of a target, so that the solver sees it
def wasm(+p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Rc.Has(Js.New(~Tune.limits(), p), bs), +b: Nat, +j: Has.join(bs, b), +c: Ss.Call, +rs: Rc.Rows(), h: Vj.Wrong(bs, Ss.Call.step(bs, L.Call.over(c, Sa.Rows.role(b, rs))))) -> Vj.Wrong(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, Sa.Rows.real(rs)))):
  source(~Tune.limits(), p, ok, bs, has, b, j, c, rs, h)
