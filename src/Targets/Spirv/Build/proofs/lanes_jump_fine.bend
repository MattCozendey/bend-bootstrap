# One task at a jump: what the proof of Jump.law needs of it
# ==========================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_waits.bend as H
import ./lanes_tasks_gets.bend as I
import ./lanes_far.bend as Fr
import ./lanes_jump_tasks.bend as J
import ./lanes_there_gives.bend as Gv

# The frames of a call, and those that wait while its block runs
# --------------------------------------------------------------

# all of js wait in ws, or all but the first one
def Sits(+js: P.Fs(), +ws: P.Fs()) -> Data:
  Gc.Alt(P.Over(ws, js), Hp.Ex(Fl.Frame, f => {js == Con{f, ws} : P.Fs()}))

def Sit(+js: P.Fs(), t: Fl.Step) -> Data:
  Sits(js, Ss.Step.frames(t))

def Next(t: Fl.Step) -> Data:
  {Rf.is_next(t) == True{} : Bool}

def sit.start(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: Next(Fl.Step.start(ok, c, vs, fs)), h: Sits(js, fs)) -> Sit(js, Fl.Step.start(ok, c, vs, fs)):
  match ok:
    case True{}:
      h
    case False{}:
      K.ff(Sit(js, Fl.Step.wrong{}), n)

def sit.enter(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: Next(Fl.Step.enter(b, w, vs, fs)), h: Sits(js, fs)) -> Sit(js, Fl.Step.enter(b, w, vs, fs)):
  match b:
    case Some{Fl.Block{_, +w2, +m, +c}}:
      sit.start(Fl.Way.is_eq(w2, w) && Nat.is_eq(m, Fl.Val.length(vs)), c, vs, js, fs, n, h)
    case None{}:
      K.ff(Sit(js, Fl.Step.wrong{}), n)

def sit.app.if(same: Bool, +ok: Bool, +c: Fl.Code, +vs: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: Next(Fl.Step.app.if(same, ok, c, vs, fs)), h: Sits(js, fs)) -> Sit(js, Fl.Step.app.if(same, ok, c, vs, fs)):
  match same:
    case True{}:
      sit.start(ok, c, vs, js, fs, n, h)
    case False{}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)

def sit.fun(b: Maybe<&2, Fl.Block>, +d: Bool, +vs: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: Next(Fl.Step.app.enter(b, d, vs, fs)), h: Sits(js, fs)) -> Sit(js, Fl.Step.app.enter(b, d, vs, fs)):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +m, +c}}:
      sit.app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(m, Fl.Val.length(vs)), c, vs, js, fs, n, h)
    case Some{Fl.Block{_, Fl.Way.run{}, +m, +c}}:
      K.ff(Sit(js, Fl.Step.wrong{}), n)
    case Some{Fl.Block{_, Fl.Way.exp{}, +m, +c}}:
      K.ff(Sit(js, Fl.Step.wrong{}), n)
    case Some{Fl.Block{_, Fl.Way.frame{}, +m, +c}}:
      K.ff(Sit(js, Fl.Step.wrong{}), n)
    case None{}:
      K.ff(Sit(js, Fl.Step.wrong{}), n)

def sit.app(f: Fl.Val, +bs: P.Bls(), +d: Bool, +x: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: Next(Fl.Step.app(bs, d, f, x, fs)), h: Sits(js, fs)) -> Sit(js, Fl.Step.app(bs, d, f, x, fs)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      sit.fun(Fl.Block.find(bs, g), d, Fl.Val.con{x, vs}, js, fs, n, h)
    case Fl.Val.lab{+z0}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.rfl{}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.opq{}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.tup{+z0, +z1, +z2}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.ctor{+z0, +z1}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.nat{+z0}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.u32{+z0}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.word{+z0, +z1}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.odd{+z0}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.exp{+z0, +z1}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.nil{}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)
    case Fl.Val.con{+z0, +z1}:
      K.ff(Sit(js, Fl.Step.stuck{}), n)

def sit.ret(+bs: P.Bls(), +v: Fl.Val, fs: P.Fs(), n: Next(Fl.Step.ret(bs, v, fs))) -> Sit(fs, Fl.Step.ret(bs, v, fs)):
  match fs:
    case Nil{}:
      K.ff(Sit(Nil{}, Fl.Step.done{v}), n)
    case Con{Fl.Frame{+f, +vs}, +rest}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, Con{Fl.Frame{f, vs}, rest}, rest, n, Inr{(Fl.Frame{f, vs}, {==})})

def over.one(+f: Fl.Frame, +ws: P.Fs(), +js: P.Fs(), o: P.Over(ws, js)) -> P.Over(Con{f, ws}, js):
  (+ks, q) = o
  (Con{f, ks}, Equal.cong(P.Fs(), P.Fs(), z => Con{f, z}, ws, P.On(ks, js), q))

def sit.if(dead: Bool, t: Bool, +bs: P.Bls(), +f: Fl.Val, +x: Fl.Val, +js: P.Fs(), +ws: P.Fs(), n: Next(Fl.Step.apply.if(dead, t, bs, f, x, ws)), +o: P.Over(ws, js)) -> Sit(js, Fl.Step.apply.if(dead, t, bs, f, x, ws)):
  match dead t:
    case True{} True{}:
      sit.app(f, bs, True{}, x, js, ws, n, Inl{o})
    case True{} False{}:
      sit.app(f, bs, True{}, x, js, ws, n, Inl{o})
    case False{} False{}:
      sit.app(f, bs, False{}, x, js, ws, n, Inl{o})
    case False{} True{}:
      Inl{over.one(Fl.Frame{Fl.Rt.app(), Fl.Val.con{f, Fl.Val.nil{}}}, ws, js, o)}

def over.rest(+t: Bool, xs: Fl.Val, +fs: P.Fs()) -> P.Over(Fl.Step.apply.rest(t, xs, fs), fs):
  match xs:
    case Fl.Val.nil{}:
      (Nil{}, {==})
    case Fl.Val.lab{+z0}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.lab{z0}, Fl.Val.nil{}}}], {==})
    case Fl.Val.rfl{}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}}], {==})
    case Fl.Val.opq{}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}}], {==})
    case Fl.Val.tup{+z0, +z1, +z2}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.tup{z0, z1, z2}, Fl.Val.nil{}}}], {==})
    case Fl.Val.ctor{+z0, +z1}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.ctor{z0, z1}, Fl.Val.nil{}}}], {==})
    case Fl.Val.nat{+z0}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.nat{z0}, Fl.Val.nil{}}}], {==})
    case Fl.Val.u32{+z0}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.u32{z0}, Fl.Val.nil{}}}], {==})
    case Fl.Val.word{+z0, +z1}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.word{z0, z1}, Fl.Val.nil{}}}], {==})
    case Fl.Val.odd{+z0}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.odd{z0}, Fl.Val.nil{}}}], {==})
    case Fl.Val.fun{+z0, +z1}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.fun{z0, z1}, Fl.Val.nil{}}}], {==})
    case Fl.Val.exp{+z0, +z1}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.exp{z0, z1}, Fl.Val.nil{}}}], {==})
    case Fl.Val.con{+z0, +z1}:
      ([Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{Fl.Val.con{z0, z1}, Fl.Val.nil{}}}], {==})

def sit.apply(+bs: P.Bls(), +t: Bool, +f: Fl.Val, xs: Fl.Val, +fs: P.Fs(), n: Next(Fl.Step.apply(bs, t, f, xs, fs))) -> Sit(fs, Fl.Step.apply(bs, t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      sit.ret(bs, f, fs, n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.con{+x, +rest}}:
      sit.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, fs, Fl.Step.apply.rest(t, rest, fs), n, over.rest(t, rest, fs))
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.lab{+z0}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.rfl{}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.opq{}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.tup{+z0, +z1, +z2}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.ctor{+z0, +z1}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.nat{+z0}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.u32{+z0}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.word{+z0, +z1}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.odd{+z0}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.fun{+z0, +z1}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.exp{+z0, +z1}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.nil{}}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.rfl{}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.opq{}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.tup{+z0, +z1, +z2}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.ctor{+z0, +z1}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.nat{+z0}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.u32{+z0}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.word{+z0, +z1}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.odd{+z0}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.fun{+z0, +z1}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.exp{+z0, +z1}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.nil{}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.con{+z0, +z1}, +x}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.lab{+z0}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.rfl{}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.opq{}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.tup{+z0, +z1, +z2}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.ctor{+z0, +z1}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.nat{+z0}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.u32{+z0}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.word{+z0, +z1}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.odd{+z0}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.fun{+z0, +z1}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)
    case Fl.Val.exp{+z0, +z1}:
      K.ff(Sit(fs, Fl.Step.wrong{}), n)

def sit.pair(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: P.Fs()) -> Sit(fs, Fl.Step.eval.pair(dead, q, a, b, fs)):
  match dead:
    case True{}:
      Inl{([Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}}], {==})}
    case False{}:
      Inl{([Fl.Frame{Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}}], {==})}

def sit.two(+bs: P.Bls(), t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: P.Fs(), n: Next(Fl.Step.eval.two(bs, t, v, fs))) -> Sit(fs, Fl.Step.eval.two(bs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      sit.pair(Cd.Quan.is_dead(q), q, a, b, fs)
    case None{}:
      sit.ret(bs, v, fs, n)

def sit.eval(data: Bool, +bs: P.Bls(), v: Fl.Val, +fs: P.Fs(), n: Next(Fl.Step.eval.if(data, bs, v, fs))) -> Sit(fs, Fl.Step.eval.if(data, bs, v, fs)):
  match data v:
    case True{} +v0:
      sit.ret(bs, v0, fs, n)
    case False{} Fl.Val.exp{+f, +vs}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs, fs, n, Inl{(Nil{}, {==})})
    case False{} Fl.Val.lab{+z0}:
      sit.two(bs, Fl.Val.two(Fl.Val.lab{z0}), Fl.Val.lab{z0}, fs, n)
    case False{} Fl.Val.rfl{}:
      sit.two(bs, Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs, n)
    case False{} Fl.Val.opq{}:
      sit.two(bs, Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs, n)
    case False{} Fl.Val.tup{+z0, +z1, +z2}:
      sit.two(bs, Fl.Val.two(Fl.Val.tup{z0, z1, z2}), Fl.Val.tup{z0, z1, z2}, fs, n)
    case False{} Fl.Val.ctor{+z0, +z1}:
      sit.two(bs, Fl.Val.two(Fl.Val.ctor{z0, z1}), Fl.Val.ctor{z0, z1}, fs, n)
    case False{} Fl.Val.nat{+z0}:
      sit.two(bs, Fl.Val.two(Fl.Val.nat{z0}), Fl.Val.nat{z0}, fs, n)
    case False{} Fl.Val.u32{+z0}:
      sit.two(bs, Fl.Val.two(Fl.Val.u32{z0}), Fl.Val.u32{z0}, fs, n)
    case False{} Fl.Val.word{+z0, +z1}:
      sit.two(bs, Fl.Val.two(Fl.Val.word{z0, z1}), Fl.Val.word{z0, z1}, fs, n)
    case False{} Fl.Val.odd{+z0}:
      sit.two(bs, Fl.Val.two(Fl.Val.odd{z0}), Fl.Val.odd{z0}, fs, n)
    case False{} Fl.Val.fun{+z0, +z1}:
      sit.two(bs, Fl.Val.two(Fl.Val.fun{z0, z1}), Fl.Val.fun{z0, z1}, fs, n)
    case False{} Fl.Val.nil{}:
      sit.two(bs, Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs, n)
    case False{} Fl.Val.con{+z0, +z1}:
      sit.two(bs, Fl.Val.two(Fl.Val.con{z0, z1}), Fl.Val.con{z0, z1}, fs, n)

def sit.block(w: Fl.Way, vs: Fl.Val, +bs: P.Bls(), +f: Nt.Fn, +fs: P.Fs(), n: Next(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}))) -> Sit(T.Call.frames(Ss.Call.block{f, w, vs, fs}), Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs})):
  match w vs:
    case Fl.Way.run{} +v0:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.run{}, v0, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.exp{} +v0:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.exp{}, v0, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.fun{+d} +v0:
      sit.fun(Fl.Block.find(bs, f), d, v0, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.con{+a, +b}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{a, b}, Con{Fl.Frame{f, b}, fs}, fs, n, Inr{(Fl.Frame{f, b}, {==})})
    case Fl.Way.frame{} Fl.Val.lab{+z0}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.lab{z0}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.rfl{}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.rfl{}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.opq{}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.opq{}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.tup{+z0, +z1, +z2}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.tup{z0, z1, z2}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.ctor{+z0, +z1}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.ctor{z0, z1}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.nat{+z0}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.nat{z0}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.u32{+z0}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.u32{z0}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.word{+z0, +z1}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.word{z0, z1}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.odd{+z0}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.odd{z0}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.fun{+z0, +z1}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.fun{z0, z1}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.exp{+z0, +z1}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.exp{z0, z1}, fs, fs, n, Inl{(Nil{}, {==})})
    case Fl.Way.frame{} Fl.Val.nil{}:
      sit.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.nil{}, fs, fs, n, Inl{(Nil{}, {==})})

def sit(c: Ss.Call, +bs: P.Bls(), n: Next(Ss.Call.step(bs, c))) -> Sits(T.Call.frames(c), S.Call.rest(bs, c)):
  match c:
    case Ss.Call.done{+v}:
      K.ff(Sit(Nil{}, Fl.Step.done{v}), n)
    case Ss.Call.block{+f, +w, +vs, +fs}:
      sit.block(w, vs, bs, f, fs, n)
    case Ss.Call.eval{+v, +fs}:
      sit.eval(Fl.Val.is_data(v), bs, v, fs, n)
    case Ss.Call.apply{+t, +f, +p, +fs}:
      sit.apply(bs, t, f, p, fs, n)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      sit.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, fs, fs, n, (Nil{}, {==}))

def sits.len(+js: P.Fs(), +ws: P.Fs(), h: Sits(js, ws)) -> Gc.Le(E.Len(js), 1n+E.Len(ws)):
  match h:
    case Inl{+o}:
      K.le.succ(E.Len(js), E.Len(ws), E.over.len(ws, js, o))
    case Inr{Tuple{+f, +q}}:
      %Equal.sym(P.Fs(), js, Con{f, ws}, q) : Gc.Le(E.Len(_), 1n+E.Len(ws))
      K.le.refl(1n+E.Len(ws))

# some of js that are no more than ws are among ws
def sits.low(+js: P.Fs(), +ws: P.Fs(), +xs: P.Fs(), h: Sits(js, ws), +o: P.Over(js, xs), +l: Gc.Le(E.Len(xs), E.Len(ws))) -> P.Over(ws, xs):
  match h:
    case Inl{+a}:
      E.over.trans(ws, js, xs, a, o)
    case Inr{Tuple{+f, +q}}:
      E.over.drop(f, ws, xs, (%q : P.Over(_, xs); o), l)

# The entries, as data
# --------------------

# each entry of es holds frames of js, above those of the entry before
def Nest(es: J.Entries(), +n: Nat, +js: P.Fs()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      Gc.And(Gc.Le(n, E.Len(T.Entry.under(e))), Gc.And(E.Entry.is_low(js, e), Nest(rest, T.Entry.depth(e), js)))

def Nested(+es: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point) -> Type:
  T.Entries.fine(es, bs, s, p, n) & Nest(es, n, T.Point.stay(p))

def nested.con(+x: T.Entry, +rest: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +a: Gc.Le(n, E.Len(T.Entry.under(x))), k: T.Entry.fine(bs, s, p, x) & E.Entry.is_low(T.Point.stay(p), x), ih: Nested(rest, T.Entry.depth(x), bs, s, p)) -> Nested(Con{x, rest}, n, bs, s, p):
  (b, l) = k
  (c, d) = ih
  ((a, (b, c)), (a, (l, d)))

def nested(es: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, h: T.Entries.fine(es, bs, s, p, n)) -> Nested(es, n, bs, s, p):
  match es:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{+x, +rest}:
      (+a, (b, c)) = h
      nested.con(x, rest, n, bs, s, p, a, H.entry.keep(x, bs, s, p, b), nested(rest, T.Entry.depth(x), bs, s, p, c))

# only the first ones
def first.part(es: J.Entries(), +more: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, h: T.Entries.fine(List.append(&2, T.Entry, es, more), bs, s, p, n)) -> T.Entries.fine(es, bs, s, p, n):
  match es:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, (b, c)) = h
      (a, (b, first.part(rest, more, T.Entry.depth(x), bs, s, p, c)))

def nest.first.con(+x: T.Entry, +rest: J.Entries(), +more: J.Entries(), +n: Nat, +js: P.Fs(), a: Gc.Le(n, E.Len(T.Entry.under(x))), b: E.Entry.is_low(js, x), ih: Gc.And(Nest(rest, T.Entry.depth(x), js), Nest(more, J.Entries.deep(rest, T.Entry.depth(x)), js))) ->
  Gc.And(Nest(Con{x, rest}, n, js), Nest(more, J.Entries.deep(Con{x, rest}, n), js)):
  (c, d) = ih
  ((a, (b, c)), d)

def nest.first(es: J.Entries(), +more: J.Entries(), +n: Nat, +js: P.Fs(), h: Nest(List.append(&2, T.Entry, es, more), n, js)) -> Gc.And(Nest(es, n, js), Nest(more, J.Entries.deep(es, n), js)):
  match es:
    case Nil{}:
      (Unit{}, h)
    case Con{+x, +rest}:
      (a, (b, c)) = h
      nest.first.con(x, rest, more, n, js, a, b, nest.first(rest, more, T.Entry.depth(x), js, c))

# they are no more than js
def nest.deep(es: J.Entries(), +n: Nat, +js: P.Fs(), +m: Gc.Le(n, E.Len(js)), h: Nest(es, n, js)) -> Gc.Le(J.Entries.deep(es, n), E.Len(js)):
  match es:
    case Nil{}:
      m
    case Con{+x, +rest}:
      (_, (b, c)) = h
      nest.deep(rest, T.Entry.depth(x), js, E.depth.fits(x, js, b), c)

# all of them wait among ws, when the last one does by its number
def LowIn(+es: J.Entries(), +n: Nat, +ws: P.Fs()) -> Type:
  Gc.Le(n, E.Len(ws)) & S.Entries.low(es, ws)

def low.con(+x: T.Entry, +rest: J.Entries(), +n: Nat, +js: P.Fs(), +ws: P.Fs(), +t: Sits(js, ws), +a: Gc.Le(n, E.Len(T.Entry.under(x))), +b: E.Entry.is_low(js, x), ih: LowIn(rest, T.Entry.depth(x), ws)) -> LowIn(Con{x, rest}, n, ws):
  (+c, d) = ih
  (K.le.trans(n, E.Len(T.Entry.under(x)), E.Len(ws), a, K.le.trans(E.Len(T.Entry.under(x)), T.Entry.depth(x), E.Len(ws), E.le.pred(E.Len(T.Entry.under(x)), T.Entry.depth(x), E.under.depth(x)), c)),
    (E.low.to(x, ws, sits.low(js, ws, E.Entry.held(x), t, b, (%Equal.sym(Nat, E.Len(E.Entry.held(x)), T.Entry.depth(x), E.held.len(x)) : Gc.Le(_, E.Len(ws)); c))), d))

def low(es: J.Entries(), +n: Nat, +js: P.Fs(), +ws: P.Fs(), +t: Sits(js, ws), +l: Gc.Le(J.Entries.deep(es, n), E.Len(ws)), h: Nest(es, n, js)) -> LowIn(es, n, ws):
  match es:
    case Nil{}:
      (l, Unit{})
    case Con{+x, +rest}:
      (a, (b, c)) = h
      low.con(x, rest, n, js, ws, t, a, b, low(rest, T.Entry.depth(x), js, ws, t, l, c))

# The own work
# ------------

# as data: the task enters the frame of its offer, or the call beside is on the way
def Owned(own: Maybe<&2, T.Own>, +p: T.Point) -> Data:
  match own:
    case None{}:
      Unit
    case Some{T.Own{_, +o, +fs}}:
      Gc.Alt({p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, P.Over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs)))

def owned.if(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point, a: T.Offer.comes(bs, o), e: Either<{p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))>) ->
  G.OwnIn(bs, o, fs, p) & Gc.Alt({p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, P.Over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))):
  match e:
    case Inl{+q}:
      ((a, Inl{q}), Inl{q})
    case Inr{Tuple{c, l}}:
      +v = {B.on.over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs), l) : P.Over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))}
      ((a, Inr{(c, B.over.on(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs), v))}), Inr{v})

def owned.some(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point, k: G.OwnIn(bs, o, fs, p)) -> G.OwnIn(bs, o, fs, p) & Gc.Alt({p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, P.Over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))):
  (a, e) = k
  owned.if(bs, o, fs, p, a, e)

def owned.works(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point, k: G.OwnIn(bs, o, fs, p) & Gc.Alt({p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, P.Over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs)))) ->
  Either<Bl.Bare(bs, o, fs, p), G.OwnIn(bs, o, fs, p)> & Gc.Alt({p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, P.Over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))):
  (a, b) = k
  (Inr{a}, b)

def owned.task(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point, k: Either<Bl.Bare(bs, o, fs, p), G.OwnIn(bs, o, fs, p)>) ->
  Either<Bl.Bare(bs, o, fs, p), G.OwnIn(bs, o, fs, p)> & Gc.Alt({p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, P.Over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))):
  match k:
    case Inl{Tuple{+b, +q}}:
      (Inl{(b, q)}, Inl{q})
    case Inr{w}:
      owned.works(bs, o, fs, p, owned.some(bs, o, fs, p, w))

def owned(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, k: T.Task.comes(bs, s, own, p)) -> T.Task.comes(bs, s, own, p) & Owned(own, p):
  match own:
    case None{}:
      (k, Unit{})
    case Some{T.Own{_, +o, +fs}}:
      owned.task(bs, o, fs, p, k)

def call.eq(+c: Ss.Call, +d: Ss.Call, q: {T.Point.call{c} == T.Point.call{d} : T.Point}) -> {c == d : Ss.Call}:
  Equal.cong(T.Point, Ss.Call, z => Bl.point.call(z, c), T.Point.call{c}, T.Point.call{d}, q)

def enter.frames(o: T.Offer, +fs: P.Fs()) -> {T.Call.frames(T.Offer.enter(o, fs)) == Con{T.Offer.frame(o), fs} : P.Fs()}:
  match o:
    case T.Offer{Fl.Frame{_, _}, _}:
      {==}

# the call that enters the frame of the offer takes this frame
def enter.not(-X: Type, +bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +q: {c == T.Offer.enter(o, fs) : Ss.Call}, l: Gc.Le(E.Len(T.Call.frames(c)), E.Len(S.Call.rest(bs, c)))) -> X:
  E.no.longer(X, E.Len(fs), K.le.trans(1n+E.Len(fs), E.Len(S.Call.rest(bs, T.Offer.enter(o, fs))), E.Len(fs), (%enter.frames(o, fs) : Gc.Le(E.Len(_), E.Len(S.Call.rest(bs, T.Offer.enter(o, fs)))); %q : Gc.Le(E.Len(T.Call.frames(_)), E.Len(S.Call.rest(bs, _))); l), Bl.enter.rest(o, bs, fs)))

def owned.len.if(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, k: Gc.Alt({T.Point.call{c} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, P.Over(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs))), l: Gc.Le(E.Len(T.Call.frames(c)), E.Len(S.Call.rest(bs, c)))) ->
  Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(T.Call.frames(c))):
  match k:
    case Inl{+q}:
      enter.not(Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(T.Call.frames(c))), bs, o, fs, c, call.eq(c, T.Offer.enter(o, fs), q), l)
    case Inr{+v}:
      E.over.len(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs), v)

# the frames of the own work are among those of a call that takes none
def owned.len(own: Maybe<&2, T.Own>, +bs: P.Bls(), +c: Ss.Call, k: Owned(own, T.Point.call{c}), l: Gc.Le(E.Len(T.Call.frames(c)), E.Len(S.Call.rest(bs, c)))) -> Gc.Le(T.Own.depth(own), E.Len(T.Call.frames(c))):
  match own:
    case None{}:
      K.le.of_zero(E.Len(T.Call.frames(c)))
    case Some{T.Own{_, +o, +fs}}:
      owned.len.if(bs, o, fs, c, k, l)

def own.on.if(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +t: Sits(T.Call.frames(c), S.Call.rest(bs, c)), +l: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(S.Call.rest(bs, c))),
  k: Gc.Alt({T.Point.call{c} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, P.Over(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs)))) -> T.On(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)):
  match k:
    case Inl{+q}:
      E.no.longer(T.On(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(fs), K.le.trans(1n+E.Len(fs), E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(fs), E.beside.len(T.Offer.beside(o), fs),
        K.le.trans(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(S.Call.rest(bs, c)), E.Len(fs), l, (%Equal.sym(Ss.Call, c, T.Offer.enter(o, fs), call.eq(c, T.Offer.enter(o, fs), q)) : Gc.Le(E.Len(S.Call.rest(bs, _)), E.Len(fs)); Bl.enter.rest(o, bs, fs)))))
    case Inr{+v}:
      B.over.on(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), sits.low(T.Call.frames(c), S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), t, v, l))

def own.on(own: Maybe<&2, T.Own>, +bs: P.Bls(), +c: Ss.Call, +t: Sits(T.Call.frames(c), S.Call.rest(bs, c)), +l: Gc.Le(T.Own.depth(own), E.Len(S.Call.rest(bs, c))), k: Owned(own, T.Point.call{c})) -> Fr.Own.on(bs, own, c):
  match own:
    case None{}:
      Unit{}
    case Some{T.Own{_, +o, +fs}}:
      own.on.if(bs, o, fs, c, t, l, k)

# A CALL GOES ON
# --------------

def above.next(s: Fl.Step, i: Nat, +bs: P.Bls(), +fs: P.Fs(), h: Ss.Above(i, bs, s, fs)) -> Next(s):
  match s i:
    case Fl.Step.next{_} _:
      {==}
    case Fl.Step.done{+v} 0n:
      Empty.absurd(Next(Fl.Step.done{v}), h)
    case Fl.Step.done{+v} 1n+_:
      Empty.absurd(Next(Fl.Step.done{v}), h)
    case Fl.Step.stuck{} 0n:
      Empty.absurd(Next(Fl.Step.stuck{}), h)
    case Fl.Step.stuck{} 1n+_:
      Empty.absurd(Next(Fl.Step.stuck{}), h)
    case Fl.Step.wrong{} 0n:
      Empty.absurd(Next(Fl.Step.wrong{}), h)
    case Fl.Step.wrong{} 1n+_:
      Empty.absurd(Next(Fl.Step.wrong{}), h)

def far.next(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, h: Fr.Far(bs, i, u, s, d)) -> Next(s):
  ((_, a), _) = h
  above.next(s, i, bs, Ss.Step.frames(s), a)

def watch.len(e: T.Entry) -> {E.Len(T.Entry.watch(e)) == T.Entry.depth(e) : Nat}:
  match e:
    case T.Entry{+i, +o1, T.Phase.self{+r}, +gs}:
      {==}
    case T.Entry{+i, +o1, T.Phase.open{}, +gs}:
      {==}
    case T.Entry{+i, +o1, T.Phase.given{}, +gs}:
      {==}
    case T.Entry.closed{+f, +gs}:
      {==}

def past.first(more: J.Entries(), +n: Nat, +js: P.Fs(), +ws: P.Fs(), +t: Sits(js, ws), h: Nest(more, n, js), w: J.First.watches(more, js)) -> Gc.Le(n, E.Len(ws)):
  match more:
    case Nil{}:
      Empty.absurd(Gc.Le(n, E.Len(ws)), w)
    case Con{+e, _}:
      (a, _) = h
      K.le.trans(n, E.Len(T.Entry.under(e)), E.Len(ws), a, E.le.down(E.Len(T.Entry.under(e)), E.Len(ws), K.le.trans(1n+E.Len(T.Entry.under(e)), E.Len(js), 1n+E.Len(ws),
        (%w : Gc.Le(1n+E.Len(T.Entry.under(e)), E.Len(_)); %Equal.sym(Nat, E.Len(T.Entry.watch(e)), T.Entry.depth(e), watch.len(e)) : Gc.Le(1n+E.Len(T.Entry.under(e)), _); E.under.depth(e)), sits.len(js, ws, t))))

# the last entry that stays waits while the block runs
def past.len(+own: Maybe<&2, T.Own>, +bs: P.Bls(), +c: Ss.Call, +es: J.Entries(), +more: J.Entries(), +t: Sits(T.Call.frames(c), S.Call.rest(bs, c)), +o: Owned(own, T.Point.call{c}),
  +a: Nest(es, T.Own.depth(own), T.Call.frames(c)), b: Nest(more, J.Entries.deep(es, T.Own.depth(own)), T.Call.frames(c)), p: J.Runs.past(bs, own, c, es, more)) -> Gc.Le(J.Entries.deep(es, T.Own.depth(own)), E.Len(S.Call.rest(bs, c))):
  match p:
    case Inl{+l}:
      K.le.trans(J.Entries.deep(es, T.Own.depth(own)), E.Len(T.Call.frames(c)), E.Len(S.Call.rest(bs, c)), nest.deep(es, T.Own.depth(own), T.Call.frames(c), owned.len(own, bs, c, o, l), a), l)
    case Inr{Inl{+l}}:
      E.le.down(J.Entries.deep(es, T.Own.depth(own)), E.Len(S.Call.rest(bs, c)), K.le.trans(1n+J.Entries.deep(es, T.Own.depth(own)), E.Len(T.Call.frames(c)), 1n+E.Len(S.Call.rest(bs, c)), l, sits.len(T.Call.frames(c), S.Call.rest(bs, c), t)))
    case Inr{Inr{+w}}:
      past.first(more, J.Entries.deep(es, T.Own.depth(own)), T.Call.frames(c), S.Call.rest(bs, c), t, b, w)

def runs.low(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), a: T.Task.comes(bs, s, own, T.Point.call{c}), +o: Owned(own, T.Point.call{c}), +g0: T.Call.suits(bs, c), b: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Own.depth(own)),
  +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +g: T.Call.suits(bs, d), +t: Sits(T.Call.frames(c), S.Call.rest(bs, c)), w: LowIn(es, T.Own.depth(own), S.Call.rest(bs, c))) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (+m, e) = w
  Fr.goes.with(bs, s, own, l, c, d, es, i, u, (a, (g0, b)), h, g, own.on(own, bs, c, t, m, o), e)

def runs.nest(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(), a: T.Task.comes(bs, s, own, T.Point.call{c}), +o: Owned(own, T.Point.call{c}), +g0: T.Call.suits(bs, c),
  b: T.Entries.fine(List.append(&2, T.Entry, es, more), bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Own.depth(own)), n: Gc.And(Nest(es, T.Own.depth(own), T.Call.frames(c)), Nest(more, J.Entries.deep(es, T.Own.depth(own)), T.Call.frames(c))),
  +t: Sits(T.Call.frames(c), S.Call.rest(bs, c)), +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +g: T.Call.suits(bs, d), p: J.Runs.past(bs, own, c, es, more)) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (+n1, n2) = n
  runs.low(bs, s, own, l, c, d, i, u, es, a, o, g0, first.part(es, more, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}, b), h, g, t,
    low(es, T.Own.depth(own), T.Call.frames(c), S.Call.rest(bs, c), t, past.len(own, bs, c, es, more, t, o, n1, n2, p), n1))

def runs.parts(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(), a: T.Task.comes(bs, s, own, T.Point.call{c}) & Owned(own, T.Point.call{c}), +g0: T.Call.suits(bs, c),
  b: Nested(List.append(&2, T.Entry, es, more), T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}), +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +g: T.Call.suits(bs, d), p: J.Runs.past(bs, own, c, es, more)) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (a0, o) = a
  (b0, n) = b
  runs.nest(bs, s, own, l, c, d, i, u, es, more, a0, o, g0, b0, nest.first(es, more, T.Own.depth(own), T.Call.frames(c), n), sit(c, bs, far.next(bs, i, u, Ss.Call.step(bs, c), d, h)), h, g, p)

def runs(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(), k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, more)}),
  h: Gc.And(Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), Gc.And(T.Call.suits(bs, d), J.Runs.past(bs, own, c, es, more)))) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (a, (g0, b)) = k
  (h0, (g, p)) = h
  runs.parts(bs, s, own, l, c, d, i, u, es, more, owned(own, bs, s, T.Point.call{c}, a), g0, nested(List.append(&2, T.Entry, es, more), T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}, b), h0, g, p)

# A POINT THAT IS THE SAME FOR FLOW
# ---------------------------------

def entry.same(e: T.Entry, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +q: T.Point, +a: {T.Point.step(bs, p) == T.Point.step(bs, q) : Fl.Step}, +b: {T.Point.stay(p) == T.Point.stay(q) : P.Fs()}, h: T.Entry.fine(bs, s, p, e)) -> T.Entry.fine(bs, s, q, e):
  match e:
    case T.Entry{+i, +o, T.Phase.self{+r}, +fs}:
      (x, (y, (z, (v, w)))) = h
      (x, (y, (z, ((%a : T.Comes.above(bs, T.Beside.go(r, fs), _, Nc.Beside.frames(r, fs)); v), (%b : T.On(_, Nc.Beside.frames(r, fs)); w)))))
    case T.Entry{+i, +o, T.Phase.open{}, +fs}:
      (x, w) = h
      (x, (%b : T.On(_, Con{T.Offer.frame(o), fs}); w))
    case T.Entry{+i, +o, T.Phase.given{}, +fs}:
      (x, w) = h
      (x, (%b : T.On(_, Con{T.Offer.frame(o), fs}); w))
    case T.Entry.closed{+f, +fs}:
      %b : T.On(_, Con{f, fs})
      h

def entries.same(es: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +q: T.Point, +a: {T.Point.step(bs, p) == T.Point.step(bs, q) : Fl.Step}, +b: {T.Point.stay(p) == T.Point.stay(q) : P.Fs()}, h: T.Entries.fine(es, bs, s, p, n)) -> T.Entries.fine(es, bs, s, q, n):
  match es:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (l, (e, r)) = h
      (l, (entry.same(x, bs, s, p, q, a, b, e), entries.same(rest, T.Entry.depth(x), bs, s, p, q, a, b, r)))

def enter.gives(o: T.Offer, +fs: P.Fs()) -> {J.Call.gives(T.Offer.enter(o, fs)) == True{} : Bool}:
  match o:
    case T.Offer{Fl.Frame{_, _}, _}:
      {==}

# a call that gives no value is not the work for a blank offer
def gives.bare(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +n: {J.Call.gives(c) == False{} : Bool}, h: Bl.Bare(bs, o, fs, T.Point.call{c})) -> Empty:
  (_, +e) = h
  K.ft(Empty, (%enter.gives(o, fs) : {_ == False{} : Bool}; %call.eq(c, T.Offer.enter(o, fs), e) : {J.Call.gives(_) == False{} : Bool}; n))

def comes.same.if(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +q: T.Point, +a: {Ss.Call.step(bs, c) == T.Point.step(bs, q) : Fl.Step}, +b: {T.Call.frames(c) == T.Point.stay(q) : P.Fs()}, +n: {J.Call.gives(c) == False{} : Bool}, f: T.Offer.comes(bs, o),
  h: Either<{T.Point.call{c} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs))>) -> G.OwnIn(bs, o, fs, q):
  match h:
    case Inl{+e}:
      K.ft(G.OwnIn(bs, o, fs, q), (%enter.gives(o, fs) : {_ == False{} : Bool}; %call.eq(c, T.Offer.enter(o, fs), e) : {J.Call.gives(_) == False{} : Bool}; n))
    case Inr{Tuple{x, y}}:
      (f, Inr{((%a : T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), _, Nc.Beside.frames(T.Offer.beside(o), fs)); x), (%b : T.On(_, Nc.Beside.frames(T.Offer.beside(o), fs)); y))})

def comes.same.some(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +q: T.Point, +a: {Ss.Call.step(bs, c) == T.Point.step(bs, q) : Fl.Step}, +b: {T.Call.frames(c) == T.Point.stay(q) : P.Fs()}, +n: {J.Call.gives(c) == False{} : Bool}, h: G.OwnIn(bs, o, fs, T.Point.call{c})) -> G.OwnIn(bs, o, fs, q):
  (f, e) = h
  comes.same.if(bs, o, fs, c, q, a, b, n, f, e)

def comes.same(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +q: T.Point, +a: {Ss.Call.step(bs, c) == T.Point.step(bs, q) : Fl.Step}, +b: {T.Call.frames(c) == T.Point.stay(q) : P.Fs()}, +n: {J.Call.gives(c) == False{} : Bool}, h: T.Task.comes(bs, s, own, T.Point.call{c})) -> T.Task.comes(bs, s, own, q):
  match own:
    case None{}:
      %a : T.Comes(bs, s, _)
      h
    case Some{T.Own{_, +o, +fs}}:
      Inr{comes.same.some(bs, o, fs, c, q, a, b, n, Bl.works(bs, o, fs, T.Point.call{c}, +z => gives.bare(bs, o, fs, c, n, z), h))}

# A CALL THAT GIVES ITS VALUE AT ONCE
def values(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +v: Fl.Val, +es: J.Entries(), k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}),
  h: Gc.And({Ss.Call.step(bs, c) == Fl.Step.ret(bs, v, T.Call.frames(c)) : Fl.Step}, Gc.And({J.Call.gives(c) == False{} : Bool}, {Ss.Call.is_good(Ss.Give.call(v, T.Call.frames(c))) == True{} : Bool}))) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(v, T.Call.frames(c))}, es}):
  (x, (_, e)) = k
  (+q, (n, g)) = h
  +a = {Equal.trans(Fl.Step, Ss.Call.step(bs, c), Fl.Step.ret(bs, v, T.Call.frames(c)), Ss.Call.step(bs, Ss.Give.call(v, T.Call.frames(c))), q, Equal.sym(Fl.Step, Ss.Call.step(bs, Ss.Give.call(v, T.Call.frames(c))), Fl.Step.ret(bs, v, T.Call.frames(c)), C.give.step(bs, v, T.Call.frames(c)))) : {Ss.Call.step(bs, c) == Ss.Call.step(bs, Ss.Give.call(v, T.Call.frames(c))) : Fl.Step}}
  +b = {Equal.sym(P.Fs(), T.Call.frames(Ss.Give.call(v, T.Call.frames(c))), T.Call.frames(c), B.give.frames(v, T.Call.frames(c))) : {T.Call.frames(c) == T.Call.frames(Ss.Give.call(v, T.Call.frames(c))) : P.Fs()}}
  (comes.same(own, bs, s, c, T.Point.call{Ss.Give.call(v, T.Call.frames(c))}, a, b, n, x), (Gv.suits(bs, v, T.Call.frames(c), g), entries.same(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Point.call{Ss.Give.call(v, T.Call.frames(c))}, a, b, e)))

# THE OWN WORK COMES TO ITS CALL BESIDE
# -------------------------------------

# there is no entry yet
def enters.low(es: J.Entries(), +n: Nat, +f: Fl.Frame, +fs: P.Fs(), +ws: P.Fs(), +m: Gc.Le(1n+E.Len(fs), n), h: Nest(es, n, Con{f, fs})) -> S.Entries.low(es, ws):
  match es:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, (b, _)) = h
      E.no.longer(S.Entries.low(Con{x, rest}, ws), E.Len(fs), K.le.trans(1n+E.Len(fs), n, E.Len(fs), m, K.le.trans(n, E.Len(T.Entry.under(x)), E.Len(fs), a, E.le.down(E.Len(T.Entry.under(x)), E.Len(fs),
        K.le.trans(1n+E.Len(T.Entry.under(x)), T.Entry.depth(x), 1n+E.Len(fs), E.under.depth(x), E.depth.fits(x, Con{f, fs}, b))))))

def enters.with(+bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: P.Fs(), +l: Nat, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), a: T.Task.comes(bs, s, Some{T.Own{id, o, fs}}, T.Point.call{T.Offer.enter(o, fs)}), +g0: T.Call.suits(bs, T.Offer.enter(o, fs)),
  b: Nested(es, E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), bs, Ss.Call.step(bs, T.Offer.enter(o, fs)), T.Point.call{T.Offer.enter(o, fs)}), +f: T.Offer.comes(bs, o), +h: G.Jump(bs, i, u, Ss.Call.step(bs, T.Offer.enter(o, fs)), d), +g: T.Call.suits(bs, d)) ->
  T.Task.fine(bs, s, T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{d}, es}):
  (e, n) = b
  G.goes.with(bs, s, Some{T.Own{id, o, fs}}, l, T.Offer.enter(o, fs), d, es, i, u, (a, (g0, e)), h, g, Inl{(f, {==})},
    enters.low(es, E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), T.Offer.frame(o), fs, S.Call.rest(bs, T.Offer.enter(o, fs)), E.beside.len(T.Offer.beside(o), fs), (%enter.frames(o, fs) : Nest(es, E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), _); n)))

def hop.of(+bs: P.Bls(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, h: J.Hop(bs, i, u, c, d)) -> S.Hop(bs, i, u, c, d):
  (g, (e, t)) = h
  (g, (t, e))

def enters(+bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: P.Fs(), +l: Nat, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), k: T.Task.fine(bs, s, T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{T.Offer.enter(o, fs)}, es}),
  h: Gc.And(T.Offer.comes(bs, o), Gc.And(J.Hop(bs, i, u, T.Offer.enter(o, fs), d), T.Call.suits(bs, d)))) -> T.Task.fine(bs, s, T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{d}, es}):
  (a, (g0, b)) = k
  (f, (h0, g)) = h
  enters.with(bs, s, id, o, fs, l, d, i, u, es, a, g0, nested(es, E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), bs, Ss.Call.step(bs, T.Offer.enter(o, fs)), T.Point.call{T.Offer.enter(o, fs)}, b), f, G.jump.of(bs, i, u, T.Offer.enter(o, fs), d, hop.of(bs, i, u, T.Offer.enter(o, fs), d, h0)), g)

# ONE MORE ENTRY
# --------------

def entries.add(es: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, h: T.Entries.fine(es, bs, s, p, n), l: Gc.Le(J.Entries.deep(es, n), E.Len(T.Entry.under(e))), k: T.Entry.fine(bs, s, p, e)) -> T.Entries.fine(List.append(&2, T.Entry, es, [e]), bs, s, p, n):
  match es:
    case Nil{}:
      (l, (k, Unit{}))
    case Con{+x, +rest}:
      (a, (b, c)) = h
      (a, (b, entries.add(rest, T.Entry.depth(x), bs, s, p, e, c, l, k)))

def offers(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +fs: P.Fs(), k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}), f: T.Offer.fine(bs, o), h: J.Frame.waits(own, c, es, T.Offer.frame(o), fs)) ->
  T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.open{}, fs}])}):
  (a, (g, e)) = k
  (w, m) = h
  (a, (g, entries.add(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Entry{id, o, T.Phase.open{}, fs}, e, m, (f, B.over.on(T.Call.frames(c), Con{T.Offer.frame(o), fs}, w)))))

def closes(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries(), +f: Fl.Frame, +fs: P.Fs(), k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}), h: J.Frame.waits(own, c, es, f, fs)) ->
  T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, [T.Entry.closed{f, fs}])}):
  (a, (g, e)) = k
  (w, m) = h
  (a, (g, entries.add(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Entry.closed{f, fs}, e, m, B.over.on(T.Call.frames(c), Con{f, fs}, w))))

# ANOTHER PHASE
# -------------

def phase.fine(q: T.Phase, z: T.Phase, +id: Nat, +o: T.Offer, +fs: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +p: T.Point, a: {S.Phase.is_self(q) == False{} : Bool}, b: {S.Phase.is_self(z) == False{} : Bool}, h: T.Entry.fine(bs, s, p, T.Entry{id, o, q, fs})) -> T.Entry.fine(bs, s, p, T.Entry{id, o, z, fs}):
  match q z:
    case T.Phase.self{+r} T.Phase.self{+r2}:
      K.ft(T.Entry.fine(bs, s, p, T.Entry{id, o, T.Phase.self{r2}, fs}), a)
    case T.Phase.self{+r} T.Phase.open{}:
      K.ft(T.Entry.fine(bs, s, p, T.Entry{id, o, T.Phase.open{}, fs}), a)
    case T.Phase.self{+r} T.Phase.given{}:
      K.ft(T.Entry.fine(bs, s, p, T.Entry{id, o, T.Phase.given{}, fs}), a)
    case T.Phase.open{} T.Phase.self{+r2}:
      K.ft(T.Entry.fine(bs, s, p, T.Entry{id, o, T.Phase.self{r2}, fs}), b)
    case T.Phase.given{} T.Phase.self{+r2}:
      K.ft(T.Entry.fine(bs, s, p, T.Entry{id, o, T.Phase.self{r2}, fs}), b)
    case T.Phase.open{} T.Phase.open{}:
      h
    case T.Phase.open{} T.Phase.given{}:
      h
    case T.Phase.given{} T.Phase.open{}:
      h
    case T.Phase.given{} T.Phase.given{}:
      h

def phase.depth(q: T.Phase, z: T.Phase, +id: Nat, +o: T.Offer, +fs: P.Fs(), a: {S.Phase.is_self(q) == False{} : Bool}, b: {S.Phase.is_self(z) == False{} : Bool}) -> {T.Entry.depth(T.Entry{id, o, q, fs}) == T.Entry.depth(T.Entry{id, o, z, fs}) : Nat}:
  match q z:
    case T.Phase.self{+r} +z0:
      K.ft({E.Len(Nc.Beside.frames(r, fs)) == T.Entry.depth(T.Entry{id, o, z0, fs}) : Nat}, a)
    case T.Phase.open{} T.Phase.self{+r2}:
      K.ft({1n+E.Len(fs) == E.Len(Nc.Beside.frames(r2, fs)) : Nat}, b)
    case T.Phase.given{} T.Phase.self{+r2}:
      K.ft({1n+E.Len(fs) == E.Len(Nc.Beside.frames(r2, fs)) : Nat}, b)
    case T.Phase.open{} T.Phase.open{}:
      {==}
    case T.Phase.open{} T.Phase.given{}:
      {==}
    case T.Phase.given{} T.Phase.open{}:
      {==}
    case T.Phase.given{} T.Phase.given{}:
      {==}

def phase.entries(es: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +id: Nat, +o: T.Offer, +q: T.Phase, +z: T.Phase, +fs: P.Fs(), +more: J.Entries(), +a: {S.Phase.is_self(q) == False{} : Bool}, +b: {S.Phase.is_self(z) == False{} : Bool}, h: T.Entries.fine(List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more}), bs, s, p, n)) ->
  T.Entries.fine(List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more}), bs, s, p, n):
  match es:
    case Nil{}:
      (x, (y, r)) = h
      (x, (phase.fine(q, z, id, o, fs, bs, s, p, a, b, y), (%phase.depth(q, z, id, o, fs, a, b) : T.Entries.fine(more, bs, s, p, _); r)))
    case Con{+e, +rest}:
      (x, (y, r)) = h
      (x, (y, phase.entries(rest, T.Entry.depth(e), bs, s, p, id, o, q, z, fs, more, a, b, r)))

def given(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +z: T.Phase, +fs: P.Fs(), +more: J.Entries(), +a: {S.Phase.is_self(q) == False{} : Bool}, +b: {S.Phase.is_self(z) == False{} : Bool},
  k: T.Task.fine(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})})) -> T.Task.fine(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more})}):
  (x, (y, r)) = k
  (x, (y, phase.entries(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), p, id, o, q, z, fs, more, a, b, r)))

# NOBODY HAS THE TASK ANY MORE
def left(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: J.Entries(), k: T.Task.fine(bs, s, T.Task{own, T.Hand.leaves{l}, T.Point.waits{id, o, r, fs}, es})) -> T.Task.fine(bs, s, T.Task{own, T.Hand.left{}, T.Point.waits{id, o, r, fs}, es}):
  k
