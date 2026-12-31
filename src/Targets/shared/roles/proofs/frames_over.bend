# The frames below a call of a helper
# ===================================
#
# Call.over of state.bend: the hook is below all frames of the call, and no frame above it is one of the hook. Here for the next call.
# Blocks.free: no code of the blocks pushes a frame of the hook. FACT next: Flow goes from the call c to a state that calls d. Then d comes over the
# hook, or it is wrong at once: a value names the hook as a function.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../cut.bend as Cu
import ./job_next.bend as Jn
import ./more_run.bend as M
import ./state.bend as Sa
import ./value_flow.bend as Vf
import ../../../../Compiler/Native/proofs/same.bend as Rn
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Fms() -> Data:
  List<&2, Fl.Frame>

# Codes that push no hook
# -----------------------

def Fn.free(f: Nt.Fn) -> Bool:
  Bool.not(Sa.Fn.is_hook(f))

def Code.free(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.push{f, _, d}:
      Fn.free(f) && Code.free(d)
    case Fl.Code.op{_, d}:
      Code.free(d)
    case Fl.Code.open{_, d}:
      Code.free(d)
    case Fl.Code.split{_, _, d}:
      Code.free(d)
    case Fl.Code.unpair{_, d}:
      Code.free(d)
    case Fl.Code.pair{_, _, d}:
      Code.free(d)
    case Fl.Code.data{_, d}:
      Code.free(d)
    case Fl.Code.rfl{_, d}:
      Code.free(d)
    case Fl.Code.norm{_, d}:
      Code.free(d)
    case Fl.Code.mat{_, _, h, m}:
      Code.free(h) && Code.free(m)
    case Fl.Code.more{_, h, m}:
      Code.free(h) && Code.free(m)
    case Fl.Code.num{_, _, h, m}:
      Code.free(h) && Code.free(m)
    case Fl.Code.test{_, _, _, h, m}:
      Code.free(h) && Code.free(m)
    case Fl.Code.len{_, h, m}:
      Code.free(h) && Code.free(m)
    case Fl.Code.at{_, _, _, h, m}:
      Code.free(h) && Code.free(m)
    case Fl.Code.put{_, _, _, _, h, m}:
      Code.free(h) && Code.free(m)
    case Fl.Code.arm{_, _, _, h, o, m}:
      Code.free(h) && (Code.free(o) && Code.free(m))
    case Fl.Code.ret{_}:
      True{}
    case Fl.Code.eval{_}:
      True{}
    case Fl.Code.app{_, _, _}:
      True{}
    case Fl.Code.apply{_, _, _}:
      True{}
    case Fl.Code.jump{_, _}:
      True{}
    case Fl.Code.min{_, _}:
      True{}
    case Fl.Code.stuck{}:
      True{}

def Block.free(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, _, _, c}:
      Code.free(c)

def Blocks.free(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Block.free(b) && Blocks.free(rest)

def May.free(m: Maybe<&2, Fl.Block>) -> Bool:
  match m:
    case Some{b}:
      Block.free(b)
    case None{}:
      True{}

def find.if(z: Bool, +b: Fl.Block, +m: Maybe<&2, Fl.Block>, h: T(Block.free(b)), r: T(May.free(m))) -> T(May.free(Fl.Block.find.if(z, b, u => m))):
  match z:
    case True{}:
      h
    case False{}:
      r

def find.free(bs: List<&2, Fl.Block>, +f: Nt.Fn, +h: T(Blocks.free(bs))) -> T(May.free(Fl.Block.find(bs, f))):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      find.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), K.and.l(Block.free(b), Blocks.free(rest), h), find.free(rest, f, K.and.r(Block.free(b), Blocks.free(rest), h)))

# The frames of a state
# ---------------------

def Over(+fs: Fms()) -> Data:
  T(Sa.Frames.over(fs))

# the hook is below them, or it got its value and the code c is its own
def Below(+c: Fl.Code, fs: Fms()) -> Data:
  match fs:
    case Nil{}:
      {c == Fl.Code.stuck{} : Fl.Code}
    case Con{f, rest}:
      Over(Con{f, rest})

def Fine(t: Fl.Step) -> Data:
  match t:
    case Fl.Step.next{Fl.State{+c, _, fs}}:
      K.P2(T(Code.free(c)), Below(c, fs))
    case Fl.Step.done{_}:
      Unit
    case Fl.Step.stuck{}:
      Unit
    case Fl.Step.wrong{}:
      Unit

def below.of(+c: Fl.Code, fs: Fms(), h: Over(fs)) -> Below(c, fs):
  match fs:
    case Nil{}:
      K.ff(Below(c, Nil{}), h)
    case Con{+f, +rest}:
      h

# what is known of the blocks: they push no hook, and the hook is there
def Ready(+bs: M.Bs()) -> Data:
  K.P2(T(Blocks.free(bs)), Vf.Has.hook(bs))

def Blocks.of(+bs: M.Bs(), h: Ready(bs)) -> T(Blocks.free(bs)):
  (a, _) = h
  a

def Hook.of(+bs: M.Bs(), h: Ready(bs)) -> Vf.Has.hook(bs):
  (_, b) = h
  b

def go(+c: Fl.Code, +e: Fl.Val, +fs: Fms(), h: T(Code.free(c)), o: Over(fs)) -> Fine(Fl.Step.next{Fl.State{c, e, fs}}):
  (h, below.of(c, fs, o))

# one frame more, which is no hook
def over.push(+f: Nt.Fn, +vs: Fl.Val, fs: Fms(), +n: T(Fn.free(f)), +o: Over(fs)) -> Over(Con{Fl.Frame{f, vs}, fs}):
  match fs:
    case Nil{}:
      K.ff(Over([Fl.Frame{f, vs}]), o)
    case Con{+g, +rest}:
      K.and.i(Bool.not(Sa.Fn.is_hook(f)), Sa.Frames.over(Con{g, rest}), n, o)

def free.a(q: Bk.Quan) -> T(Fn.free(Fl.Rt.pair_a(q))):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def free.b(q: Bk.Quan) -> T(Fn.free(Fl.Rt.pair_b(q))):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def free.apply(t: Bool) -> T(Fn.free(Fl.Rt.apply(t))):
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

# The end of a block
# ------------------

def f.start(z: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: Fms(), h: T(Code.free(c)), l: Below(c, fs)) -> Fine(Fl.Step.start(z, c, vs, fs)):
  match z:
    case True{}:
      (h, l)
    case False{}:
      Unit{}

def f.enter(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), h: T(May.free(b)), +o: Over(fs)) -> Fine(Fl.Step.enter(b, w, vs, fs)):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      f.start(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, h, below.of(c, fs, o))
    case None{}:
      Unit{}

def f.app.if(y: Bool, z: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: Fms(), h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.Step.app.if(y, z, c, vs, fs)):
  match y:
    case True{}:
      f.start(z, c, vs, fs, h, below.of(c, fs, o))
    case False{}:
      Unit{}

def f.app.enter(b: Maybe<&2, Fl.Block>, +d: Bool, +vs: Fl.Val, +fs: Fms(), h: T(May.free(b)), +o: Over(fs)) -> Fine(Fl.Step.app.enter(b, d, vs, fs)):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      f.app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, h, o)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def f.ret.one(z: Bool, +bs: M.Bs(), +F: Ready(bs), +v: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, rest: Fms(), +e: {Sa.Fn.is_hook(f) == z : Bool}, +o: Over(Con{Fl.Frame{f, vs}, rest})) -> Fine(Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest)):
  match z rest:
    case True{} Nil{}:
      %Equal.sym(Nt.Fn, f, Cu.Hook.fn(), Rn.fn.eq(f, Cu.Hook.fn(), e)) : Fine(Fl.Step.enter(Fl.Block.find(bs, _), Fl.Way.frame{}, Fl.Val.con{v, vs}, Nil{}))
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, Cu.Hook.fn()), Some{Fl.Block{Cu.Hook.fn(), Fl.Way.frame{}, 1n, Fl.Code.stuck{}}}, Hook.of(bs, F)) : Fine(Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, Nil{}))
      f.start(Nat.is_eq(1n, Fl.Val.length(Fl.Val.con{v, vs})), Fl.Code.stuck{}, Fl.Val.con{v, vs}, Nil{}, {==}, {==})
    case True{} Con{+g, +more}:
      K.ff(Fine(Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, Con{g, more})), (%e : T(Bool.not(_)); K.and.l(Bool.not(Sa.Fn.is_hook(f)), Sa.Frames.over(Con{g, more}), o)))
    case False{} Nil{}:
      K.ft(Fine(Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, Nil{})), Equal.trans(Bool, True{}, Sa.Fn.is_hook(f), False{}, Equal.sym(Bool, Sa.Fn.is_hook(f), True{}, K.and.l(Sa.Fn.is_hook(f), Sa.Val.is_nil(vs), o)), e))
    case False{} Con{+g, +more}:
      f.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, Con{g, more}, find.free(bs, f, Blocks.of(bs, F)), K.and.r(Bool.not(Sa.Fn.is_hook(f)), Sa.Frames.over(Con{g, more}), o))

def f.ret(+bs: M.Bs(), +F: Ready(bs), +v: Fl.Val, fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.ret(bs, v, fs)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      f.ret.one(Sa.Fn.is_hook(f), bs, F, v, f, vs, rest, {==}, o)

def f.pair(z: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.eval.pair(z, q, a, b, fs)):
  match z:
    case True{}:
      ({==}, over.push(Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}, fs, free.b(q), o))
    case False{}:
      ({==}, over.push(Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}, fs, free.a(q), o))

def f.two(t: Maybe<&2, Fl.Two>, +bs: M.Bs(), +F: Ready(bs), +v: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.eval.two(bs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      f.pair(Cd.Quan.is_dead(q), q, a, b, fs, o)
    case None{}:
      f.ret(bs, F, v, fs, o)

def f.not(v: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.eval.if(False{}, bs, v, fs)):
  match v:
    case Fl.Val.exp{+f, +vs}:
      f.enter(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs, find.free(bs, f, Blocks.of(bs, F)), o)
    case Fl.Val.lab{+a0}:
      f.two(Fl.Val.two(Fl.Val.lab{a0}), bs, F, Fl.Val.lab{a0}, fs, o)
    case Fl.Val.rfl{}:
      f.two(Fl.Val.two(Fl.Val.rfl{}), bs, F, Fl.Val.rfl{}, fs, o)
    case Fl.Val.opq{}:
      f.two(Fl.Val.two(Fl.Val.opq{}), bs, F, Fl.Val.opq{}, fs, o)
    case Fl.Val.tup{+a0, +a1, +a2}:
      f.two(Fl.Val.two(Fl.Val.tup{a0, a1, a2}), bs, F, Fl.Val.tup{a0, a1, a2}, fs, o)
    case Fl.Val.ctor{+a0, +a1}:
      f.two(Fl.Val.two(Fl.Val.ctor{a0, a1}), bs, F, Fl.Val.ctor{a0, a1}, fs, o)
    case Fl.Val.nat{+a0}:
      f.two(Fl.Val.two(Fl.Val.nat{a0}), bs, F, Fl.Val.nat{a0}, fs, o)
    case Fl.Val.u32{+a0}:
      f.two(Fl.Val.two(Fl.Val.u32{a0}), bs, F, Fl.Val.u32{a0}, fs, o)
    case Fl.Val.word{+a0, +a1}:
      f.two(Fl.Val.two(Fl.Val.word{a0, a1}), bs, F, Fl.Val.word{a0, a1}, fs, o)
    case Fl.Val.odd{+a0}:
      f.two(Fl.Val.two(Fl.Val.odd{a0}), bs, F, Fl.Val.odd{a0}, fs, o)
    case Fl.Val.fun{+a0, +a1}:
      f.two(Fl.Val.two(Fl.Val.fun{a0, a1}), bs, F, Fl.Val.fun{a0, a1}, fs, o)
    case Fl.Val.nil{}:
      f.two(Fl.Val.two(Fl.Val.nil{}), bs, F, Fl.Val.nil{}, fs, o)
    case Fl.Val.con{+a0, +a1}:
      f.two(Fl.Val.two(Fl.Val.con{a0, a1}), bs, F, Fl.Val.con{a0, a1}, fs, o)

def f.eval(z: Bool, +bs: M.Bs(), +F: Ready(bs), +v: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.eval.if(z, bs, v, fs)):
  match z:
    case True{}:
      f.ret(bs, F, v, fs, o)
    case False{}:
      f.not(v, bs, F, fs, o)

def f.app(f: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +d: Bool, +y: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.app(bs, d, f, y, fs)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      f.app.enter(Fl.Block.find(bs, g), d, Fl.Val.con{y, vs}, fs, find.free(bs, g, Blocks.of(bs, F)), o)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def f.apply.if(z: Bool, t: Bool, +bs: M.Bs(), +F: Ready(bs), +f: Fl.Val, +y: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.apply.if(z, t, bs, f, y, fs)):
  match z t:
    case True{} True{}:
      f.app(f, bs, F, True{}, y, fs, o)
    case True{} False{}:
      f.app(f, bs, F, True{}, y, fs, o)
    case False{} False{}:
      f.app(f, bs, F, False{}, y, fs, o)
    case False{} True{}:
      ({==}, over.push(Fl.Rt.app(), Fl.Val.con{f, Fl.Val.nil{}}, fs, {==}, o))

def rest.over(xs: Fl.Val, +t: Bool, +fs: Fms(), +o: Over(fs)) -> Over(Fl.Step.apply.rest(t, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      o
    case Fl.Val.lab{+a0}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.lab{a0}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.rfl{}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.opq{}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.tup{+a0, +a1, +a2}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.tup{a0, a1, a2}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.ctor{+a0, +a1}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.ctor{a0, a1}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.nat{+a0}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.nat{a0}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.u32{+a0}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.u32{a0}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.word{+a0, +a1}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.word{a0, a1}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.odd{+a0}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.odd{a0}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.fun{+a0, +a1}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.fun{a0, a1}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.exp{+a0, +a1}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.exp{a0, a1}, Fl.Val.nil{}}, fs, free.apply(t), o)
    case Fl.Val.con{+a0, +a1}:
      over.push(Fl.Rt.apply(t), Fl.Val.con{Fl.Val.con{a0, a1}, Fl.Val.nil{}}, fs, free.apply(t), o)

def f.apply.lab(y: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs)):
  match y:
    case Fl.Val.con{+a, +r}:
      f.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, F, f, a, Fl.Step.apply.rest(t, r, fs), rest.over(r, t, fs, o))
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def f.apply.con(a: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +t: Bool, +f: Fl.Val, +y: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, fs)):
  match a:
    case Fl.Val.lab{+q}:
      f.apply.lab(y, bs, F, t, f, q, fs, o)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def f.apply(xs: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +t: Bool, +f: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.apply(bs, t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      f.ret(bs, F, f, fs, o)
    case Fl.Val.con{+a, +y}:
      f.apply.con(a, bs, F, t, f, y, fs, o)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

def f.min.of(m: Maybe<Bk.Term>, +bs: M.Bs(), +F: Ready(bs), +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.min.of(m, bs, fs)):
  match m:
    case Some{Bk.Term.Lab{+k}}:
      f.ret(bs, F, Fl.Val.lab{k}, fs, o)
    case Some{Bk.Term.Var{_}}:
      Unit{}
    case Some{Bk.Term.Ref{_}}:
      Unit{}
    case Some{Bk.Term.Ann{_, _}}:
      Unit{}
    case Some{Bk.Term.Let{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Typ{_}}:
      Unit{}
    case Some{Bk.Term.Min{_, _}}:
      Unit{}
    case Some{Bk.Term.All{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Lam{_, _}}:
      Unit{}
    case Some{Bk.Term.App{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Sig{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Tup{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Prj{_}}:
      Unit{}
    case Some{Bk.Term.Enu{_}}:
      Unit{}
    case Some{Bk.Term.Mat{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Efq{}}:
      Unit{}
    case Some{Bk.Term.Eql{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Rfl{}}:
      Unit{}
    case Some{Bk.Term.Rwt{_, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def f.min.lab(+i: List<&2, Word(8n)>, b: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.min(Fl.Val.lab{i}, b, bs, fs)):
  match b:
    case Fl.Val.lab{+j}:
      f.min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, F, fs, o)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def f.min(a: Fl.Val, +b: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.min(a, b, bs, fs)):
  match a:
    case Fl.Val.lab{+i}:
      f.min.lab(i, b, bs, F, fs, o)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

# Inside a block
# --------------

def f.with(m: Maybe<&2, Fl.Val>, -k: Fl.Val -> Fl.Step, h: @+v: Fl.Val -> Fine(k(v))) -> Fine(Fl.Step.with(m, k)):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      Unit{}

def f.with2(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -k: Fl.Val -> Fl.Val -> Fl.Step, h: @+v: Fl.Val -> @+w: Fl.Val -> Fine(k(v)(w))) -> Fine(Fl.Step.with2(m, n, k)):
  match m n:
    case Some{+v} Some{+w}:
      h(v)(w)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def f.if(z: Bool, +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.Step.if(z, Fl.State{c, e, fs})):
  match z:
    case True{}:
      go(c, e, fs, h, o)
    case False{}:
      Unit{}

def f.pick(z: Bool, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.pick(z, h, m, e, fs)):
  match z:
    case True{}:
      go(h, e, fs, a, o)
    case False{}:
      go(m, e, fs, b, o)

def f.open(v: Fl.Val, +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.Step.open(v, c, e, fs)):
  match v:
    case Fl.Val.con{+a, +b}:
      go(c, Fl.Val.snoc(Fl.Val.snoc(e, a), b), fs, h, o)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def f.split(t: Maybe<&2, Fl.Two>, +d: Bool, +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.Step.split(d, t, c, e, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      f.if(Nt.Bool.is_eq(d, Cd.Quan.is_dead(q)), c, Fl.Val.snoc(Fl.Val.snoc(e, a), b), fs, h, o)
    case None{}:
      Unit{}

def f.unpair(t: Maybe<&2, Fl.Two>, +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.Step.unpair(t, c, e, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      go(c, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), a), b), fs, h, o)
    case None{}:
      Unit{}

def f.rfl(v: Fl.Val, +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.Step.rfl(v, Fl.State{c, e, fs})):
  match v:
    case Fl.Val.rfl{}:
      go(c, e, fs, h, o)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def f.mat(v: Fl.Val, +k: List<&2, Word(8n)>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.mat(v, k, h, m, e, fs)):
  match v:
    case Fl.Val.lab{+j}:
      f.pick(Sd.Name.is_eq(j, k), h, m, e, fs, a, b, o)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def f.more(v: Fl.Val, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.more(v, h, m, e, fs)):
  match v:
    case Fl.Val.con{_, _}:
      go(h, e, fs, a, o)
    case Fl.Val.nil{}:
      go(m, e, fs, b, o)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

def f.found(v: Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.found(v, h, m, e, fs)):
  match v:
    case Some{+x}:
      go(h, Fl.Val.snoc(e, x), fs, a, o)
    case None{}:
      go(m, e, fs, b, o)

def f.bind(v: Maybe<&2, Fl.Val>, +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.Step.bind(v, c, e, fs)):
  match v:
    case Some{+x}:
      go(c, Fl.Val.snoc(e, x), fs, h, o)
    case None{}:
      Unit{}

def f.array(v: Maybe<&2, Maybe<&2, Fl.Val>>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.array(v, h, m, e, fs)):
  match v:
    case Some{+x}:
      f.found(x, h, m, e, fs, a, b, o)
    case None{}:
      Unit{}

def f.test(v: Maybe<&2, Bool>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.test(v, h, m, e, fs)):
  match v:
    case Some{+x}:
      f.pick(x, h, m, e, fs, a, b, o)
    case None{}:
      Unit{}

def f.hit(z: Bool, +vs: Fl.Val, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.arm.hit(z, vs, h, m, e, fs)):
  match z:
    case True{}:
      go(h, Fl.Val.append(e, vs), fs, a, o)
    case False{}:
      go(m, e, fs, b, o)

def f.arm.if(z: Bool, +n: Nat, +vs: Fl.Val, +h: Fl.Code, +p: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(p)), +c: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.arm.if(z, n, vs, h, p, m, e, fs)):
  match z:
    case True{}:
      f.hit(Nat.is_eq(n, Fl.Val.length(vs)), vs, h, p, e, fs, a, b, o)
    case False{}:
      go(m, e, fs, c, o)

def f.arm.of(v: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +p: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(p)), +c: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.arm.of(v, k, n, h, p, m, e, fs)):
  match v:
    case Some{Fl.View{+j, +vs}}:
      f.arm.if(Sd.Name.is_eq(j, k), n, vs, h, p, m, e, fs, a, b, c, o)
    case None{}:
      Unit{}

def f.arm(v: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +p: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fms(), +a: T(Code.free(h)), +b: T(Code.free(p)), +c: T(Code.free(m)), +o: Over(fs)) -> Fine(Fl.Step.arm(v, k, n, h, p, m, e, fs)):
  match v:
    case Fl.Val.odd{+j}:
      f.pick(Sd.Name.is_eq(j, k), p, m, e, fs, b, c, o)
    case Fl.Val.lab{+a0}:
      f.arm.of(Fl.Val.view(Fl.Val.lab{a0}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.rfl{}:
      f.arm.of(Fl.Val.view(Fl.Val.rfl{}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.opq{}:
      f.arm.of(Fl.Val.view(Fl.Val.opq{}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.tup{+a0, +a1, +a2}:
      f.arm.of(Fl.Val.view(Fl.Val.tup{a0, a1, a2}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.ctor{+a0, +a1}:
      f.arm.of(Fl.Val.view(Fl.Val.ctor{a0, a1}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.nat{+a0}:
      f.arm.of(Fl.Val.view(Fl.Val.nat{a0}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.u32{+a0}:
      f.arm.of(Fl.Val.view(Fl.Val.u32{a0}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.word{+a0, +a1}:
      f.arm.of(Fl.Val.view(Fl.Val.word{a0, a1}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.fun{+a0, +a1}:
      f.arm.of(Fl.Val.view(Fl.Val.fun{a0, a1}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.exp{+a0, +a1}:
      f.arm.of(Fl.Val.view(Fl.Val.exp{a0, a1}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.nil{}:
      f.arm.of(Fl.Val.view(Fl.Val.nil{}), k, n, h, p, m, e, fs, a, b, c, o)
    case Fl.Val.con{+a0, +a1}:
      f.arm.of(Fl.Val.view(Fl.Val.con{a0, a1}), k, n, h, p, m, e, fs, a, b, c, o)

def f.push(m: Maybe<&2, Fl.Val>, +f: Nt.Fn, +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +n: T(Fn.free(f)), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.Step.with(m, vs => Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{f, vs}, fs}}})):
  match m:
    case Some{+vs}:
      (h, over.push(f, vs, fs, n, o))
    case None{}:
      Unit{}

def f.jump(m: Maybe<&2, Fl.Val>, +bs: M.Bs(), +F: Ready(bs), +f: Nt.Fn, +fs: Fms(), +o: Over(fs)) -> Fine(Fl.Step.with(m, vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs))):
  match m:
    case Some{+vs}:
      f.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs, find.free(bs, f, Blocks.of(bs, F)), o)
    case None{}:
      Unit{}

def step.of(c: Fl.Code, +bs: M.Bs(), +F: Ready(bs), +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.State.step.of(bs, Fl.State{c, e, fs})):
  match c:
    case Fl.Code.op{+p, +d}:
      f.with(Fl.Op.run(p, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, +v => go(d, Fl.Val.snoc(e, v), fs, h, o))
    case Fl.Code.push{+f, +as, +d}:
      f.push(Fl.Atom.vals(e, as), f, d, e, fs, K.and.l(Fn.free(f), Code.free(d), h), K.and.r(Fn.free(f), Code.free(d), h), o)
    case Fl.Code.open{+a, +d}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.open(v, d, e, fs), +v => f.open(v, d, e, fs, h, o))
    case Fl.Code.split{+z, +a, +d}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.split(z, Fl.Val.two(v), d, e, fs), +v => f.split(Fl.Val.two(v), z, d, e, fs, h, o))
    case Fl.Code.unpair{+a, +d}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), +v => f.unpair(Fl.Val.two(v), d, e, fs, h, o))
    case Fl.Code.pair{+z, +a, +d}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.split(z, Fl.Val.pair(v), d, e, fs), +v => f.split(Fl.Val.pair(v), z, d, e, fs, h, o))
    case Fl.Code.data{+a, +d}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), +v => f.if(Fl.Val.is_data(v), d, e, fs, h, o))
    case Fl.Code.rfl{+a, +d}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.rfl(v, Fl.State{d, e, fs}), +v => f.rfl(v, d, e, fs, h, o))
    case Fl.Code.norm{+a, +d}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), +v => f.bind(Fl.Val.norm(v), d, e, fs, h, o))
    case Fl.Code.mat{+a, +k, +p, +m}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.mat(v, k, p, m, e, fs), +v => f.mat(v, k, p, m, e, fs, K.and.l(Code.free(p), Code.free(m), h), K.and.r(Code.free(p), Code.free(m), h), o))
    case Fl.Code.more{+a, +p, +m}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.more(v, p, m, e, fs), +v => f.more(v, p, m, e, fs, K.and.l(Code.free(p), Code.free(m), h), K.and.r(Code.free(p), Code.free(m), h), o))
    case Fl.Code.arm{+a, +k, +n, +p, +q, +m}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.arm(v, k, n, p, q, m, e, fs), +v => f.arm(v, k, n, p, q, m, e, fs, K.and.l(Code.free(p), Code.free(q) && Code.free(m), h), K.and.l(Code.free(q), Code.free(m), K.and.r(Code.free(p), Code.free(q) && Code.free(m), h)), K.and.r(Code.free(q), Code.free(m), K.and.r(Code.free(p), Code.free(q) && Code.free(m), h)), o))
    case Fl.Code.num{+t, +a, +p, +m}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.pick(Fl.Val.is_num(t, v), p, m, e, fs), +v => f.pick(Fl.Val.is_num(t, v), p, m, e, fs, K.and.l(Code.free(p), Code.free(m), h), K.and.r(Code.free(p), Code.free(m), h), o))
    case Fl.Code.test{+r, +a, +b, +p, +m}:
      f.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), p, m, e, fs), +x => +y => f.test(Fl.Rel.run(r, x, y), p, m, e, fs, K.and.l(Code.free(p), Code.free(m), h), K.and.r(Code.free(p), Code.free(m), h), o))
    case Fl.Code.len{+a, +p, +m}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.found(Fl.Val.size(v), p, m, e, fs), +v => f.found(Fl.Val.size(v), p, m, e, fs, K.and.l(Code.free(p), Code.free(m), h), K.and.r(Code.free(p), Code.free(m), h), o))
    case Fl.Code.at{+a, +n, +i, +p, +m}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), p, m, e, fs)), +v => f.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), p, m, e, fs), +y => +z => f.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), p, m, e, fs, K.and.l(Code.free(p), Code.free(m), h), K.and.r(Code.free(p), Code.free(m), h), o)))
    case Fl.Code.put{+a, +n, +i, +x0, +p, +m}:
      f.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, x0), v => w => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w)), p, m, e, fs)), +v => +w => f.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w)), p, m, e, fs), +y => +z => f.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w)), p, m, e, fs, K.and.l(Code.free(p), Code.free(m), h), K.and.r(Code.free(p), Code.free(m), h), o)))
    case Fl.Code.ret{+a}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, fs), +v => f.ret(bs, F, v, fs, o))
    case Fl.Code.eval{+a}:
      f.with(Fl.Atom.val(e, a), v => Fl.Step.eval(bs, v, fs), +v => f.eval(Fl.Val.is_data(v), bs, F, v, fs, o))
    case Fl.Code.app{+z, +f, +x0}:
      f.with2(Fl.Atom.val(e, f), Fl.Atom.val(e, x0), x => y => Fl.Step.app(bs, z, x, y, fs), +x => +y => f.app(x, bs, F, z, y, fs, o))
    case Fl.Code.apply{+t, +f, +p}:
      f.with2(Fl.Atom.val(e, f), Fl.Atom.val(e, p), x => y => Fl.Step.apply(bs, t, x, y, fs), +x => +y => f.apply(y, bs, F, t, x, fs, o))
    case Fl.Code.jump{+f, +as}:
      f.jump(Fl.Atom.vals(e, as), bs, F, f, fs, o)
    case Fl.Code.min{+a, +b}:
      f.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Step.min(x, y, bs, fs), +x => +y => f.min(x, y, bs, F, fs, o))
    case Fl.Code.stuck{}:
      Unit{}

def step.if(z: Bool, +bs: M.Bs(), +F: Ready(bs), +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.State.step.if(z, bs, Fl.State{c, e, fs})):
  match z:
    case True{}:
      step.of(c, bs, F, e, fs, h, o)
    case False{}:
      Unit{}

# FACT: one step keeps the hook below all frames, or it takes all frames
def step(+bs: M.Bs(), +F: Ready(bs), +c: Fl.Code, +e: Fl.Val, +fs: Fms(), +h: T(Code.free(c)), +o: Over(fs)) -> Fine(Fl.State.step(bs, Fl.State{c, e, fs})):
  step.if(Fl.State.is_fine(Fl.State{c, e, fs}), bs, F, c, e, fs, h, o)

# The next call
# -------------

def end.not(-G: Type, +t: Fl.Step, +m: Nat, +bs: M.Bs(), +s: Fl.State, +no: {Rf.is_next(t) == False{} : Bool}, e: {Fl.State.run(m, bs, t) == Fl.Step.next{s} : Fl.Step}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Rf.is_next(t), False{}, Equal.cong(Fl.Step, Bool, u => Rf.is_next(u), Fl.Step.next{s}, t, Equal.trans(Fl.Step, Fl.Step.next{s}, Fl.State.run(m, bs, t), t, Equal.sym(Fl.Step, Fl.State.run(m, bs, t), Fl.Step.next{s}, e), Rf.run.end(m, bs, t, no))), no))

def stuck.step(+c: Fl.Code, +e1: Fl.Val, +bs: M.Bs(), h: {c == Fl.Code.stuck{} : Fl.Code}) -> {Fl.State.step(bs, Fl.State{c, e1, Nil{}}) == Fl.Step.stuck{} : Fl.Step}:
  %Equal.sym(Fl.Code, c, Fl.Code.stuck{}, h) : {Fl.State.step(bs, Fl.State{_, e1, Nil{}}) == Fl.Step.stuck{} : Fl.Step}
  {==}

def path.next(fs: Fms(), +m: Nat, +bs: M.Bs(), +F: Ready(bs), +c: Fl.Code, +e1: Fl.Val, +s: Fl.State, h: T(Code.free(c)), b: Below(c, fs), +e: {Fl.State.run(m, bs, Fl.State.step(bs, Fl.State{c, e1, fs})) == Fl.Step.next{s} : Fl.Step},
  ih: @+t: Fl.Step -> Fine(t) -> {Fl.State.run(m, bs, t) == Fl.Step.next{s} : Fl.Step} -> Fine(Fl.Step.next{s})) -> Fine(Fl.Step.next{s}):
  match fs:
    case Nil{}:
      end.not(Fine(Fl.Step.next{s}), Fl.Step.stuck{}, m, bs, s, {==}, (%stuck.step(c, e1, bs, b) : {Fl.State.run(m, bs, _) == Fl.Step.next{s} : Fl.Step}; e))
    case Con{+g, +more}:
      ih(Fl.State.step(bs, Fl.State{c, e1, Con{g, more}}))(step(bs, F, c, e1, Con{g, more}, h, b))(e)

# FACT: so do any number of steps
def path(m: Nat, +bs: M.Bs(), +F: Ready(bs), t: Fl.Step, +s: Fl.State, f: Fine(t), +e: {Fl.State.run(m, bs, t) == Fl.Step.next{s} : Fl.Step}) -> Fine(Fl.Step.next{s}):
  match m t f:
    case 0n Fl.Step.next{Fl.State{+c, +e1, +fs}} f:
      %e : Fine(_)
      f
    case 1n+(+p) Fl.Step.next{Fl.State{+c, +e1, +fs}} Tuple{h, b}:
      path.next(fs, p, bs, F, c, e1, s, h, b, e, +t2 => f2 => +e2 => path(p, bs, F, t2, s, f2, e2))
    case 0n Fl.Step.done{+v} _:
      end.not(Fine(Fl.Step.next{s}), Fl.Step.done{v}, 0n, bs, s, {==}, e)
    case 1n+(+p) Fl.Step.done{+v} _:
      end.not(Fine(Fl.Step.next{s}), Fl.Step.done{v}, 1n+p, bs, s, {==}, e)
    case 0n Fl.Step.stuck{} _:
      end.not(Fine(Fl.Step.next{s}), Fl.Step.stuck{}, 0n, bs, s, {==}, e)
    case 1n+(+p) Fl.Step.stuck{} _:
      end.not(Fine(Fl.Step.next{s}), Fl.Step.stuck{}, 1n+p, bs, s, {==}, e)
    case 0n Fl.Step.wrong{} _:
      end.not(Fine(Fl.Step.next{s}), Fl.Step.wrong{}, 0n, bs, s, {==}, e)
    case 1n+(+p) Fl.Step.wrong{} _:
      end.not(Fine(Fl.Step.next{s}), Fl.Step.wrong{}, 1n+p, bs, s, {==}, e)

# the call d comes over the hook, or it is wrong at once
def Next(+bs: M.Bs(), +d: Ss.Call) -> Data:
  Either<&2, &2, T(Sa.Call.over(d)), {Ss.Call.step(bs, d) == Fl.Step.wrong{} : Fl.Step}>

# a function that is entered in another way than a frame
def Other(w: Fl.Way) -> Data:
  match w:
    case Fl.Way.frame{}:
      Empty
    case Fl.Way.run{}:
      Unit
    case Fl.Way.exp{}:
      Unit
    case Fl.Way.fun{_}:
      Unit

def hook.wrong(w: Fl.Way, +bs: M.Bs(), +F: Ready(bs), +vs: Fl.Val, +fs: Fms(), h: Other(w)) -> {Ss.Block.step(w, Fl.Block.find(bs, Cu.Hook.fn()), vs, fs) == Fl.Step.wrong{} : Fl.Step}:
  match w:
    case Fl.Way.frame{}:
      Empty.absurd({Ss.Block.step(Fl.Way.frame{}, Fl.Block.find(bs, Cu.Hook.fn()), vs, fs) == Fl.Step.wrong{} : Fl.Step}, h)
    case Fl.Way.run{}:
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, Cu.Hook.fn()), Some{Fl.Block{Cu.Hook.fn(), Fl.Way.frame{}, 1n, Fl.Code.stuck{}}}, Hook.of(bs, F)) : {Ss.Block.step(Fl.Way.run{}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}
    case Fl.Way.exp{}:
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, Cu.Hook.fn()), Some{Fl.Block{Cu.Hook.fn(), Fl.Way.frame{}, 1n, Fl.Code.stuck{}}}, Hook.of(bs, F)) : {Ss.Block.step(Fl.Way.exp{}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}
    case Fl.Way.fun{+z}:
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, Cu.Hook.fn()), Some{Fl.Block{Cu.Hook.fn(), Fl.Way.frame{}, 1n, Fl.Code.stuck{}}}, Hook.of(bs, F)) : {Ss.Block.step(Fl.Way.fun{z}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}

def block.or(z: Bool, +bs: M.Bs(), +F: Ready(bs), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +o: Over(fs), h: Other(w), +e: {Sa.Fn.is_hook(f) == z : Bool}) -> Next(bs, Ss.Call.block{f, w, vs, fs}):
  match z:
    case True{}:
      %Equal.sym(Nt.Fn, f, Cu.Hook.fn(), Rn.fn.eq(f, Cu.Hook.fn(), e)) : Next(bs, Ss.Call.block{_, w, vs, fs})
      Inr{hook.wrong(w, bs, F, vs, fs, h)}
    case False{}:
      Inl{(%Equal.sym(Bool, Sa.Fn.is_hook(f), False{}, e) : T(Bool.pick(Bool, _, Sa.Hook.has(w, vs, fs), Sa.Frames.over(fs))); o)}

def give(+bs: M.Bs(), +v: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Next(bs, Ss.Give.call(v, fs)):
  Inl{Jn.give.over(v, fs, o)}

def n.eval(z: Bool, v: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +fs: Fms(), +o: Over(fs)) -> Next(bs, Ss.Eval.call(z, v, fs)):
  match z v:
    case True{} +v0:
      give(bs, v0, fs, o)
    case False{} Fl.Val.exp{+f, +vs}:
      block.or(Sa.Fn.is_hook(f), bs, F, f, Fl.Way.exp{}, vs, fs, o, Unit{}, {==})
    case False{} Fl.Val.lab{+a0}:
      Inl{o}
    case False{} Fl.Val.rfl{}:
      Inl{o}
    case False{} Fl.Val.opq{}:
      Inl{o}
    case False{} Fl.Val.tup{+a0, +a1, +a2}:
      Inl{o}
    case False{} Fl.Val.ctor{+a0, +a1}:
      Inl{o}
    case False{} Fl.Val.nat{+a0}:
      Inl{o}
    case False{} Fl.Val.u32{+a0}:
      Inl{o}
    case False{} Fl.Val.word{+a0, +a1}:
      Inl{o}
    case False{} Fl.Val.odd{+a0}:
      Inl{o}
    case False{} Fl.Val.fun{+a0, +a1}:
      Inl{o}
    case False{} Fl.Val.nil{}:
      Inl{o}
    case False{} Fl.Val.con{+a0, +a1}:
      Inl{o}

# the call that a tail gives, from the parts of the tail
def Tails(+bs: M.Bs(), +m: Maybe<&2, Ss.Call>) -> Data:
  match m:
    case Some{+d}:
      Next(bs, d)
    case None{}:
      Unit

def n.ret(m: Maybe<&2, Fl.Val>, +bs: M.Bs(), +fs: Fms(), +o: Over(fs)) -> Tails(bs, Maybe.map(&2, Fl.Val, Ss.Call, v => Ss.Give.call(v, fs), m)):
  match m:
    case Some{+v}:
      give(bs, v, fs, o)
    case None{}:
      Unit{}

def n.evals(m: Maybe<&2, Fl.Val>, +bs: M.Bs(), +F: Ready(bs), +fs: Fms(), +o: Over(fs)) -> Tails(bs, Maybe.map(&2, Fl.Val, Ss.Call, (+v) => Ss.Eval.call(Fl.Val.is_data(v), v, fs), m)):
  match m:
    case Some{+v}:
      n.eval(Fl.Val.is_data(v), v, bs, F, fs, o)
    case None{}:
      Unit{}

def n.app(f: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +d: Bool, +x: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Tails(bs, Ss.App.call(d, f, x, fs)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      block.or(Sa.Fn.is_hook(g), bs, F, g, Fl.Way.fun{d}, Fl.Val.con{x, vs}, fs, o, Unit{}, {==})
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def n.apps(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +bs: M.Bs(), +F: Ready(bs), +d: Bool, +fs: Fms(), +o: Over(fs)) -> Tails(bs, Maybe.bind(&2, Fl.Val, Ss.Call, m, g => Maybe.bind(&2, Fl.Val, Ss.Call, n, z => Ss.App.call(d, g, z, fs)))):
  match m n:
    case Some{+g} Some{+z}:
      n.app(g, bs, F, d, z, fs, o)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def n.apply(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +bs: M.Bs(), +t: Bool, +fs: Fms(), +o: Over(fs)) -> Tails(bs, Maybe.bind(&2, Fl.Val, Ss.Call, m, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t, g, xs, fs}, n))):
  match m n:
    case Some{+g} Some{+z}:
      Inl{o}
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def n.jump(m: Maybe<&2, Fl.Val>, +bs: M.Bs(), +F: Ready(bs), +f: Nt.Fn, +fs: Fms(), +o: Over(fs)) -> Tails(bs, Maybe.map(&2, Fl.Val, Ss.Call, vs => Ss.Call.block{f, Fl.Way.run{}, vs, fs}, m)):
  match m:
    case Some{+vs}:
      block.or(Sa.Fn.is_hook(f), bs, F, f, Fl.Way.run{}, vs, fs, o, Unit{}, {==})
    case None{}:
      Unit{}

def n.min(t: Fl.Step, +bs: M.Bs(), +fs: Fms(), +o: Over(fs)) -> Tails(bs, Ss.Min.call(t, fs)):
  match t:
    case Fl.Step.done{+v}:
      give(bs, v, fs, o)
    case Fl.Step.next{_}:
      Unit{}
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def n.mins(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +bs: M.Bs(), +fs: Fms(), +o: Over(fs)) -> Tails(bs, Maybe.bind(&2, Fl.Val, Ss.Call, m, x => Maybe.bind(&2, Fl.Val, Ss.Call, n, z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs)))):
  match m n:
    case Some{+g} Some{+z}:
      n.min(Fl.Step.min(g, z, Nil{}, Nil{}), bs, fs, o)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def tails(c: Fl.Code, +bs: M.Bs(), +F: Ready(bs), +e: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Tails(bs, Ss.Tail.call(Fl.State{c, e, fs})):
  match c:
    case Fl.Code.ret{+a}:
      n.ret(Fl.Atom.val(e, a), bs, fs, o)
    case Fl.Code.eval{+a}:
      n.evals(Fl.Atom.val(e, a), bs, F, fs, o)
    case Fl.Code.app{+d, +f, +x}:
      n.apps(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, F, d, fs, o)
    case Fl.Code.apply{+t, +f, +p}:
      n.apply(Fl.Atom.val(e, f), Fl.Atom.val(e, p), bs, t, fs, o)
    case Fl.Code.jump{+f, +as}:
      n.jump(Fl.Atom.vals(e, as), bs, F, f, fs, o)
    case Fl.Code.min{+a, +b}:
      n.mins(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, fs, o)
    case Fl.Code.op{_, _}:
      Unit{}
    case Fl.Code.push{_, _, _}:
      Unit{}
    case Fl.Code.open{_, _}:
      Unit{}
    case Fl.Code.split{_, _, _}:
      Unit{}
    case Fl.Code.unpair{_, _}:
      Unit{}
    case Fl.Code.pair{_, _, _}:
      Unit{}
    case Fl.Code.data{_, _}:
      Unit{}
    case Fl.Code.rfl{_, _}:
      Unit{}
    case Fl.Code.norm{_, _}:
      Unit{}
    case Fl.Code.mat{_, _, _, _}:
      Unit{}
    case Fl.Code.more{_, _, _}:
      Unit{}
    case Fl.Code.arm{_, _, _, _, _, _}:
      Unit{}
    case Fl.Code.num{_, _, _, _}:
      Unit{}
    case Fl.Code.test{_, _, _, _, _}:
      Unit{}
    case Fl.Code.len{_, _, _}:
      Unit{}
    case Fl.Code.at{_, _, _, _, _}:
      Unit{}
    case Fl.Code.put{_, _, _, _, _, _}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

def tail.next(+bs: M.Bs(), +m: Maybe<&2, Ss.Call>, +d: Ss.Call, e: {m == Some{d} : Maybe<&2, Ss.Call>}, h: Tails(bs, m)) -> Next(bs, d):
  (%e : Tails(bs, _); h)

def Code.evals(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.eval{_}:
      True{}
    case _:
      False{}

def code.not(-G: Type, h: {Fl.Code.eval{Fl.Atom.loc{0n}} == Fl.Code.stuck{} : Fl.Code}) -> G:
  K.ft(G, Equal.cong(Fl.Code, Bool, c => Code.evals(c), Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Code.stuck{}, h))

def eval.next(+bs: M.Bs(), +v: Fl.Val, fs: Fms(), f: Fine(Fl.Step.next{Th.Eval.state(v, fs)})) -> Next(bs, Ss.Call.eval{v, fs}):
  match fs f:
    case Nil{} Tuple{_, b}:
      code.not(Next(bs, Ss.Call.eval{v, Nil{}}), b)
    case Con{+g, +more} Tuple{_, o}:
      Inl{o}

def state.next(fs: Fms(), +bs: M.Bs(), +F: Ready(bs), +c: Fl.Code, +e: Fl.Val, +d: Ss.Call, b: Below(c, fs), h: {Ss.Tail.call(Fl.State{c, e, fs}) == Some{d} : Maybe<&2, Ss.Call>}) -> Next(bs, d):
  match fs:
    case Nil{}:
      K.none.some(Ss.Call, Next(bs, d), d, (%b : {Ss.Tail.call(Fl.State{_, e, Nil{}}) == Some{d} : Maybe<&2, Ss.Call>}; h))
    case Con{+g, +more}:
      tail.next(bs, Ss.Tail.call(Fl.State{c, e, Con{g, more}}), d, h, tails(c, bs, F, e, Con{g, more}, b))

def in.next(+bs: M.Bs(), +F: Ready(bs), s: Fl.State, +d: Ss.Call, f: Fine(Fl.Step.next{s}), h: Th.Ends.in(s, d)) -> Next(bs, d):
  match s f h:
    case Fl.State{+c, +e, +fs} Tuple{_, b} Inl{t}:
      state.next(fs, bs, F, c, e, d, b, t)
    case Fl.State{+c, +e, +fs} f Inr{Tuple{+v, Tuple{+gs, Tuple{a, b}}}}:
      %Equal.sym(Ss.Call, d, Ss.Call.eval{v, gs}, b) : Next(bs, _)
      eval.next(bs, v, gs, (%a : Fine(Fl.Step.next{_}); f))

# Call.is_own of steps.bend
def Own.call(c: Ss.Call) -> Data:
  match c:
    case Ss.Call.done{_}:
      Empty
    case Ss.Call.block{+f, _, _, _}:
      {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}
    case Ss.Call.eval{_, _}:
      Unit
    case Ss.Call.apply{_, _, _, _}:
      Unit
    case Ss.Call.call{_, _, _, _, _}:
      Unit

def begin.block(w: Fl.Way, +bs: M.Bs(), +F: Ready(bs), +f: Nt.Fn, +vs: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Fine(Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs)):
  match w:
    case Fl.Way.fun{+d}:
      f.app.enter(Fl.Block.find(bs, f), d, vs, fs, find.free(bs, f, Blocks.of(bs, F)), o)
    case Fl.Way.run{}:
      f.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs, find.free(bs, f, Blocks.of(bs, F)), o)
    case Fl.Way.exp{}:
      f.enter(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs, find.free(bs, f, Blocks.of(bs, F)), o)
    case Fl.Way.frame{}:
      f.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, vs, fs, find.free(bs, f, Blocks.of(bs, F)), o)

# the first state of a call over the hook
def begin(c: Ss.Call, +bs: M.Bs(), +F: Ready(bs), +o: T(Sa.Call.over(c)), +own: Own.call(c)) -> Fine(Ss.Call.step(bs, c)):
  match c:
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      begin.block(w, bs, F, f, vs, fs, (%own : T(Bool.pick(Bool, _, Sa.Hook.has(w, vs, fs), Sa.Frames.over(fs))); o))
    case Ss.Call.eval{+v, +fs}:
      f.eval(Fl.Val.is_data(v), bs, F, v, fs, o)
    case Ss.Call.apply{+t, +f, +p, +fs}:
      f.apply(p, bs, F, t, f, fs, o)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      f.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, F, f, x, fs, o)

# FACT next: Flow goes from the call c, which is not the hook with a value, to the state s, which calls d
def next(+c: Ss.Call, +bs: M.Bs(), +F: Ready(bs), +o: T(Sa.Call.over(c)), +own: Own.call(c), +i: Nat, +s: Fl.State, +d: Ss.Call, p: Ss.Path(i, bs, Ss.Call.step(bs, c), s), h: Th.Ends.in(s, d)) -> Next(bs, d):
  (e, _) = p
  in.next(bs, F, s, d, path(i, bs, F, Ss.Call.step(bs, c), s, begin(c, bs, F, o, own), e), h)

# A call that does the same
# -------------------------

def Passes(+bs: M.Bs(), t: Th.Then) -> Data:
  match t:
    case Th.Then.pass{+d}:
      Next(bs, d)
    case Th.Then.eval{_, _}:
      Unit
    case Th.Then.none{}:
      Unit

def p.pair(z: Bool, +bs: M.Bs(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Fms()) -> Passes(bs, Th.Pair.then(z, q, a, b, fs)):
  match z:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def p.two(t: Maybe<&2, Fl.Two>, +bs: M.Bs(), +v: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Passes(bs, Th.Two.then(t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      p.pair(Cd.Quan.is_dead(q), bs, q, a, b, fs)
    case None{}:
      give(bs, v, fs, o)

def p.not(v: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +fs: Fms(), +o: Over(fs)) -> Passes(bs, Th.Not.then(v, fs)):
  match v:
    case Fl.Val.exp{+f, +vs}:
      block.or(Sa.Fn.is_hook(f), bs, F, f, Fl.Way.exp{}, vs, fs, o, Unit{}, {==})
    case Fl.Val.lab{+a0}:
      p.two(Fl.Val.two(Fl.Val.lab{a0}), bs, Fl.Val.lab{a0}, fs, o)
    case Fl.Val.rfl{}:
      p.two(Fl.Val.two(Fl.Val.rfl{}), bs, Fl.Val.rfl{}, fs, o)
    case Fl.Val.opq{}:
      p.two(Fl.Val.two(Fl.Val.opq{}), bs, Fl.Val.opq{}, fs, o)
    case Fl.Val.tup{+a0, +a1, +a2}:
      p.two(Fl.Val.two(Fl.Val.tup{a0, a1, a2}), bs, Fl.Val.tup{a0, a1, a2}, fs, o)
    case Fl.Val.ctor{+a0, +a1}:
      p.two(Fl.Val.two(Fl.Val.ctor{a0, a1}), bs, Fl.Val.ctor{a0, a1}, fs, o)
    case Fl.Val.nat{+a0}:
      p.two(Fl.Val.two(Fl.Val.nat{a0}), bs, Fl.Val.nat{a0}, fs, o)
    case Fl.Val.u32{+a0}:
      p.two(Fl.Val.two(Fl.Val.u32{a0}), bs, Fl.Val.u32{a0}, fs, o)
    case Fl.Val.word{+a0, +a1}:
      p.two(Fl.Val.two(Fl.Val.word{a0, a1}), bs, Fl.Val.word{a0, a1}, fs, o)
    case Fl.Val.odd{+a0}:
      p.two(Fl.Val.two(Fl.Val.odd{a0}), bs, Fl.Val.odd{a0}, fs, o)
    case Fl.Val.fun{+a0, +a1}:
      p.two(Fl.Val.two(Fl.Val.fun{a0, a1}), bs, Fl.Val.fun{a0, a1}, fs, o)
    case Fl.Val.nil{}:
      p.two(Fl.Val.two(Fl.Val.nil{}), bs, Fl.Val.nil{}, fs, o)
    case Fl.Val.con{+a0, +a1}:
      p.two(Fl.Val.two(Fl.Val.con{a0, a1}), bs, Fl.Val.con{a0, a1}, fs, o)

def p.eval(z: Bool, +bs: M.Bs(), +F: Ready(bs), +v: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Passes(bs, Th.Eval.then(z, v, fs)):
  match z:
    case True{}:
      give(bs, v, fs, o)
    case False{}:
      p.not(v, bs, F, fs, o)

def p.app(f: Fl.Val, +bs: M.Bs(), +F: Ready(bs), +d: Bool, +x: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Passes(bs, Th.App.then(d, f, x, fs)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      block.or(Sa.Fn.is_hook(g), bs, F, g, Fl.Way.fun{d}, Fl.Val.con{x, vs}, fs, o, Unit{}, {==})
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def p.call(z: Bool, t: Bool, +bs: M.Bs(), +F: Ready(bs), +f: Fl.Val, +x: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Passes(bs, Th.Apply.then(z, t, f, x, fs)):
  match z t:
    case True{} True{}:
      p.app(f, bs, F, True{}, x, fs, o)
    case True{} False{}:
      p.app(f, bs, F, True{}, x, fs, o)
    case False{} False{}:
      p.app(f, bs, F, False{}, x, fs, o)
    case False{} True{}:
      Unit{}

def p.lab(y: Fl.Val, +bs: M.Bs(), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +fs: Fms(), +o: Over(fs)) -> Passes(bs, Th.List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs)):
  match y:
    case Fl.Val.con{+a, +r}:
      Inl{rest.over(r, t, fs, o)}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def p.con(a: Fl.Val, +bs: M.Bs(), +t: Bool, +f: Fl.Val, +y: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Passes(bs, Th.List.then(t, f, Fl.Val.con{a, y}, fs)):
  match a:
    case Fl.Val.lab{+q}:
      p.lab(y, bs, t, f, q, fs, o)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def p.list(xs: Fl.Val, +bs: M.Bs(), +t: Bool, +f: Fl.Val, +fs: Fms(), +o: Over(fs)) -> Passes(bs, Th.List.then(t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      give(bs, f, fs, o)
    case Fl.Val.con{+a, +y}:
      p.con(a, bs, t, f, y, fs, o)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

def passes(c: Ss.Call, +bs: M.Bs(), +F: Ready(bs), +o: T(Sa.Call.over(c))) -> Passes(bs, Th.Call.then(c)):
  match c:
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.eval{+v, +fs}:
      p.eval(Fl.Val.is_data(v), bs, F, v, fs, o)
    case Ss.Call.apply{+t, +f, +p, +fs}:
      p.list(p, bs, t, f, fs, o)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      p.call(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, F, f, x, fs, o)

# FACT same: c does the same as d
def same(+c: Ss.Call, +bs: M.Bs(), +F: Ready(bs), +o: T(Sa.Call.over(c)), +d: Ss.Call, h: Th.Goes.over(c, d)) -> Next(bs, d):
  match h:
    case Inl{e}:
      (%e : Passes(bs, _); passes(c, bs, F, o))
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+fs, Tuple{a, Tuple{b, _}}}}}}:
      %Equal.sym(Ss.Call, d, Ss.Call.eval{Th.Pair.val(k, vs), fs}, b) : Next(bs, _)
      Inl{(%a : T(Sa.Call.over(_)); o)}
