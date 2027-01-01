# The premises of Jump.law hold together: the small program of lanes_shown.bend, from its offer to the value that the first lane takes
# ====================================================================================================================================
#
# Right holds for this program (right): it has one offer, whose call beside gives 7. Then Jump.law takes the state of the lanes from one jump to the next: the first lane makes the
# offer, the lane 1 takes it, enters it and says 7, and the first lane, which has parked, goes on with this value.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./lanes_small.bend as Sm
import ./lanes_state.bend as T
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_gets.bend as I
import ./lanes_live.bend as V
import ./lanes_live_proof.bend as Lp
import ../../../../Compiler/Select/proofs/sim_path.bend as Pa
import ./lanes_shown.bend as Sh
import ./lanes_wrong.bend as Wr
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_proof.bend as Pj

# The offers of the program
# -------------------------

# the call beside of the frame F, whatever values e it has with the hole
def Is.h(+b: Nc.Beside) -> Data:
  Hp.Ex(Fl.Val, e => {b == Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, e, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}} : Nc.Beside})

def none.not(-X: Type, +b: Nc.Beside, q: {None{} == Some{b} : Maybe<&2, Nc.Beside>}) -> X:
  K.none.some(Nc.Beside, X, b, q)

def some.eq(+a: Nc.Beside, +b: Nc.Beside, q: {Some{a} == Some{b} : Maybe<&2, Nc.Beside>}) -> {b == a : Nc.Beside}:
  Equal.sym(Nc.Beside, a, b, Equal.cong(Maybe<&2, Nc.Beside>, Nc.Beside, z => Maybe.default(&2, Nc.Beside, z, a), Some{a}, Some{b}, q))

# the block that Flow finds, by what the names say
def Found(h1: Bool, h2: Bool, h3: Bool, h4: Bool) -> Maybe<&2, Fl.Block>:
  Fl.Block.find.if(h1, Fl.Block{Sh.A(), Fl.Way.run{}, 0n, Fl.Code.ret{Fl.Atom.imm{Sh.Five()}}}, u => Fl.Block.find.if(h2, Fl.Block{Sh.F(), Fl.Way.frame{}, 1n, Fl.Code.push{Sh.G(), [Fl.Atom.loc{0n}], Fl.Code.jump{Sh.H(), Nil{}}}},
    u => Fl.Block.find.if(h3, Fl.Block{Sh.H(), Fl.Way.run{}, 0n, Fl.Code.ret{Fl.Atom.imm{Sh.Seven()}}}, u => Fl.Block.find.if(h4, Fl.Block{Sh.G(), Fl.Way.frame{}, 2n, Fl.Code.ret{Fl.Atom.loc{0n}}}, u => None{}))))

def Finds(+k: Nat, +m: Maybe<&2, Fl.Block>, +vs: Fl.Val, +b: Nc.Beside) -> Data:
  {Nc.Beside.find(k, Sh.Bs(), Fl.Step.enter(m, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), [0n]) == Some{b} : Maybe<&2, Nc.Beside>}

def wrong.not(k: Nat, +b: Nc.Beside, h: {Nc.Beside.find(k, Sh.Bs(), Fl.Step.wrong{}, [0n]) == Some{b} : Maybe<&2, Nc.Beside>}) -> Is.h(b):
  match k:
    case 0n:
      none.not(Is.h(b), b, h)
    case 1n+_:
      none.not(Is.h(b), b, h)

# the frame F, which holds nothing
def by.f(k: Nat, vs: Fl.Val, +b: Nc.Beside, h: Finds(k, Found(False{}, True{}, False{}, False{}), vs, b)) -> Is.h(b):
  match k vs:
    case 0n Fl.Val.con{+x, +y}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, +y}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.lab{+z0}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.rfl{}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.opq{}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.tup{+z0, +z1, +z2}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.ctor{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.nat{+z0}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.u32{+z0}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.word{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.odd{+z0}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.fun{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.exp{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.nil{}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.lab{+z0}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.lab{z0}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.lab{z0}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.rfl{}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.rfl{}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.rfl{}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.opq{}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.opq{}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.opq{}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.tup{+z0, +z1, +z2}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.tup{z0, z1, z2}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.tup{z0, z1, z2}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.ctor{+z0, +z1}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.ctor{z0, z1}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.ctor{z0, z1}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.nat{+z0}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.nat{z0}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nat{z0}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.u32{+z0}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.u32{z0}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.u32{z0}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.word{+z0, +z1}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.word{z0, z1}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.word{z0, z1}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.odd{+z0}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.odd{z0}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.odd{z0}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.fun{+z0, +z1}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.fun{z0, z1}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.fun{z0, z1}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.exp{+z0, +z1}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.exp{z0, z1}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.exp{z0, z1}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))
    case 1n+_ Fl.Val.nil{}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, some.eq(Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, b, h))

# the frame G ends the program
def by.g(k: Nat, vs: Fl.Val, +b: Nc.Beside, h: Finds(k, Found(False{}, False{}, False{}, True{}), vs, b)) -> Is.h(b):
  match k vs:
    case 0n Fl.Val.con{+x, Fl.Val.con{+y, +z}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.con{+y, +z}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.lab{+z0}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.rfl{}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.opq{}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.tup{+z0, +z1, +z2}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.ctor{+z0, +z1}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.nat{+z0}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.u32{+z0}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.word{+z0, +z1}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.odd{+z0}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.fun{+z0, +z1}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.exp{+z0, +z1}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.con{+x, Fl.Val.nil{}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.lab{+z0}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.rfl{}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.opq{}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.tup{+z0, +z1, +z2}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.ctor{+z0, +z1}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.nat{+z0}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.u32{+z0}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.word{+z0, +z1}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.odd{+z0}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.fun{+z0, +z1}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.exp{+z0, +z1}}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.con{+x, Fl.Val.nil{}}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.lab{+z0}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.rfl{}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.opq{}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.tup{+z0, +z1, +z2}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.ctor{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.nat{+z0}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.u32{+z0}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.word{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.odd{+z0}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.fun{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.exp{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 0n Fl.Val.nil{}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.lab{+z0}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.rfl{}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.opq{}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.tup{+z0, +z1, +z2}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.ctor{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.nat{+z0}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.u32{+z0}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.word{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.odd{+z0}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.fun{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.exp{+z0, +z1}:
      none.not(Is.h(b), b, h)
    case 1n+_ Fl.Val.nil{}:
      none.not(Is.h(b), b, h)

def by.name(h1: Bool, h2: Bool, h3: Bool, h4: Bool, +k: Nat, +vs: Fl.Val, +b: Nc.Beside, h: Finds(k, Found(h1, h2, h3, h4), vs, b)) -> Is.h(b):
  match h1 h2 h3 h4:
    case True{} _ _ _:
      wrong.not(k, b, h)
    case False{} True{} _ _:
      by.f(k, vs, b, h)
    case False{} False{} True{} _:
      wrong.not(k, b, h)
    case False{} False{} False{} True{}:
      by.g(k, vs, b, h)
    case False{} False{} False{} False{}:
      wrong.not(k, b, h)

def offer.h(o: T.Offer, f: G.Fine(Sh.Bs(), o)) -> Is.h(T.Offer.beside(o)):
  match o:
    case T.Offer{Fl.Frame{+g, +vs}, +b}:
      (+k, h) = f
      by.name(Nt.Fn.is_eq(Sh.A(), g), Nt.Fn.is_eq(Sh.F(), g), Nt.Fn.is_eq(Sh.H(), g), Nt.Fn.is_eq(Sh.G(), g), k, vs, b, h)

# each offer of the program is fine
def real.fine(k: Nat, +o: T.Offer, h: V.Is.real(k, Sh.Bs(), Sh.Start(), o)) -> G.Fine(Sh.Bs(), o):
  match k:
    case 0n:
      (f, _) = h
      f
    case 1n+_:
      (f, _) = h
      f

def real.h(+o: T.Offer, h: V.Real(Sh.Bs(), Sh.Start(), o)) -> Is.h(T.Offer.beside(o)):
  (+k, r) = h
  offer.h(o, real.fine(k, o, r))

# The program is right
# --------------------

def is_wrong(t: Fl.Step) -> Bool:
  match t:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

# a run that ended well does not come to a wrong step
def ends.not(+m: Nat, +n: Nat, +t: Fl.Step, +v: Fl.Val, +a: {Fl.State.run(m, Sh.Bs(), t) == Fl.Step.done{v} : Fl.Step}, +q: {Fl.State.run(n, Sh.Bs(), t) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  K.ff(Empty, Equal.cong(Fl.Step, Bool, z => is_wrong(z), Fl.Step.done{v}, Fl.Step.wrong{}, Equal.trans(Fl.Step, Fl.Step.done{v}, Fl.State.run(m, Sh.Bs(), t), Fl.Step.wrong{}, Equal.sym(Fl.Step, Fl.State.run(m, Sh.Bs(), t), Fl.Step.done{v}, a),
    Equal.trans(Fl.Step, Fl.State.run(m, Sh.Bs(), t), Fl.State.run(n, Sh.Bs(), t), Fl.Step.wrong{}, Rf.run.same(m, n, Sh.Bs(), t, (%Equal.sym(Fl.Step, Fl.State.run(m, Sh.Bs(), t), Fl.Step.done{v}, a) : {Rf.is_next(_) == False{} : Bool}; {==}),
      (%Equal.sym(Fl.Step, Fl.State.run(n, Sh.Bs(), t), Fl.Step.wrong{}, q) : {Rf.is_next(_) == False{} : Bool}; {==})), q))))

def runs.not(+e: Fl.Val, w: T.Comes(Sh.Bs(), Fl.Step.next{Fl.State{Fl.Code.jump{Sh.H(), Nil{}}, e, [Fl.Frame{Sh.G(), Sh.One(Sh.Five())}]}}, Fl.Step.wrong{})) -> Empty:
  (+n, q) = w
  ends.not(3n, n, Fl.Step.next{Fl.State{Fl.Code.jump{Sh.H(), Nil{}}, e, [Fl.Frame{Sh.G(), Sh.One(Sh.Five())}]}}, Sh.Seven(), {==}, q)

def beside.runs(+e: Fl.Val, w: Fo.Beside.is_wrong(Sh.Bs(), Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, e, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}})) -> Empty:
  runs.not(e, w(Fl.Frame{Sh.G(), Sh.One(Sh.Five())})(Nil{}))

def beside.not(+b: Nc.Beside, h: Is.h(b), w: Fo.Beside.is_wrong(Sh.Bs(), b)) -> Empty:
  (+e, +q) = h
  beside.runs(e, (%q : Fo.Beside.is_wrong(Sh.Bs(), _); w))

def beside.takes(+o: T.Offer, h: Is.h(T.Offer.beside(o))) -> Wr.Takes(Sh.Bs(), o):
  (+e, +q) = h
  %Equal.sym(Nc.Beside, T.Offer.beside(o), Nc.Beside{Fl.Code.jump{Sh.H(), Nil{}}, e, [0n], Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}, [0n, 1n], Nil{}}, q) : {Rf.is_next(Fl.Step.ret(Sh.Bs(), Fl.Val.opq{}, [I.frame(_)])) == True{} : Bool}
  {==}

# each frame that waits goes on
type Sta is Data:
  Sta.a{}
  Sta.f{}
  Sta.g{}

def Sta.step(a: Sta) -> Fl.Step:
  match a:
    case Sta.a{}:
      Sh.Start()
    case Sta.f{}:
      Fl.Step.ret(Sh.Bs(), Sh.Five(), [Sh.Fr()])
    case Sta.g{}:
      Fl.Step.ret(Sh.Bs(), Sh.Seven(), [Fl.Frame{Sh.G(), Sh.One(Sh.Five())}])

def Left(t: Fl.Step) -> T.Frames():
  match t:
    case Fl.Step.next{u}:
      Maybe.default(&2, T.Frames(), Maybe.map(&2, Ss.Call, T.Frames(), d => T.Call.frames(d), Ss.Tail.call(u)), Nil{})
    case _:
      Nil{}

def left(+t: Fl.Step, +n: Nat, +u: Fl.State, +d: Ss.Call, +js: T.Frames(), +f: Fl.Frame, +gs: T.Frames(), h: V.Stops(Sh.Bs(), t, n, u, d, js, f, gs)) -> {Left(Fl.State.run(n, Sh.Bs(), t)) == Pa.On(js, Con{f, gs}) : T.Frames()}:
  (+e, (+q, +j)) = h
  %Equal.sym(Fl.Step, Fl.State.run(n, Sh.Bs(), t), Fl.Step.next{u}, e) : {Left(_) == Pa.On(js, Con{f, gs}) : T.Frames()}
  %Equal.sym(Maybe<&2, Ss.Call>, Ss.Tail.call(u), Some{d}, q) : {Maybe.default(&2, T.Frames(), Maybe.map(&2, Ss.Call, T.Frames(), z => T.Call.frames(z), _), Nil{}) == Pa.On(js, Con{f, gs}) : T.Frames()}
  j

def is_nil(fs: T.Frames()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def nil.not(-X: Type, js: T.Frames(), +f: Fl.Frame, +gs: T.Frames(), h: {Nil{} == Pa.On(js, Con{f, gs}) : T.Frames()}) -> X:
  match js:
    case Nil{}:
      K.ft(X, Equal.cong(T.Frames(), Bool, z => is_nil(z), Nil{}, Con{f, gs}, h))
    case Con{+j, +rest}:
      K.ft(X, Equal.cong(T.Frames(), Bool, z => is_nil(z), Nil{}, Con{j, Pa.On(rest, Con{f, gs})}, h))

def tail(fs: T.Frames()) -> T.Frames():
  match fs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# only the frame g waits
def one(js: T.Frames(), +g: Fl.Frame, +f: Fl.Frame, +gs: T.Frames(), +m: Nat, +y: Fl.Val, h: {[g] == Pa.On(js, Con{f, gs}) : T.Frames()}, l: V.Live(m, Sh.Bs(), Fl.Step.ret(Sh.Bs(), y, [g]))) -> Sigma<Fl.Val, y => V.Live(m, Sh.Bs(), Fl.Step.ret(Sh.Bs(), y, Con{f, gs}))>:
  match js:
    case Nil{}:
      (y, (%h : V.Live(m, Sh.Bs(), Fl.Step.ret(Sh.Bs(), y, _)); l))
    case Con{+j, +rest}:
      nil.not(Sigma<Fl.Val, y => V.Live(m, Sh.Bs(), Fl.Step.ret(Sh.Bs(), y, Con{f, gs}))>, rest, f, gs, Equal.cong(T.Frames(), T.Frames(), z => tail(z), [g], Con{j, Pa.On(rest, Con{f, gs})}, h))

def On.goes(+m: Nat, +f: Fl.Frame, +gs: T.Frames()) -> Type:
  Sigma<Fl.Val, y => V.Live(m, Sh.Bs(), Fl.Step.ret(Sh.Bs(), y, Con{f, gs}))>

def waits.g(n: Nat, +m: Nat, +js: T.Frames(), +f: Fl.Frame, +gs: T.Frames(), h: {Left(Fl.State.run(n, Sh.Bs(), Sta.step(Sta.g{}))) == Pa.On(js, Con{f, gs}) : T.Frames()}) -> On.goes(m, f, gs):
  match n:
    case 0n:
      nil.not(On.goes(m, f, gs), js, f, gs, h)
    case 1n+0n:
      nil.not(On.goes(m, f, gs), js, f, gs, h)
    case 1n+1n+_:
      nil.not(On.goes(m, f, gs), js, f, gs, h)

def waits.f(n: Nat, +m: Nat, +js: T.Frames(), +f: Fl.Frame, +gs: T.Frames(), h: {Left(Fl.State.run(n, Sh.Bs(), Sta.step(Sta.f{}))) == Pa.On(js, Con{f, gs}) : T.Frames()}, l: @+a: Sta -> V.Live(m, Sh.Bs(), Sta.step(a))) -> On.goes(m, f, gs):
  match n:
    case 0n:
      nil.not(On.goes(m, f, gs), js, f, gs, h)
    case 1n+0n:
      one(js, Fl.Frame{Sh.G(), Sh.One(Sh.Five())}, f, gs, m, Sh.Seven(), h, l(Sta.g{}))
    case 1n+1n+0n:
      one(js, Fl.Frame{Sh.G(), Sh.One(Sh.Five())}, f, gs, m, Sh.Seven(), h, l(Sta.g{}))
    case 1n+1n+1n+(+k):
      waits.g(k, m, js, f, gs, h)

def waits.a(n: Nat, +m: Nat, +js: T.Frames(), +f: Fl.Frame, +gs: T.Frames(), h: {Left(Fl.State.run(n, Sh.Bs(), Sta.step(Sta.a{}))) == Pa.On(js, Con{f, gs}) : T.Frames()}, l: @+a: Sta -> V.Live(m, Sh.Bs(), Sta.step(a))) -> On.goes(m, f, gs):
  match n:
    case 0n:
      one(js, Sh.Fr(), f, gs, m, Sh.Five(), h, l(Sta.f{}))
    case 1n+(+k):
      waits.f(k, m, js, f, gs, h, l)

def alive.ends(a: Sta, +n: Nat, q: {Fl.State.run(n, Sh.Bs(), Sta.step(a)) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  match a:
    case Sta.a{}:
      ends.not(5n, n, Sta.step(Sta.a{}), Sh.Seven(), {==}, q)
    case Sta.f{}:
      ends.not(4n, n, Sta.step(Sta.f{}), Sh.Seven(), {==}, q)
    case Sta.g{}:
      ends.not(1n, n, Sta.step(Sta.g{}), Sh.Seven(), {==}, q)

def alive.ask(a: Sta, k: V.Ask, +m: Nat, l: @+a: Sta -> V.Live(m, Sh.Bs(), Sta.step(a))) -> V.Tells(Sh.Bs(), Sta.step(a), k, +f => +gs => On.goes(m, f, gs)):
  match a k:
    case +a0 V.Ask.wrong{+n}:
      q => alive.ends(a0, n, q)
    case Sta.a{} V.Ask.waits{+n, +u, +d, +js, +f, +gs}:
      h => waits.a(n, m, js, f, gs, left(Sta.step(Sta.a{}), n, u, d, js, f, gs, h), l)
    case Sta.f{} V.Ask.waits{+n, +u, +d, +js, +f, +gs}:
      h => waits.f(n, m, js, f, gs, left(Sta.step(Sta.f{}), n, u, d, js, f, gs, h), l)
    case Sta.g{} V.Ask.waits{+n, +u, +d, +js, +f, +gs}:
      h => waits.g(n, m, js, f, gs, left(Sta.step(Sta.g{}), n, u, d, js, f, gs, h))

def alive(k: Nat, +a: Sta) -> V.Live(k, Sh.Bs(), Sta.step(a)):
  match k:
    case 0n:
      +n => q => alive.ends(a, n, q)
    case 1n+(+m):
      +q => alive.ask(a, q, m, +b => alive(m, b))

def right() -> V.Right(Sh.Bs(), Sh.Start()):
  (+n => q => ends.not(5n, n, Sh.Start(), Sh.Seven(), {==}, q), (+o => r => w => beside.not(T.Offer.beside(o), real.h(o, r), w), +o => +fs => +y => r => _ => beside.takes(o, real.h(o, r))))

# One jump after another
# ----------------------

def Ck() -> Maybe<&2, Ss.Call>:
  Some{Sh.Call.a()}

def All.of(+ts: List<&2, T.Task>, +ss: J.Saids()) -> Type:
  J.Means(Sh.Bs(), Sh.Start(), T.All{ts, ss, Ck()})

def Open() -> J.Entries():
  Sh.Ent(T.Phase.open{})

def First(+c: Ss.Call) -> T.Task:
  T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, Open()}

def Other(+c: Ss.Call) -> T.Task:
  T.Task{Some{T.Own{1n, Sh.Off(), Nil{}}}, T.Hand.runs{1n}, T.Point.call{c}, Nil{}}

def At.jump(+v: Fl.Val) -> Fl.State:
  Fl.State{Fl.Code.jump{Sh.H(), Nil{}}, Sh.One(v), [Fl.Frame{Sh.G(), Sh.One(v)}]}

def begin() -> All.of([Sh.Task.a(Nil{})], Nil{}):
  +w = {Sm.few(Sh.Bs(), Sh.Start(), Sh.Call.a(), {==}) : Sm.Small(Sh.Bs(), Sh.Start(), Sh.Call.a())}
  (Sh.shown.check(), (((Unit{}, (Sh.held.a(), w)), Unit{}), (Sh.held.a(), w)))

# the first lane makes an offer of F
def offers() -> All.of([First(Sh.Call.a())], Nil{}):
  Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.offers{None{}, 0n, Sh.Call.a(), Nil{}, 1n, Sh.Off(), Nil{}}, Nil{}, Nil{}, Nil{}, Ck(), right(), begin(), (Sh.fine.off(), (((Nil{}, {==}), {==}), {==})), Unit{})

# the lane 1 takes it
def takes() -> All.of([First(Sh.Call.a()), Sh.Helper()], Nil{}):
  Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.takes{None{}, T.Hand.runs{0n}, T.Point.call{Sh.Call.a()}, Nil{}, 1n, Sh.Off(), T.Phase.open{}, Nil{}, Nil{}, 1n}, Nil{}, Nil{}, Nil{}, Ck(), right(), offers(), ({==}, ({==}, {==})), Unit{})

# and comes to the call beside
def enters() -> All.of([First(Sh.Call.a()), Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}):
  Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.enters{1n, Sh.Off(), Nil{}, 1n, Sh.Call.h(Fl.Val.opq{}), 1n, At.jump(Fl.Val.opq{}), Nil{}}, [First(Sh.Call.a())], Nil{}, Nil{}, Ck(), right(), takes(), (Sh.comes.off(), (({==}, ({==}, Inl{{==}})), ({==}, {==}))), Unit{})

# A gave 5 to F
def runs() -> All.of([First(Sh.Call.f()), Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}):
  Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.runs{None{}, 0n, Sh.Call.a(), Sh.Call.f(), 0n, Fl.State{Fl.Code.ret{Fl.Atom.imm{Sh.Five()}}, Fl.Val.nil{}, [Sh.Fr()]}, Open(), Nil{}}, Nil{}, [Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}, Ck(), right(), enters(),
    ((({==}, (Nil{}, {==})), ({==}, Inl{{==}})), (({==}, {==}), Inl{{==}})), Unit{})

# the call beside is the one that the lane 1 has: the first lane parks
def bes.eq(n: Nat, +r: Nc.Beside, h: {Nc.Frame.beside(n, Sh.Bs(), [0n], Sh.Fr(), Sh.Five()) == Some{r} : Maybe<&2, Nc.Beside>}) -> {r == Sh.Bes(Sh.Five()) : Nc.Beside}:
  match n:
    case 0n:
      none.not({r == Sh.Bes(Sh.Five()) : Nc.Beside}, r, h)
    case 1n+_:
      some.eq(Sh.Bes(Sh.Five()), r, h)

def parks.of(h: J.Jump.gives(J.Jump.waits{None{}, 0n, Sh.Five(), 1n, Sh.Off(), T.Phase.open{}, Nil{}, Sh.Call.h(Sh.Five()), 1n, At.jump(Sh.Five()), Nil{}}, Sh.Bs(), Sh.Start(), Nil{}, [Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}, Ck())) -> All.of([Sh.Parked(), Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}):
  (+r, (m, (_, ((+n, e), _)))) = h
  %bes.eq(n, r, e) : All.of([T.Task{None{}, T.Hand.parks{}, T.Point.waits{1n, Sh.Off(), _, Nil{}}, Nil{}}, Other(Sh.Call.h(Fl.Val.opq{}))], Nil{})
  m

def parks() -> All.of([Sh.Parked(), Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}):
  parks.of(Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.waits{None{}, 0n, Sh.Five(), 1n, Sh.Off(), T.Phase.open{}, Nil{}, Sh.Call.h(Sh.Five()), 1n, At.jump(Sh.Five()), Nil{}}, Nil{}, [Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}, Ck(), right(), runs(), (Sh.comes.off(), (({==}, ({==}, Inl{{==}})), (({==}, {==}), {==}))), Unit{}))

# H gives 7 in the lane 1
def gives() -> All.of([Sh.Parked(), Other(Sh.Call.g(Fl.Val.opq{}))], Nil{}):
  Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.runs{Some{T.Own{1n, Sh.Off(), Nil{}}}, 1n, Sh.Call.h(Fl.Val.opq{}), Sh.Call.g(Fl.Val.opq{}), 0n, Fl.State{Fl.Code.ret{Fl.Atom.imm{Sh.Seven()}}, Fl.Val.nil{}, [Fl.Frame{Sh.G(), Sh.One(Fl.Val.opq{})}]}, Nil{}, Nil{}}, [Sh.Parked()], Nil{}, Nil{}, Ck(), right(), parks(),
    ((({==}, (Nil{}, {==})), ({==}, Inl{{==}})), (({==}, {==}), Inl{{==}})), Unit{})

# this is the value of the offer, and the lane 1 is free
def said() -> All.of([Sh.Parked()], [T.Said{1n, Sh.Off(), Sh.Seven()}]) & J.Lane.none([Sh.Parked()], 1n):
  Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.said{1n, Sh.Off(), Nil{}, 1n, Sh.Seven(), Nil{}}, [Sh.Parked()], Nil{}, Nil{}, Ck(), right(), gives(), (2n, ({==}, ((Nil{}, {==}), (Nil{}, {==})))), Unit{})

def gets.of(h: All.of([Sh.Parked()], [T.Said{1n, Sh.Off(), Sh.Seven()}]) & J.Lane.none([Sh.Parked()], 1n)) -> All.of([T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Sh.Call.g(Sh.Five())}, Nil{}}], Nil{}) & J.Ids.none(Nil{}, 1n):
  (m, _) = h
  Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.gets{None{}, T.Hand.parks{}, 1n, Sh.Off(), Sh.Bes(Sh.Five()), Nil{}, Nil{}, 0n, Sh.Off(), Sh.Seven(), Nil{}, Nil{}}, Nil{}, Nil{}, [T.Said{1n, Sh.Off(), Sh.Seven()}], Ck(), right(), m, ({==}, ({==}, Inr{{==}})), Sm.few(Sh.Bs(), Sh.Start(), Sh.Call.g(Sh.Five()), {==}))

# THE FIRST LANE GOES ON WITH IT, from the frame G with 5 and 7
def gets() -> All.of([T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Sh.Call.g(Sh.Five())}, Nil{}}], Nil{}) & J.Ids.none(Nil{}, 1n):
  gets.of(said())

# or nobody will say it: then the first lane makes the call H itself, with 5, and has no entry for it
def again() -> All.of([T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Sh.Call.h(Sh.Five())}, Nil{}}, Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}):
  Pj.jump()(Sh.Bs(), Sh.Start(), J.Jump.again{None{}, T.Hand.parks{}, 1n, Sh.Off(), Sh.Bes(Sh.Five()), Nil{}, Nil{}, 0n, Sh.Call.h(Sh.Five())}, Nil{}, [Other(Sh.Call.h(Fl.Val.opq{}))], Nil{}, Ck(), right(), parks(),
    (((1n, ({==}, (Nil{}, {==}))), ((Nil{}, {==}), (At.jump(Sh.Five()), ((0n, ({==}, (Nil{}, {==}))), (Sh.Call.h(Sh.Five()), ({==}, {==})))))), (({==}, {==}), ({==}, Inr{{==}}))), Sm.few(Sh.Bs(), Sh.Start(), Sh.Call.h(Sh.Five()), {==}))
