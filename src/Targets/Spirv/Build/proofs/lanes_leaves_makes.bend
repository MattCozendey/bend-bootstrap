import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_below.bend as Kf
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ./lanes_block.bend as Bl
import ./lanes_far.bend as Fa
import ./lanes_jump_held.bend as H
import ./lanes_meets.bend as Mt
import ./lanes_next_on.bend as No
import ./lanes_next_way.bend as Nw
import ./lanes_now.bend as N
import ./lanes_offer_real.bend as Of
import ./lanes_state.bend as T
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_tasks_gets.bend as I
import ./lanes_tasks_waits.bend as Tw
import ./lanes_went_flow.bend as Wf

# The call beside comes to the next call, over more blocks than one
# =================================================================
#
# N.Makes of ./lanes_now.bend says that the block behind the call beside ends in a state u with Ends.in(u, c). FACTs over, in.first, in.not: this is false when the lane comes to c by a go-over. Rt.eval of a constructor that is no Data goes over into
# Rt.eval of its pair (Goes.over), and the state at the end of the block evaluates the constructor, not the pair. The jumps to both are jump_two with no mark, so N.Since (Passes) lets the walk go through the first one.
#
# Made says less: u ends with some call that has the frames of c. LEMMA made: Makes says so. LEMMA held: this is all that the user of Makes needs (./lanes_jump_held.bend). LEMMA blocks: it goes on over each block (Hop of ./lanes_meets.bend), when c is no
# call of Rt.call, which has four words: no jump with two words goes there.

# The counterexample
# ------------------

def Lab() -> List<&2, Word(8n)>:
  Nil{}

def Con0() -> Fl.Val:
  Fl.Val.ctor{Lab(), Fl.Val.con{Fl.Val.exp{Fl.Rt.app(), Fl.Val.nil{}}, Fl.Val.nil{}}}

def Tup0() -> Fl.Val:
  Th.Pair.val(Lab(), Fl.Val.con{Fl.Val.exp{Fl.Rt.app(), Fl.Val.nil{}}, Fl.Val.nil{}})

# FACT
def over(+fs: P.Fs()) -> Th.Goes.over(Ss.Call.eval{Con0(), fs}, Ss.Call.eval{Tup0(), fs}):
  Inr{(Lab(), (Fl.Val.con{Fl.Val.exp{Fl.Rt.app(), Fl.Val.nil{}}, Fl.Val.nil{}}, (fs, ({==}, ({==}, ({==}, {==}))))))}

# FACT
def in.first(+fs: P.Fs()) -> Th.Ends.in(Th.Eval.state(Con0(), fs), Ss.Call.eval{Con0(), fs}):
  Inr{(Con0(), (fs, ({==}, {==})))}

def Call.tup(c: Maybe<&2, Ss.Call>) -> Bool:
  match c:
    case Some{Ss.Call.eval{Fl.Val.tup{_, _, _}, _}}:
      True{}
    case _:
      False{}

def State.tup(u: Fl.State) -> Bool:
  match u:
    case Fl.State{_, Fl.Val.con{Fl.Val.tup{_, _, _}, _}, _}:
      True{}
    case _:
      False{}

def tup.of(v: Fl.Val, +fs: P.Fs(), +e: {Call.tup(Some{Ss.Call.eval{v, fs}}) == True{} : Bool}) -> {State.tup(Th.Eval.state(v, fs)) == True{} : Bool}:
  match v e:
    case Fl.Val.tup{_, _, _} _:
      {==}
    case Fl.Val.lab{+z0} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.lab{z0}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.rfl{} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.rfl{}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.opq{} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.opq{}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.ctor{+z0, +z1} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.ctor{z0, z1}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.nat{+z0} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.nat{z0}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.u32{+z0} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.u32{z0}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.word{+z0, +z1} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.word{z0, z1}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.odd{+z0} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.odd{z0}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.fun{+z0, +z1} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.fun{z0, z1}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.exp{+z0, +z1} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.exp{z0, z1}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.nil{} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.nil{}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Fl.Val.con{+z0, +z1} e:
      K.ft({State.tup(Th.Eval.state(Fl.Val.con{z0, z1}, fs)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))

# FACT
def in.not(+fs: P.Fs(), h: Th.Ends.in(Th.Eval.state(Con0(), fs), Ss.Call.eval{Tup0(), fs})) -> Empty:
  match h:
    case Inl{+q}:
      K.ft(Empty, Equal.sym(Bool, False{}, True{}, Equal.cong(Maybe<&2, Ss.Call>, Bool, x => Call.tup(x), Some{Ss.Call.eval{Con0(), fs}}, Some{Ss.Call.eval{Tup0(), fs}}, q)))
    case Inr{Tuple{+v, Tuple{+gs, Tuple{+p, +q}}}}:
      K.ft(Empty, Equal.sym(Bool, False{}, True{}, Equal.trans(Bool, False{}, State.tup(Th.Eval.state(v, gs)), True{}, Equal.cong(Fl.State, Bool, x => State.tup(x), Th.Eval.state(Con0(), fs), Th.Eval.state(v, gs), p),
        tup.of(v, gs, Equal.sym(Bool, True{}, Call.tup(Some{Ss.Call.eval{v, gs}}), Equal.cong(Ss.Call, Bool, x => Call.tup(Some{x}), Ss.Call.eval{Tup0(), fs}, Ss.Call.eval{v, gs}, q))))))

# The frames at a go-over
# -----------------------

def Calls(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.call{_, _, _, _, _}:
      True{}
    case _:
      False{}

def Fits(+gs: P.Fs(), +d: Ss.Call) -> Data:
  Gc.Alt({T.Call.frames(d) == gs : P.Fs()}, {Calls(d) == True{} : Bool})

def Shape(+gs: P.Fs(), m: Th.Then) -> Data:
  match m:
    case Th.Then.pass{+d}:
      Fits(gs, d)
    case Th.Then.eval{_, _}:
      Unit
    case Th.Then.none{}:
      Unit

def rest(+xs: Fl.Val, +t: Bool, +q: List<&2, Word(8n)>, +f: Fl.Val, +x: Fl.Val, +fs: P.Fs()) -> Fits(fs, Ss.Call.call{t, q, f, x, Fl.Step.apply.rest(t, xs, fs)}):
  Inr{{==}}

def lab(y: Fl.Val, +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +fs: P.Fs()) -> Shape(fs, Th.List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs)):
  match y:
    case Fl.Val.con{+x, +xs}:
      rest(xs, t, q, f, x, fs)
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

def con(a: Fl.Val, +t: Bool, +f: Fl.Val, +y: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.List.then(t, f, Fl.Val.con{a, y}, fs)):
  match a:
    case Fl.Val.lab{+q}:
      lab(y, t, f, q, fs)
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

def list(xs: Fl.Val, +t: Bool, +f: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.List.then(t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      Inl{B.give.frames(f, fs)}
    case Fl.Val.con{+a, +y}:
      con(a, t, f, y, fs)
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

def pair(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Pair.then(dead, q, a, b, fs)):
  match dead:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def two(t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Two.then(t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair(Cd.Quan.is_dead(q), q, a, b, fs)
    case None{}:
      Inl{B.give.frames(v, fs)}

def not(v: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Not.then(v, fs)):
  match v:
    case Fl.Val.exp{_, _}:
      Inl{{==}}
    case Fl.Val.lab{+z0}:
      two(Fl.Val.two(Fl.Val.lab{z0}), Fl.Val.lab{z0}, fs)
    case Fl.Val.rfl{}:
      two(Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs)
    case Fl.Val.opq{}:
      two(Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs)
    case Fl.Val.tup{+z0, +z1, +z2}:
      two(Fl.Val.two(Fl.Val.tup{z0, z1, z2}), Fl.Val.tup{z0, z1, z2}, fs)
    case Fl.Val.ctor{+z0, +z1}:
      two(Fl.Val.two(Fl.Val.ctor{z0, z1}), Fl.Val.ctor{z0, z1}, fs)
    case Fl.Val.nat{+z0}:
      two(Fl.Val.two(Fl.Val.nat{z0}), Fl.Val.nat{z0}, fs)
    case Fl.Val.u32{+z0}:
      two(Fl.Val.two(Fl.Val.u32{z0}), Fl.Val.u32{z0}, fs)
    case Fl.Val.word{+z0, +z1}:
      two(Fl.Val.two(Fl.Val.word{z0, z1}), Fl.Val.word{z0, z1}, fs)
    case Fl.Val.odd{+z0}:
      two(Fl.Val.two(Fl.Val.odd{z0}), Fl.Val.odd{z0}, fs)
    case Fl.Val.fun{+z0, +z1}:
      two(Fl.Val.two(Fl.Val.fun{z0, z1}), Fl.Val.fun{z0, z1}, fs)
    case Fl.Val.nil{}:
      two(Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs)
    case Fl.Val.con{+z0, +z1}:
      two(Fl.Val.two(Fl.Val.con{z0, z1}), Fl.Val.con{z0, z1}, fs)

def eval(data: Bool, +v: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Eval.then(data, v, fs)):
  match data:
    case True{}:
      Inl{B.give.frames(v, fs)}
    case False{}:
      not(v, fs)

def app(f: Fl.Val, +d: Bool, +x: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.App.then(d, f, x, fs)):
  match f:
    case Fl.Val.fun{_, _}:
      Inl{{==}}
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

def call(dead: Bool, t: Bool, +f: Fl.Val, +x: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Apply.then(dead, t, f, x, fs)):
  match dead t:
    case True{} True{}:
      app(f, True{}, x, fs)
    case True{} False{}:
      app(f, True{}, x, fs)
    case False{} False{}:
      app(f, False{}, x, fs)
    case False{} True{}:
      Unit{}

def then(c: Ss.Call) -> Shape(T.Call.frames(c), Th.Call.then(c)):
  match c:
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.eval{+v, +fs}:
      eval(Fl.Val.is_data(v), v, fs)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      list(xs, t, f, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      call(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, fs)

def pair.val(+c: Ss.Call, +d: Ss.Call, +fs: P.Fs(), +v: Fl.Val, +w: Fl.Val, +a: {c == Ss.Call.eval{v, fs} : Ss.Call}, +b: {d == Ss.Call.eval{w, fs} : Ss.Call}) -> Fits(T.Call.frames(c), d):
  %Equal.sym(Ss.Call, c, Ss.Call.eval{v, fs}, a) : Fits(T.Call.frames(_), d)
  %Equal.sym(Ss.Call, d, Ss.Call.eval{w, fs}, b) : Fits(fs, _)
  Inl{{==}}

# FACT
def fits(+c: Ss.Call, +d: Ss.Call, h: Th.Goes.over(c, d)) -> Fits(T.Call.frames(c), d):
  match h:
    case Inl{+e}:
      (%e : Shape(T.Call.frames(c), _); then(c))
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+fs, Tuple{+a, Tuple{+b, _}}}}}}:
      pair.val(c, d, fs, Fl.Val.ctor{k, vs}, Th.Pair.val(k, vs), a, b)

# More blocks
# -----------

# the block ends with some call that has the frames of c
def Tells(+u: Fl.State, +c: Ss.Call) -> Data:
  Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(u) == Some{e} : Maybe<&2, Ss.Call>}, {T.Call.frames(e) == T.Call.frames(c) : P.Fs()}))

def Made(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +c: Ss.Call) -> Data:
  Gc.And(N.Comes.above(bs, T.Beside.go(r, fs), Ss.Call.step(bs, c), Nc.Beside.frames(r, fs)), Gc.And(N.On(T.Call.frames(c), Nc.Beside.frames(r, fs)),
    Hp.Ex(Fl.State, u => Gc.And(N.Comes.above(bs, T.Beside.go(r, fs), Fl.Step.next{u}, Nc.Beside.frames(r, fs)), Tells(u, c)))))

# LEMMA
def made(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +c: Ss.Call, h: N.Makes(bs, r, fs, c)) -> Made(bs, r, fs, c):
  (a, (o, (+u, (b, t)))) = h
  (a, (o, (u, (b, B.in.tail(u, c, t)))))

# LEMMA. As H.makes
def held(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +d: Ss.Call, k: T.Task.comes(bs, s, own, T.Point.waits{id, o, r, fs}), m: Made(bs, r, fs, d)) -> Of.Held(T.Call.frames(d), own, bs, s):
  (_, (v, (+u, (+a, +t)))) = m
  H.held.in(own, bs, s, T.Beside.go(r, fs), Nc.Beside.frames(r, fs), d, H.mid.mine(own, bs, s, r, fs, I.mine.of(own, bs, s, id, o, r, fs, k)), I.go.zero(bs, r, fs), u, a, v, t)

# The frames of a call that is not at the end of a block
# ------------------------------------------------------

def Wide(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.call{_, _, _, _, _}:
      True{}
    case Ss.Call.block{_, Fl.Way.fun{_}, _, _}:
      True{}
    case _:
      False{}

def Broad(m: Th.Then) -> Data:
  match m:
    case Th.Then.pass{+d}:
      {Wide(d) == True{} : Bool}
    case Th.Then.eval{_, _}:
      Unit
    case Th.Then.none{}:
      Unit

def broad.app(f: Fl.Val, +d: Bool, +x: Fl.Val, +fs: P.Fs()) -> Broad(Th.App.then(d, f, x, fs)):
  match f:
    case Fl.Val.fun{_, _}:
      {==}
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

def broad.call(dead: Bool, t: Bool, +f: Fl.Val, +x: Fl.Val, +fs: P.Fs()) -> Broad(Th.Apply.then(dead, t, f, x, fs)):
  match dead t:
    case True{} True{}:
      broad.app(f, True{}, x, fs)
    case True{} False{}:
      broad.app(f, True{}, x, fs)
    case False{} False{}:
      broad.app(f, False{}, x, fs)
    case False{} True{}:
      Unit{}

def broad(c: Ss.Call, +w: {Wide(c) == True{} : Bool}) -> Broad(Th.Call.then(c)):
  match c:
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      broad.call(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, fs)
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.eval{+v, +fs}:
      K.ft(Broad(Th.Call.then(Ss.Call.eval{v, fs})), Equal.sym(Bool, False{}, True{}, w))
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      K.ft(Broad(Th.Call.then(Ss.Call.apply{t, f, xs, fs})), Equal.sym(Bool, False{}, True{}, w))

# a wide call goes over into a wide one
def wide.over(+c: Ss.Call, +d: Ss.Call, +w: {Wide(c) == True{} : Bool}, h: Th.Goes.over(c, d)) -> {Wide(d) == True{} : Bool}:
  match h:
    case Inl{+e}:
      %e : Broad(_)
      broad(c, w)
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+fs, Tuple{+a, _}}}}}:
      K.ft({Wide(d) == True{} : Bool}, Equal.trans(Bool, True{}, Wide(c), False{}, Equal.sym(Bool, Wide(c), True{}, w), Equal.cong(Ss.Call, Bool, x => Wide(x), c, Ss.Call.eval{Fl.Val.ctor{k, vs}, fs}, a)))

def calls.wide(c: Ss.Call, +w: {Calls(c) == True{} : Bool}) -> {Wide(c) == True{} : Bool}:
  match c w:
    case Ss.Call.call{_, _, _, _, _} _:
      {==}
    case Ss.Call.block{+a0, +a1, +a2, +a3} w:
      K.ft({Wide(Ss.Call.block{a0, a1, a2, a3}) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, w))
    case Ss.Call.done{_} w:
      w
    case Ss.Call.eval{_, _} w:
      w
    case Ss.Call.apply{_, _, _, _} w:
      w

# Over each block
# ---------------

# as Made, and of a wide call only that the lane comes there
def Behind(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +c: Ss.Call) -> Data:
  Gc.And(N.Comes.above(bs, T.Beside.go(r, fs), Ss.Call.step(bs, c), Nc.Beside.frames(r, fs)), Gc.And(N.On(T.Call.frames(c), Nc.Beside.frames(r, fs)),
    Gc.Alt({Wide(c) == True{} : Bool}, Hp.Ex(Fl.State, u => Gc.And(N.Comes.above(bs, T.Beside.go(r, fs), Fl.Step.next{u}, Nc.Beside.frames(r, fs)), Tells(u, c))))))

def begins.of(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +c: Ss.Call, h: Made(bs, r, fs, c)) -> Behind(bs, r, fs, c):
  (a, (o, k)) = h
  (a, (o, Inr{k}))

# LEMMA
def begins(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +c: Ss.Call, h: N.Makes(bs, r, fs, c)) -> Behind(bs, r, fs, c):
  begins.of(bs, r, fs, c, made(bs, r, fs, c, h))

def chain(+bs: T.Blocks(), +s: Fl.Step, +m: Fl.Step, +t: Fl.Step, +gs: P.Fs(), a: N.Comes.above(bs, s, m, gs), +z: Ss.Above(0n, bs, m, gs), b: N.Comes.above(bs, m, t, gs)) -> N.Comes.above(bs, s, t, gs):
  (+n, (+q, +x)) = a
  (+j, (+p, +y)) = b
  (Nat.add(n, j), (Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, j), bs, s), Fl.State.run(j, bs, Fl.State.run(n, bs, s)), t, Rf.run.add(n, j, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), m, q) : {Fl.State.run(j, bs, _) == t : Fl.Step}; p)),
    B.chain.above(j, n, bs, s, m, gs, x, q, z, y)))

def tells.over(+u: Fl.State, +d: Ss.Call, +e: Ss.Call, t: Tells(u, d), +q: {T.Call.frames(e) == T.Call.frames(d) : P.Fs()}) -> Tells(u, e):
  (+c, (+a, +b)) = t
  (c, (a, Equal.trans(P.Fs(), T.Call.frames(c), T.Call.frames(d), T.Call.frames(e), b, Equal.sym(P.Fs(), T.Call.frames(e), T.Call.frames(d), q))))

def ends.over(-s: Fl.State -> Data, +d: Ss.Call, +e: Ss.Call, k: Gc.Alt({Wide(d) == True{} : Bool}, Hp.Ex(Fl.State, u => Gc.And(s(u), Tells(u, d)))), +g: Th.Goes.over(d, e), f: Fits(T.Call.frames(d), e)) -> Gc.Alt({Wide(e) == True{} : Bool}, Hp.Ex(Fl.State, u => Gc.And(s(u), Tells(u, e)))):
  match k f:
    case Inl{+w} _:
      Inl{wide.over(d, e, w, g)}
    case Inr{_} Inr{+w}:
      Inl{calls.wide(e, w)}
    case Inr{Tuple{+u, Tuple{a, t}}} Inl{+q}:
      Inr{(u, (a, tells.over(u, d, e, t, q)))}

def hop.far(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +d: Ss.Call, +e: Ss.Call, +a: N.Comes.above(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)), +o: P.Over(Bl.Call.below(d), Nc.Beside.frames(r, fs)), +i: Nat, +u: Fl.State,
  +go: Mt.Goes(bs, i, u, Ss.Call.step(bs, d), e), +k: Kf.Keeps(bs, d)) -> Behind(bs, r, fs, e):
  +gs = Nc.Beside.frames(r, fs)
  +s = T.Beside.go(r, fs)
  +t = Ss.Call.step(bs, d)
  +z = {Fa.far.zero(bs, i, u, t, e, gs, go, E.over.trans(Ss.Step.frames(t), Bl.Call.below(d), gs, No.keeps.over(bs, d, k), o)) : Ss.Above(0n, bs, t, gs)}
  +y = {B.path.down(t, i, bs, u, gs, Wf.far.path(bs, i, u, t, e, go), z) : Ss.Above(i, bs, t, gs)}
  (chain(bs, s, t, Ss.Call.step(bs, e), gs, a, z, (1n+i, (Wf.far.run(bs, i, u, t, e, go), (%Equal.sym(Nat, Nat.sub(i, 0n), i, B.sub.zero(i)) : Ss.Above(_, bs, t, gs); y)))), (No.hop(bs, d, e, gs, Inl{(i, (u, (go, k)))}, o),
    Inr{(u, (chain(bs, s, t, Fl.Step.next{u}, gs, a, z, (i, (B.path.run(i, bs, t, u, Wf.far.path(bs, i, u, t, e, go)), Tw.above.less(i, bs, t, gs, y)))), B.in.tail(u, e, K.p2.snd({Fl.State.step(bs, u) == Ss.Call.step(bs, e) : Fl.Step}, Th.Ends.in(u, e), K.p2.snd(Ss.Path(i, bs, t, u), Gc.And({Fl.State.step(bs, u) == Ss.Call.step(bs, e) : Fl.Step}, Th.Ends.in(u, e)), go)))))}))

def hop.pass(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +d: Ss.Call, +e: Ss.Call, m: Behind(bs, r, fs, d), +o: P.Over(Bl.Call.below(d), Nc.Beside.frames(r, fs)), +q: {Ss.Call.step(bs, d) == Ss.Call.step(bs, e) : Fl.Step}, +g: Th.Goes.over(d, e)) -> Behind(bs, r, fs, e):
  (a, (_, w)) = m
  +gs = Nc.Beside.frames(r, fs)
  +s = T.Beside.go(r, fs)
  ((%q : N.Comes.above(bs, s, _, gs); a), (No.hop(bs, d, e, gs, Inr{(q, g)}, o), ends.over(u => N.Comes.above(bs, s, Fl.Step.next{u}, gs), d, e, w, g, fits(d, e, g))))

def hop.on(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +d: Ss.Call, +e: Ss.Call, m: Behind(bs, r, fs, d), +o: P.Over(Bl.Call.below(d), Nc.Beside.frames(r, fs)), h: Mt.Hop(bs, d, e)) -> Behind(bs, r, fs, e):
  match m h:
    case Tuple{+a, _} Inl{Tuple{+i, Tuple{+u, Tuple{+go, +k}}}}:
      hop.far(bs, r, fs, d, e, a, o, i, u, go, k)
    case m Inr{Tuple{+q, +g}}:
      hop.pass(bs, r, fs, d, e, m, o, q, g)

# LEMMA
def hop(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +d: Ss.Call, +e: Ss.Call, +m: Behind(bs, r, fs, d), +n: {Mt.Takes(d) == False{} : Bool}, +h: Mt.Hop(bs, d, e)) -> Behind(bs, r, fs, e):
  (_, (+o, _)) = m
  hop.on(bs, r, fs, d, e, m, (%Equal.sym(P.Fs(), Bl.Call.below(d), T.Call.frames(d), Nw.whole(d, n)) : P.Over(_, Nc.Beside.frames(r, fs)); o), h)

# LEMMA
def blocks(k: Nat, +bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +a: Mt.Pose, +b: Mt.Pose, +m: Behind(bs, r, fs, Mt.Pose.call(a)), +n: Gc.Alt({k == 0n : Nat}, {Mt.Takes(Mt.Pose.call(a)) == False{} : Bool}), h: Mt.Blocks(k, bs, a, b)) -> Behind(bs, r, fs, Mt.Pose.call(b)):
  match k n h:
    case 0n _ +e:
      %e : Behind(bs, r, fs, Mt.Pose.call(_))
      m
    case 1n+(+k) Inl{+z} _:
      K.ft(Behind(bs, r, fs, Mt.Pose.call(b)), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+k, Equal.sym(Nat, 1n+k, 0n, z)))
    case 1n+(+k) Inr{+t} Tuple{+d, Tuple{Tuple{+p, Tuple{_, +l}}, Tuple{_, +q}}}:
      blocks(k, bs, r, fs, d, b, hop(bs, r, fs, Mt.Pose.call(a), Mt.Pose.call(d), m, t, p), l, q)

# LEMMA
def last(+bs: T.Blocks(), +r: Nc.Beside, +fs: P.Fs(), +c: Ss.Call, m: Behind(bs, r, fs, c), +w: {Wide(c) == False{} : Bool}) -> Made(bs, r, fs, c):
  match m:
    case Tuple{+a, Tuple{+o, Inr{+k}}}:
      (a, (o, k))
    case Tuple{_, Tuple{_, Inl{+x}}}:
      K.ft(Made(bs, r, fs, c), Equal.trans(Bool, True{}, Wide(c), False{}, Equal.sym(Bool, Wide(c), True{}, x), w))
