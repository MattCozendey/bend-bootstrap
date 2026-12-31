# selection: a path of Flow leaves the frames below it alone
# ==========================================================
#
# A code changes the frames only when it leaves its block. So the path of sim_spec.bend stays above the frames that it
# started on, and is the same for all other frames (lanes_path.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/alike.bend as A
import ../../Native/proofs/acts.bend as Ac
import ../../Native/proofs/exits.bend as Ex
import ../../Native/proofs/one.bend as Oc
import ../../Native/proofs/calls.bend as Cc
import ../../Native/proofs/reach.bend as Re
import ../../Native/proofs/waits.bend as Wt
import ../../Native/calls.bend as Nc
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./run_flow.bend as Rf
import ./sim_spec.bend as Ss
import ./lanes_calls.bend as C

def Fs() -> Data:
  List<&2, Fl.Frame>

def Bls() -> Data:
  List<&2, Fl.Block>

def On(js: Fs(), fs: Fs()) -> Fs():
  List.append(&2, Fl.Frame, js, fs)

def on.on(js: Fs(), +fs: Fs(), +gs: Fs()) -> {On(On(js, fs), gs) == On(js, On(fs, gs)) : Fs()}:
  K.app.assoc(Fl.Frame, js, fs, gs)

# What a code can do
# ------------------

def Push(+c: Fl.Code) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Fl.Atom>, as => Hp.Ex(Fl.Code, d => {c == Fl.Code.push{f, as, d} : Fl.Code})))

def Is.op(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.op{_, _}:
      True{}
    case _:
      False{}

# c stays in its block, leaves it, or pushes a frame
def Way(+c: Fl.Code) -> Data:
  Gc.Alt(K.P2(A.T(Ac.Head(c, Nil{})), K.P2(A.F(Ex.Leaver(c)), A.T(Bool.or(Re.Stops(c), Is.op(c))))), Gc.Alt(A.T(Ex.Leaver(c)), Push(c)))

def way(c: Fl.Code) -> Way(c):
  match c:
    case Fl.Code.op{+o, _}:
      Inl{(Oc.op.nil(o), ({==}, K.or.t(Bool.not(Nc.Op.is_cell(o)))))}
    case Fl.Code.push{+f, +as, +d}:
      Inr{Inr{(f, (as, (d, {==})))}}
    case Fl.Code.open{+a, +d}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.split{+z, +a, +d}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.unpair{+a, +d}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.pair{+z, +a, +d}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.data{+a, +d}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.rfl{+a, +d}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.norm{+a, +d}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.mat{+a, +z, +h, +m}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.more{+a, +h, +m}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.num{+z, +a, +h, +m}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      Inl{(K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(b, Nil{}), Oc.atom.nil(a), Oc.atom.nil(b)), ({==}, {==}))}
    case Fl.Code.len{+a, +h, +m}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      Inl{(K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}), Nc.Atom.is_there(i, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(k, Nil{}), Oc.atom.nil(a), Oc.atom.nil(k)), Oc.atom.nil(i)), ({==}, {==}))}
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      Inl{(K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}) && Nc.Atom.is_there(i, Nil{}), Nc.Atom.is_there(x, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}), Nc.Atom.is_there(i, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(k, Nil{}), Oc.atom.nil(a), Oc.atom.nil(k)), Oc.atom.nil(i)), Oc.atom.nil(x)), ({==}, {==}))}
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m}:
      Inl{(Oc.atom.nil(a), ({==}, {==}))}
    case Fl.Code.ret{_}:
      Inr{Inl{{==}}}
    case Fl.Code.eval{_}:
      Inr{Inl{{==}}}
    case Fl.Code.app{_, _, _}:
      Inr{Inl{{==}}}
    case Fl.Code.apply{_, _, _}:
      Inr{Inl{{==}}}
    case Fl.Code.jump{_, _}:
      Inr{Inl{{==}}}
    case Fl.Code.min{_, _}:
      Inr{Inl{{==}}}
    case Fl.Code.stuck{}:
      Inr{Inl{{==}}}

# One step
# --------

def State.code(s: Fl.State) -> Fl.Code:
  match s:
    case Fl.State{c, _, _}:
      c

# the next step of s stays in its block
def Inner(s: Fl.State) -> Data:
  {Ex.Leaver(State.code(s)) == False{} : Bool}

def Over(+gs: Fs(), +fs: Fs()) -> Data:
  Hp.Ex(Fs(), js => {gs == On(js, fs) : Fs()})

# t has the frames fs, if it goes on
def Kept(t: Fl.Step, +fs: Fs()) -> Data:
  match t:
    case Fl.Step.next{Fl.State{_, _, +gs}}:
      Over(gs, fs)
    case _:
      Unit

def kept.act(o: Ac.Act, +e: Fl.Val, +fs: Fs()) -> Kept(Ac.Act.step(o, e, fs), fs):
  match o:
    case Ac.Act.stay{_}:
      (Nil{}, {==})
    case Ac.Act.bind{_, _}:
      (Nil{}, {==})
    case Ac.Act.stuck{}:
      Unit{}
    case Ac.Act.wrong{}:
      Unit{}

def kept.inner(+bs: Bls(), +c: Fl.Code, +e: Fl.Val, +fs: Fs(), i: Ac.Instr(bs, c, Nil{}, e, c0 => k0 => Ac.Good(Ac.Want.kid{c}, c0, k0))) -> Kept(Fl.State.step(bs, Fl.State{c, e, fs}), fs):
  (+o, (_, f)) = i
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, fs}), Ac.Act.step(o, e, fs), f(e, A.same.refl(Nil{}, e), fs)) : Kept(_, fs)
  kept.act(o, e, fs)

def kept.push(m: A.MV(), +f: Nt.Fn, +d: Fl.Code, +e: Fl.Val, +fs: Fs()) -> Kept(Fl.Step.with(m, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}), fs):
  match m:
    case Some{+vs}:
      ([Fl.Frame{f, vs}], {==})
    case None{}:
      Unit{}

def kept.way(+bs: Bls(), +c: Fl.Code, +e: Fl.Val, +fs: Fs(), l: A.F(Ex.Leaver(c)), w: Way(c)) -> Kept(Fl.State.step(bs, Fl.State{c, e, fs}), fs):
  match w:
    case Inl{Tuple{+t, _}}:
      kept.inner(bs, c, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{c}, c, t, Wt.nexts.kid(c)))
    case Inr{Inl{t}}:
      K.ft(Kept(Fl.State.step(bs, Fl.State{c, e, fs}), fs), (%t : {_ == False{} : Bool}; l))
    case Inr{Inr{Tuple{+f, Tuple{+as, Tuple{+d, +q}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{f, as, d}, q) : Kept(Fl.State.step(bs, Fl.State{_, e, fs}), fs)
      kept.push(Fl.Atom.vals(e, as), f, d, e, fs)

def kept(+bs: Bls(), s: Fl.State, l: Inner(s)) -> Kept(Fl.State.step(bs, s), Ss.Step.frames(Fl.Step.next{s})):
  match s:
    case Fl.State{+c, +e, +fs}:
      kept.way(bs, c, e, fs, l, way(c))

# Paths
# -----

def here(+bs: Bls(), s: Fl.State) -> Ss.Path(0n, bs, Fl.Step.next{s}, s):
  match s:
    case Fl.State{_, _, _}:
      ({==}, (Nil{}, {==}))

def over.down(+gs: Fs(), +hs: Fs(), +js: Fs(), +fs: Fs(), +e: {hs == On(js, fs) : Fs()}, o: Over(gs, hs)) -> Over(gs, fs):
  (+ks, q) = o
  (On(ks, js), Equal.trans(Fs(), gs, On(ks, hs), On(On(ks, js), fs), q, (%Equal.sym(Fs(), hs, On(js, fs), e) : {On(ks, _) == On(On(ks, js), fs) : Fs()}; Equal.sym(Fs(), On(On(ks, js), fs), On(ks, On(js, fs)), on.on(ks, js, fs)))))

# what stays above hs stays above the frames below it
def above.down(i: Nat, +bs: Bls(), t: Fl.Step, +hs: Fs(), +js: Fs(), +fs: Fs(), +e: {hs == On(js, fs) : Fs()}, a: Ss.Above(i, bs, t, hs)) -> Ss.Above(i, bs, t, fs):
  match i t:
    case 0n Fl.Step.next{Fl.State{_, _, +gs}}:
      over.down(gs, hs, js, fs, e, a)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +u, +gs}}:
      (o, rest) = a
      (over.down(gs, hs, js, fs, e, o), above.down(m, bs, Fl.State.step(bs, Fl.State{c, u, gs}), hs, js, fs, e, rest))
    case 0n Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.done{v}, fs), a)
    case 0n Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.stuck{}, fs), a)
    case 0n Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.wrong{}, fs), a)
    case 1n+(+m) Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(1n+m, bs, Fl.Step.done{v}, fs), a)
    case 1n+(+m) Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(1n+m, bs, Fl.Step.stuck{}, fs), a)
    case 1n+(+m) Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(1n+m, bs, Fl.Step.wrong{}, fs), a)

def above.done(i: Nat, +bs: Bls(), +v: Fl.Val, +fs: Fs(), a: Ss.Above(i, bs, Fl.Step.done{v}, Nil{})) -> Ss.Above(i, bs, Fl.Step.done{v}, fs):
  match i:
    case 0n:
      a
    case 1n+_:
      a

def above.stuck(i: Nat, +bs: Bls(), +fs: Fs(), a: Ss.Above(i, bs, Fl.Step.stuck{}, Nil{})) -> Ss.Above(i, bs, Fl.Step.stuck{}, fs):
  match i:
    case 0n:
      a
    case 1n+_:
      a

def above.wrong(i: Nat, +bs: Bls(), +fs: Fs(), a: Ss.Above(i, bs, Fl.Step.wrong{}, Nil{})) -> Ss.Above(i, bs, Fl.Step.wrong{}, fs):
  match i:
    case 0n:
      a
    case 1n+_:
      a

def above.kept(i: Nat, +bs: Bls(), t: Fl.Step, +fs: Fs(), k: Kept(t, fs), a: Ss.Above(i, bs, t, Ss.Step.frames(t))) -> Ss.Above(i, bs, t, fs):
  match t:
    case Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (+js, q) = k
      above.down(i, bs, Fl.Step.next{Fl.State{c, e, gs}}, gs, js, fs, q, a)
    case Fl.Step.done{+v}:
      above.done(i, bs, v, fs, a)
    case Fl.Step.stuck{}:
      above.stuck(i, bs, fs, a)
    case Fl.Step.wrong{}:
      above.wrong(i, bs, fs, a)

# one step more at the start
def step(+bs: Bls(), +i: Nat, s: Fl.State, +u: Fl.State, l: Inner(s), h: Ss.Path(i, bs, Fl.State.step(bs, s), u)) -> Ss.Path(1n+i, bs, Fl.Step.next{s}, u):
  match s:
    case Fl.State{+c, +e, +fs}:
      (r, a) = h
      (r, ((Nil{}, {==}), above.kept(i, bs, Fl.State.step(bs, Fl.State{c, e, fs}), fs, kept(bs, Fl.State{c, e, fs}, l), a)))

# One path after another
# ----------------------

def above.frames(j: Nat, +bs: Bls(), t: Fl.Step, +c: Fl.Code, +e: Fl.Val, +gs: Fs(), +fs: Fs(), q: {Fl.State.run(j, bs, t) == Fl.Step.next{Fl.State{c, e, gs}} : Fl.Step}, a: Ss.Above(j, bs, t, fs)) -> Over(gs, fs):
  match j t:
    case 0n Fl.Step.next{Fl.State{+c2, +e2, +hs}}:
      %Equal.cong(Fl.Step, Fs(), z => Ss.Step.frames(z), Fl.Step.next{Fl.State{c2, e2, hs}}, Fl.Step.next{Fl.State{c, e, gs}}, q) : Over(_, fs)
      a
    case 1n+(+m) Fl.Step.next{Fl.State{+c2, +e2, +hs}}:
      (_, rest) = a
      above.frames(m, bs, Fl.State.step(bs, Fl.State{c2, e2, hs}), c, e, gs, fs, q, rest)
    case 0n Fl.Step.done{_}:
      Empty.absurd(Over(gs, fs), a)
    case 0n Fl.Step.stuck{}:
      Empty.absurd(Over(gs, fs), a)
    case 0n Fl.Step.wrong{}:
      Empty.absurd(Over(gs, fs), a)
    case 1n+_ Fl.Step.done{_}:
      Empty.absurd(Over(gs, fs), a)
    case 1n+_ Fl.Step.stuck{}:
      Empty.absurd(Over(gs, fs), a)
    case 1n+_ Fl.Step.wrong{}:
      Empty.absurd(Over(gs, fs), a)

def above.on(j: Nat, +i: Nat, +bs: Bls(), t: Fl.Step, +u: Fl.Step, +fs: Fs(), q: {Fl.State.run(j, bs, t) == u : Fl.Step}, a: Ss.Above(j, bs, t, fs), b: Ss.Above(i, bs, u, fs)) -> Ss.Above(Nat.add(j, i), bs, t, fs):
  match j t:
    case 0n Fl.Step.next{+s}:
      %Equal.sym(Fl.Step, Fl.Step.next{s}, u, q) : Ss.Above(i, bs, _, fs)
      b
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (o, rest) = a
      (o, above.on(m, i, bs, Fl.State.step(bs, Fl.State{c, e, gs}), u, fs, q, rest, b))
    case 0n Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(i, bs, Fl.Step.done{v}, fs), a)
    case 0n Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(i, bs, Fl.Step.stuck{}, fs), a)
    case 0n Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(i, bs, Fl.Step.wrong{}, fs), a)
    case 1n+(+m) Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(1n+Nat.add(m, i), bs, Fl.Step.done{v}, fs), a)
    case 1n+(+m) Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(1n+Nat.add(m, i), bs, Fl.Step.stuck{}, fs), a)
    case 1n+(+m) Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(1n+Nat.add(m, i), bs, Fl.Step.wrong{}, fs), a)

# a path from t to the state of c, and one from there on
def path.on(+j: Nat, +i: Nat, +bs: Bls(), +t: Fl.Step, +c: Fl.Code, +e: Fl.Val, +gs: Fs(), +s: Fl.State, +q: {Fl.State.run(j, bs, t) == Fl.Step.next{Fl.State{c, e, gs}} : Fl.Step}, +a: Ss.Above(j, bs, t, Ss.Step.frames(t)), h: Ss.Path(i, bs, Fl.Step.next{Fl.State{c, e, gs}}, s)) ->
  Ss.Path(Nat.add(j, i), bs, t, s):
  (r, b) = h
  (Equal.trans(Fl.Step, Fl.State.run(Nat.add(j, i), bs, t), Fl.State.run(i, bs, Fl.State.run(j, bs, t)), Fl.Step.next{s}, Rf.run.add(j, i, bs, t), (%Equal.sym(Fl.Step, Fl.State.run(j, bs, t), Fl.Step.next{Fl.State{c, e, gs}}, q) : {Fl.State.run(i, bs, _) == Fl.Step.next{s} : Fl.Step}; r)),
    above.on(j, i, bs, t, Fl.Step.next{Fl.State{c, e, gs}}, Ss.Step.frames(t), q, a, above.kept(i, bs, Fl.Step.next{Fl.State{c, e, gs}}, Ss.Step.frames(t), above.frames(j, bs, t, c, e, gs, Ss.Step.frames(t), q, a), b)))

# Runs that are the same for all frames below
# -------------------------------------------

def At(+c: Fl.Code, +e: Fl.Val, +js: Fs(), +fs: Fs()) -> Fl.Step:
  Fl.Step.next{Fl.State{c, e, On(js, fs)}}

def Goes(+n: Nat, +bs: Bls(), +t: Fl.Step) -> Data:
  {Rf.is_next(Fl.State.run(n, bs, t)) == True{} : Bool}

# a run that goes on after n steps goes on before
def goes.before(+k: Nat, +n: Nat, +bs: Bls(), +t: Fl.Step, +le: Gc.Le(k, n), +h: Goes(n, bs, t), b: Bool, +e: {Rf.is_next(Fl.State.run(k, bs, t)) == b : Bool}) -> A.T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      +stay = {Rf.run.stays(k, Nat.sub(n, k), bs, t, e) : {Fl.State.run(Nat.add(k, Nat.sub(n, k)), bs, t) == Fl.State.run(k, bs, t) : Fl.Step}}
      +same = {(%K.le.sub(k, n, le) : {Fl.State.run(_, bs, t) == Fl.State.run(k, bs, t) : Fl.Step}; stay) : {Fl.State.run(n, bs, t) == Fl.State.run(k, bs, t) : Fl.Step}}
      Equal.trans(Bool, False{}, Rf.is_next(Fl.State.run(k, bs, t)), True{}, Equal.sym(Bool, Rf.is_next(Fl.State.run(k, bs, t)), False{}, e), (%same : {Rf.is_next(_) == True{} : Bool}; h))

def goes.at(+k: Nat, +n: Nat, +bs: Bls(), +t: Fl.Step, +le: Gc.Le(k, n), +h: Goes(n, bs, t)) -> Goes(k, bs, t):
  +b = {goes.before(k, n, bs, t, le, h, Rf.is_next(Fl.State.run(k, bs, t)), {==}) : A.T(Rf.is_next(Fl.State.run(k, bs, t)))}
  b

def low.frame(-bs: Bls(), b: C.Bad(bs)) -> Fl.Frame:
  (f, _) = b
  f

def low.ret(+bs: Bls(), b: C.Bad(bs), +z: Fl.Val, +fs: Fs()) -> {Fl.Step.ret(bs, z, Con{low.frame(bs, b), fs}) == Fl.Step.wrong{} : Fl.Step}:
  (_, no) = b
  no(z, fs)

# the frame of lanes_calls.bend that takes no value
def Low.frame(+bs: Bls()) -> Fl.Frame:
  low.frame(bs, C.bad(bs))

def low.wrong(+bs: Bls(), +z: Fl.Val, +fs: Fs()) -> {Fl.Step.ret(bs, z, Con{Low.frame(bs), fs}) == Fl.Step.wrong{} : Fl.Step}:
  low.ret(bs, C.bad(bs), z, fs)

# the run still goes on, on the frames fs
def More(+bs: Bls(), +t: Fl.Step, +fs: Fs()) -> Type:
  Nc.Stage.holds(Nc.Stage.more{}, bs, fs, t)

def not.on(-G: Type, +m: Nat, +k: Nat, +bs: Bls(), +t: Fl.Step, +u: Fl.Step, +le: Gc.Le(m, k), +g: Goes(k, bs, t), +q: {Fl.State.run(m, bs, t) == u : Fl.Step}, no: {Rf.is_next(u) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Rf.is_next(Fl.State.run(m, bs, t)), False{}, Equal.sym(Bool, Rf.is_next(Fl.State.run(m, bs, t)), True{}, goes.at(m, k, bs, t, le, g)), (%Equal.sym(Fl.Step, Fl.State.run(m, bs, t), u, q) : {Rf.is_next(_) == False{} : Bool}; no)))

# a run that goes on, on a frame that takes no value, goes on in the same way on all frames
def more.of(st: Nc.Stage, +m: Nat, +k: Nat, +bs: Bls(), +t: Fl.Step, +u: Fl.Step, +bad: Fl.Frame, +fs: Fs(), no: @+z: Fl.Val -> @+gs: Fs() -> {Fl.Step.ret(bs, z, Con{bad, gs}) == Fl.Step.wrong{} : Fl.Step},
  a: A.T(Nc.Stage.is_after(st, m, k)), hb: Nc.Stage.holds(st, bs, [bad], Fl.State.run(m, bs, t)), hr: Nc.Stage.holds(st, bs, fs, Fl.State.run(m, bs, u)), +g: Goes(k, bs, t)) -> More(bs, Fl.State.run(k, bs, u), fs):
  match st:
    case Nc.Stage.more{}:
      %K.eq.nat(m, k, a) : More(bs, Fl.State.run(_, bs, u), fs)
      hr
    case Nc.Stage.back{+z}:
      not.on(More(bs, Fl.State.run(k, bs, u), fs), m, k, bs, t, Fl.Step.wrong{}, a, g, Equal.trans(Fl.Step, Fl.State.run(m, bs, t), Fl.Step.ret(bs, z, [bad]), Fl.Step.wrong{}, hb, no(z, Nil{})), {==})
    case Nc.Stage.stuck{}:
      not.on(More(bs, Fl.State.run(k, bs, u), fs), m, k, bs, t, Fl.Step.stuck{}, a, g, hb, {==})
    case Nc.Stage.wrong{}:
      not.on(More(bs, Fl.State.run(k, bs, u), fs), m, k, bs, t, Fl.Step.wrong{}, a, g, hb, {==})

def nil.more(+bs: Bls(), t: Fl.Step, h: {Rf.is_next(t) == True{} : Bool}) -> More(bs, t, Nil{}):
  match t:
    case Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (c, (e, (gs, Equal.cong(Fs(), Fl.Step, z => Fl.Step.next{Fl.State{c, e, z}}, gs, On(gs, Nil{}), Equal.sym(Fs(), On(gs, Nil{}), gs, K.app.nil(Fl.Frame, gs))))))
    case Fl.Step.done{+v}:
      K.ff(More(bs, Fl.Step.done{v}, Nil{}), h)
    case Fl.Step.stuck{}:
      K.ff(More(bs, Fl.Step.stuck{}, Nil{}), h)
    case Fl.Step.wrong{}:
      K.ff(More(bs, Fl.Step.wrong{}, Nil{}), h)

def more.at(fs: Fs(), +k: Nat, +bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +bad: Fl.Frame, no: @+z: Fl.Val -> @+gs: Fs() -> {Fl.Step.ret(bs, z, Con{bad, gs}) == Fl.Step.wrong{} : Fl.Step},
  +g: Goes(k, bs, At(c, e, js, [bad])), +r: Goes(k, bs, At(c, e, js, fs))) -> More(bs, Fl.State.run(k, bs, At(c, e, js, fs)), fs):
  match fs:
    case Nil{}:
      nil.more(bs, Fl.State.run(k, bs, At(c, e, js, Nil{})), r)
    case Con{+f, +rest}:
      more.of(Cc.stage.of(bs, k, c, e, Nil{}, js, Oc.one(bs, k, c, e, Nil{}, js, Oc.sees.nil(c))), Cc.stage.steps(bs, k, c, e, Nil{}, js, Oc.one(bs, k, c, e, Nil{}, js, Oc.sees.nil(c))), k, bs, At(c, e, js, [bad]), At(c, e, js, Con{f, rest}), bad, Con{f, rest}, no,
        Cc.stage.after(bs, k, c, e, Nil{}, js, Oc.one(bs, k, c, e, Nil{}, js, Oc.sees.nil(c))),
        Cc.stage.at(bs, k, c, e, Nil{}, js, Oc.one(bs, k, c, e, Nil{}, js, Oc.sees.nil(c)), e, A.same.refl(Nil{}, e), bad, Nil{}),
        Cc.stage.at(bs, k, c, e, Nil{}, js, Oc.one(bs, k, c, e, Nil{}, js, Oc.sees.nil(c)), e, A.same.refl(Nil{}, e), f, rest), g)

def next.run(+k: Nat, +bs: Bls(), +t: Fl.Step, +c: Fl.Code, +e: Fl.Val, +gs: Fs(), q: {Fl.State.run(k, bs, t) == Fl.Step.next{Fl.State{c, e, gs}} : Fl.Step}) -> {Fl.State.run(1n+k, bs, t) == Fl.State.step(bs, Fl.State{c, e, gs}) : Fl.Step}:
  %K.add.comm(k, 1n) : {Fl.State.run(_, bs, t) == Fl.State.step(bs, Fl.State{c, e, gs}) : Fl.Step}
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(k, 1n), bs, t), Fl.State.run(1n, bs, Fl.State.run(k, bs, t)), Fl.State.step(bs, Fl.State{c, e, gs}), Rf.run.add(k, 1n, bs, t),
    (%Equal.sym(Fl.Step, Fl.State.run(k, bs, t), Fl.Step.next{Fl.State{c, e, gs}}, q) : {Fl.State.run(1n, bs, _) == Fl.State.step(bs, Fl.State{c, e, gs}) : Fl.Step}; C.run.zero(bs, Fl.State.step(bs, Fl.State{c, e, gs}))))

def rise.last(+bs: Bls(), +t: Fl.Step, +fs: Fs(), m: More(bs, t, fs)) -> Ss.Above(0n, bs, t, fs):
  (+c, (+e, (+js, q))) = m
  %Equal.sym(Fl.Step, t, Fl.Step.next{Fl.State{c, e, On(js, fs)}}, q) : Ss.Above(0n, bs, _, fs)
  (js, {==})

def rise.next(+i: Nat, +k: Nat, +bs: Bls(), +t: Fl.Step, +fs: Fs(), m: More(bs, Fl.State.run(k, bs, t), fs), a: Ss.Above(i, bs, Fl.State.run(1n+k, bs, t), fs)) -> Ss.Above(1n+i, bs, Fl.State.run(k, bs, t), fs):
  (+c, (+e, (+js, +q))) = m
  %Equal.sym(Fl.Step, Fl.State.run(k, bs, t), Fl.Step.next{Fl.State{c, e, On(js, fs)}}, q) : Ss.Above(1n+i, bs, _, fs)
  ((js, {==}), (%next.run(k, bs, t, c, e, On(js, fs), q) : Ss.Above(i, bs, _, fs); a))

def up.to(+k: Nat, +i: Nat, -n: Nat, all: {Nat.add(k, i) == n : Nat}) -> Gc.Le(k, n):
  %all : Gc.Le(k, _)
  K.le.add(k, i)

# from the k-th step on, where i are left of n
def rise(i: Nat, +k: Nat, +n: Nat, +bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +fs: Fs(), +all: {Nat.add(k, i) == n : Nat}, +g: Goes(n, bs, At(c, e, js, [Low.frame(bs)])), +r: Goes(n, bs, At(c, e, js, fs))) ->
  Ss.Above(i, bs, Fl.State.run(k, bs, At(c, e, js, fs)), fs):
  match i:
    case 0n:
      rise.last(bs, Fl.State.run(k, bs, At(c, e, js, fs)), fs, more.at(fs, k, bs, c, e, js, Low.frame(bs), +z => +gs => low.wrong(bs, z, gs), goes.at(k, n, bs, At(c, e, js, [Low.frame(bs)]), up.to(k, 0n, n, all), g), goes.at(k, n, bs, At(c, e, js, fs), up.to(k, 0n, n, all), r)))
    case 1n+(+m):
      rise.next(m, k, bs, At(c, e, js, fs), fs, more.at(fs, k, bs, c, e, js, Low.frame(bs), +z => +gs => low.wrong(bs, z, gs), goes.at(k, n, bs, At(c, e, js, [Low.frame(bs)]), up.to(k, 1n+m, n, all), g), goes.at(k, n, bs, At(c, e, js, fs), up.to(k, 1n+m, n, all), r)),
        rise(m, 1n+k, n, bs, c, e, js, fs, (%all : {Nat.add(1n+k, m) == _ : Nat}; Equal.sym(Nat, Nat.add(k, 1n+m), 1n+Nat.add(k, m), K.add.succ(k, m))), g, r))

def next.is(-t: Fl.Step, +s: Fl.State, q: {t == Fl.Step.next{s} : Fl.Step}) -> {Rf.is_next(t) == True{} : Bool}:
  %Equal.sym(Fl.Step, t, Fl.Step.next{s}, q) : {Rf.is_next(_) == True{} : Bool}
  {==}

# a run that comes to one state, whatever frames are below js, stays above them. h: it does so on all of them
def above.all(+n: Nat, +bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +d: Fl.Code, +u: Fl.Val, +ks: Fs(), +fs: Fs(), q: {Fl.State.run(n, bs, At(c, e, js, fs)) == At(d, u, ks, fs) : Fl.Step},
  h: @+gs: Fs() -> {Fl.State.run(n, bs, At(c, e, js, gs)) == At(d, u, ks, gs) : Fl.Step}) -> Ss.Above(n, bs, At(c, e, js, fs), fs):
  rise(n, 0n, n, bs, c, e, js, fs, {==}, next.is(Fl.State.run(n, bs, At(c, e, js, [Low.frame(bs)])), Fl.State{d, u, On(ks, [Low.frame(bs)])}, h([Low.frame(bs)])), next.is(Fl.State.run(n, bs, At(c, e, js, fs)), Fl.State{d, u, On(ks, fs)}, q))
