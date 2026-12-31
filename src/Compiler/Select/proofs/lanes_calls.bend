# lanes: calls over frames, and how two runs meet
# ===============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Native/proofs/alike.bend as A
import ../../Native/proofs/acts.bend as Ac
import ../../Native/proofs/walk.bend as Wa
import ../../Native/proofs/one.bend as On
import ../../Native/proofs/calls.bend as Cc
import ../../Flow/impl.bend as Fl
import ./run_flow.bend as Rf
import ./sim_spec.bend as Ss
import ./lanes_spec.bend as L
import ./lanes_frames.bend as Fr

def Bls() -> Data:
  List<&2, Fl.Block>

# Calls over frames
# -----------------

def over.over(c: Ss.Call, js: Fr.Fs(), +fs: Fr.Fs()) -> {L.Call.over(L.Call.over(c, js), fs) == L.Call.over(c, Fr.On(js, fs)) : Ss.Call}:
  match c js:
    case Ss.Call.done{_} Nil{}:
      {==}
    case Ss.Call.done{_} Con{Fl.Frame{_, _}, _}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +ks} +js0:
      Equal.cong(Fr.Fs(), Ss.Call, z => Ss.Call.block{f, w, vs, z}, Fr.On(Fr.On(ks, js0), fs), Fr.On(ks, Fr.On(js0, fs)), Fr.on.on(ks, js0, fs))
    case Ss.Call.eval{+v, +ks} +js0:
      Equal.cong(Fr.Fs(), Ss.Call, z => Ss.Call.eval{v, z}, Fr.On(Fr.On(ks, js0), fs), Fr.On(ks, Fr.On(js0, fs)), Fr.on.on(ks, js0, fs))
    case Ss.Call.apply{+t, +f, +p, +ks} +js0:
      Equal.cong(Fr.Fs(), Ss.Call, z => Ss.Call.apply{t, f, p, z}, Fr.On(Fr.On(ks, js0), fs), Fr.On(ks, Fr.On(js0, fs)), Fr.on.on(ks, js0, fs))
    case Ss.Call.call{+t, +q, +f, +x, +ks} +js0:
      Equal.cong(Fr.Fs(), Ss.Call, z => Ss.Call.call{t, q, f, x, z}, Fr.On(Fr.On(ks, js0), fs), Fr.On(ks, Fr.On(js0, fs)), Fr.on.on(ks, js0, fs))

def over.bare(c: Ss.Call) -> {L.Call.over(L.Call.bare(c), L.Call.frames(c)) == c : Ss.Call}:
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def over.nil(c: Ss.Call) -> {L.Call.over(c, Nil{}) == c : Ss.Call}:
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +ks}:
      Equal.cong(Fr.Fs(), Ss.Call, z => Ss.Call.block{f, w, vs, z}, Fr.On(ks, Nil{}), ks, Fr.on.nil(ks))
    case Ss.Call.eval{+v, +ks}:
      Equal.cong(Fr.Fs(), Ss.Call, z => Ss.Call.eval{v, z}, Fr.On(ks, Nil{}), ks, Fr.on.nil(ks))
    case Ss.Call.apply{+t, +f, +p, +ks}:
      Equal.cong(Fr.Fs(), Ss.Call, z => Ss.Call.apply{t, f, p, z}, Fr.On(ks, Nil{}), ks, Fr.on.nil(ks))
    case Ss.Call.call{+t, +q, +f, +x, +ks}:
      Equal.cong(Fr.Fs(), Ss.Call, z => Ss.Call.call{t, q, f, x, z}, Fr.On(ks, Nil{}), ks, Fr.on.nil(ks))

# c on the frames gs is c without its frames, on all of them
def bare.on(+c: Ss.Call, +gs: Fr.Fs()) -> {L.Call.over(L.Call.bare(c), Fr.On(L.Call.frames(c), gs)) == L.Call.over(c, gs) : Ss.Call}:
  %over.bare(c) : {L.Call.over(L.Call.bare(c), Fr.On(L.Call.frames(c), gs)) == L.Call.over(_, gs) : Ss.Call}
  Equal.sym(Ss.Call, L.Call.over(L.Call.over(L.Call.bare(c), L.Call.frames(c)), gs), L.Call.over(L.Call.bare(c), Fr.On(L.Call.frames(c), gs)), over.over(L.Call.bare(c), L.Call.frames(c), gs))

# a value that goes to frames
def give.step(+bs: Bls(), +v: Fl.Val, fs: Fr.Fs()) -> {Ss.Call.step(bs, Ss.Give.call(v, fs)) == Fl.Step.ret(bs, v, fs) : Fl.Step}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

def beside.on(r: Nc.Beside, +fs: Fr.Fs(), +gs: Fr.Fs()) -> {Fr.On(Nc.Beside.frames(r, fs), gs) == Nc.Beside.frames(r, Fr.On(fs, gs)) : Fr.Fs()}:
  match r:
    case Nc.Beside{_, _, _, +g, _, +js}:
      Equal.cong(Fr.Fs(), Fr.Fs(), z => Con{g, z}, Fr.On(Fr.On(js, fs), gs), Fr.On(js, Fr.On(fs, gs)), Fr.on.on(js, fs, gs))

def give.on(+v: Fl.Val, fs: Fr.Fs(), +gs: Fr.Fs()) -> {L.Call.over(Ss.Give.call(v, fs), gs) == Ss.Give.call(v, Fr.On(fs, gs)) : Ss.Call}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

# both have frames, or none has
def Like(gs: Fr.Fs(), fs: Fr.Fs()) -> Data:
  {L.Frames.is_none(gs) == L.Frames.is_none(fs) : Bool}

def like.on(js: Fr.Fs(), -gs: Fr.Fs(), -fs: Fr.Fs(), h: Like(gs, fs)) -> Like(Fr.On(js, gs), Fr.On(js, fs)):
  match js:
    case Nil{}:
      h
    case Con{_, _}:
      {==}

def like.beside(b: Nc.Beside, -js: Fr.Fs(), -f: Fl.Frame, -fs: Fr.Fs()) -> Like(Con{f, fs}, Nc.Beside.frames(b, js)):
  match b:
    case Nc.Beside{_, _, _, _, _, _}:
      {==}

# Runs
# ----

def Reaches(+bs: Bls(), +s: Fl.Step, +t: Fl.Step) -> Type:
  Sigma<Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step}>

def reaches.from(+bs: Bls(), +s: Fl.Step, +u: Fl.Step, +t: Fl.Step, e: {s == u : Fl.Step}, h: Reaches(bs, u, t)) -> Reaches(bs, s, t):
  %Equal.sym(Fl.Step, s, u, e) : Reaches(bs, _, t)
  h

def reaches.to(+bs: Bls(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, e: {t == u : Fl.Step}, h: Reaches(bs, s, t)) -> Reaches(bs, s, u):
  %e : Reaches(bs, s, _)
  h

def run.zero(-bs: Bls(), t: Fl.Step) -> {Fl.State.run(0n, bs, t) == t : Fl.Step}:
  match t:
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def reaches.refl(+bs: Bls(), +s: Fl.Step) -> Reaches(bs, s, s):
  (0n, run.zero(bs, s))

# a run that ended, ended
def end.not_next(s: Fl.Step, h: {L.Step.is_end(s) == True{} : Bool}) -> {Rf.is_next(s) == False{} : Bool}:
  match s:
    case Fl.Step.next{_}:
      K.ff({Rf.is_next(s) == False{} : Bool}, h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def next.same(s: Fl.Step) -> {L.Step.is_next(s) == Rf.is_next(s) : Bool}:
  match s:
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

# it is not wrong
def end.no_wrong(-G: Type, +bs: Bls(), +s: Fl.Step, +n: Nat, +h: {L.Step.is_end(Fl.State.run(n, bs, s)) == True{} : Bool}, w: Reaches(bs, s, Fl.Step.wrong{})) -> G:
  (+m, +e) = w
  +q = {Rf.run.same(m, n, bs, s, (%Equal.sym(Fl.Step, Fl.State.run(m, bs, s), Fl.Step.wrong{}, e) : {Rf.is_next(_) == False{} : Bool}; {==}), end.not_next(Fl.State.run(n, bs, s), h)) : {Fl.State.run(m, bs, s) == Fl.State.run(n, bs, s) : Fl.Step}}
  K.ff(G, (%e : {L.Step.is_end(_) == True{} : Bool}; %Equal.sym(Fl.Step, Fl.State.run(m, bs, s), Fl.State.run(n, bs, s), q) : {L.Step.is_end(_) == True{} : Bool}; h))

# a frame that takes no value
def Bad(+bs: Bls()) -> Type:
  Sigma<Fl.Frame, f => (@+z: Fl.Val -> @+fs: Fr.Fs() -> {Fl.Step.ret(bs, z, Con{f, fs}) == Fl.Step.wrong{} : Fl.Step})>

def Zero() -> Nt.Fn:
  Nt.Fn.rt{0n}

def Enters(+b: Maybe<&2, Fl.Block>) -> Type:
  Sigma<Fl.Val, vs => (@+z: Fl.Val -> @+fs: Fr.Fs() -> {Fl.Step.enter(b, Fl.Way.frame{}, Fl.Val.con{z, vs}, fs) == Fl.Step.wrong{} : Fl.Step})>

def start.not(+a: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: Fr.Fs()) -> {Fl.Step.start(a && False{}, c, vs, fs) == Fl.Step.wrong{} : Fl.Step}:
  %Equal.sym(Bool, a && False{}, False{}, K.and.f(a)) : {Fl.Step.start(_, c, vs, fs) == Fl.Step.wrong{} : Fl.Step}
  {==}

def bad.enter(b: Maybe<&2, Fl.Block>) -> Enters(b):
  match b:
    case None{}:
      (Fl.Val.nil{}, +z => +fs => {==})
    case Some{Fl.Block{_, +w, 0n, +c}}:
      (Fl.Val.nil{}, +z => +fs => start.not(Fl.Way.is_eq(w, Fl.Way.frame{}), c, Fl.Val.con{z, Fl.Val.nil{}}, fs))
    case Some{Fl.Block{_, +w, 1n, +c}}:
      (Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, +z => +fs => start.not(Fl.Way.is_eq(w, Fl.Way.frame{}), c, Fl.Val.con{z, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}}, fs))
    case Some{Fl.Block{_, +w, 2n+(+n), +c}}:
      (Fl.Val.nil{}, +z => +fs => start.not(Fl.Way.is_eq(w, Fl.Way.frame{}), c, Fl.Val.con{z, Fl.Val.nil{}}, fs))

def bad.of(+bs: Bls(), h: Enters(Fl.Block.find(bs, Zero()))) -> Bad(bs):
  (+vs, g) = h
  (Fl.Frame{Zero(), vs}, +z => +fs => g(z, fs))

def bad(+bs: Bls()) -> Bad(bs):
  bad.of(bs, bad.enter(Fl.Block.find(bs, Zero())))
