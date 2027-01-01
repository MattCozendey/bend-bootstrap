# lanes: the call beside, for the helper and for the owner
# ========================================================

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
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_mem.bend as M
import ./run_flow.bend as Rf
import ./sim_spec.bend as Ss
import ./lanes_spec.bend as L
import ./lanes_calls.bend as C
import ./lanes_frames.bend as Fr

def next.wrong(-G: Type, +bs: C.Bls(), +fs: Fr.Fs(), +s: Fl.Step, w: Nc.Stage.holds(Nc.Stage.more{}, bs, fs, s), h: {s == Fl.Step.wrong{} : Fl.Step}) -> G:
  (+c, (+e, (+js, q))) = w
  K.ft(G, Equal.cong(Fl.Step, Bool, z => Rf.is_next(z), Fl.Step.next{Fl.State{c, e, List.append(&2, Fl.Frame, js, fs)}}, Fl.Step.wrong{},
    Equal.trans(Fl.Step, Fl.Step.next{Fl.State{c, e, List.append(&2, Fl.Frame, js, fs)}}, s, Fl.Step.wrong{}, Equal.sym(Fl.Step, s, Fl.Step.next{Fl.State{c, e, List.append(&2, Fl.Frame, js, fs)}}, q), h)))

# s and t are the start of B with other values in the holes: what is wrong from s is wrong from t
def wrong.both(st: Nc.Stage, +m: Nat, +n: Nat, +bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, +fs: Fr.Fs(), a: A.T(Nc.Stage.is_after(st, m, n)),
  hs: Nc.Stage.holds(st, bs, fs, Fl.State.run(m, bs, s)), ht: Nc.Stage.holds(st, bs, fs, Fl.State.run(m, bs, t)),
  h: {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}) -> {Fl.State.run(n, bs, t) == Fl.Step.wrong{} : Fl.Step}:
  match st:
    case Nc.Stage.more{}:
      next.wrong({Fl.State.run(n, bs, t) == Fl.Step.wrong{} : Fl.Step}, bs, fs, Fl.State.run(m, bs, s), hs,
        (%Equal.sym(Nat, m, n, K.eq.nat(m, n, a)) : {Fl.State.run(_, bs, s) == Fl.Step.wrong{} : Fl.Step}; h))
    case Nc.Stage.back{+z}:
      Cc.run.met(m, n, bs, s, t, Fl.Step.wrong{}, a, Cc.meets(Fl.State.run(m, bs, s), Fl.State.run(m, bs, t), Fl.Step.ret(bs, z, fs), hs, ht), h)
    case Nc.Stage.stuck{}:
      Cc.run.met(m, n, bs, s, t, Fl.Step.wrong{}, a, Cc.meets(Fl.State.run(m, bs, s), Fl.State.run(m, bs, t), Fl.Step.stuck{}, hs, ht), h)
    case Nc.Stage.wrong{}:
      Cc.run.met(m, n, bs, s, t, Fl.Step.wrong{}, a, Cc.meets(Fl.State.run(m, bs, s), Fl.State.run(m, bs, t), Fl.Step.wrong{}, hs, ht), h)

def call.wrong(+n: Nat, +bs: C.Bls(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +fs: Fr.Fs(), +q: Ac.Sees(c, hs), s: A.Same(hs, e, u),
  h: {Fl.State.run(n, bs, Wa.St(c, e, Con{g, fs})) == Fl.Step.wrong{} : Fl.Step}) -> {Fl.State.run(n, bs, Wa.St(c, u, Con{g, fs})) == Fl.Step.wrong{} : Fl.Step}:
  wrong.both(Cc.stage.of(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q)), Cc.stage.steps(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q)), n, bs, Wa.St(c, e, Con{g, fs}), Wa.St(c, u, Con{g, fs}), Con{g, fs},
    Cc.stage.after(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q)), Cc.stage.at(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q), e, A.same.refl(hs, e), g, fs), Cc.stage.at(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q), u, s, g, fs), h)

# the call b is wrong, whatever waits below
def Beside.is_wrong(+bs: C.Bls(), +b: Nc.Beside) -> Type:
  @+f: Fl.Frame -> @+fs: Fr.Fs() -> C.Reaches(bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs}), Fl.Step.wrong{})

def Beside.start_of(+r: Nc.Beside, +fs: Fr.Fs()) -> Fl.Step:
  Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs))

def wrong.step(+bs: C.Bls(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +fs: Fr.Fs(), +q: Ac.Sees(c, hs), s: A.Same(hs, e, u),
  h: C.Reaches(bs, Wa.St(c, e, Con{g, fs}), Fl.Step.wrong{})) -> C.Reaches(bs, Wa.St(c, u, Con{g, fs}), Fl.Step.wrong{}):
  (+n, r) = h
  (n, call.wrong(n, bs, c, e, u, hs, g, fs, q, s, r))

# then so is r, which is b with other values in the holes
def wrong.like(+bs: C.Bls(), b: Nc.Beside, r: Nc.Beside, +fs: Fr.Fs(), +q: Cc.Free(b), l: Nc.Beside.is_like(b, r), w: Beside.is_wrong(bs, b)) -> C.Reaches(bs, Beside.start_of(r, fs), Fl.Step.wrong{}):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, +js2}:
      (+cd, (_, (_, (_, (s, _))))) = l
      %cd : C.Reaches(bs, Wa.St(_, u, Con{Fl.Frame{h, ws}, Fr.On(js2, fs)}), Fl.Step.wrong{})
      wrong.step(bs, c, e, u, hs, Fl.Frame{h, ws}, Fr.On(js2, fs), q, A.same.of(hs, e, u, s), w(Fl.Frame{h, ws}, Fr.On(js2, fs)))

# What the helper did
# -------------------

def Goes(+bs: C.Bls(), +c: Ss.Call, +d: Ss.Call, +base: Fr.Fs()) -> Type:
  @+gs: Fr.Fs() -> C.Like(gs, base) -> C.Reaches(bs, Ss.Call.step(bs, L.Call.over(c, gs)), Ss.Call.step(bs, L.Call.over(d, gs)))

def Breaks(+bs: C.Bls(), +c: Ss.Call, +base: Fr.Fs()) -> Type:
  @+gs: Fr.Fs() -> C.Like(gs, base) -> C.Reaches(bs, Ss.Call.step(bs, L.Call.over(c, gs)), Fl.Step.wrong{})

def Kept(+bs: C.Bls(), +c: Ss.Call, +d: Ss.Call, +base: Fr.Fs()) -> Type:
  Either<Breaks(bs, c, base), Goes(bs, c, d, base)>

def makes.first(+bs: C.Bls(), +b: Nc.Beside, +d: Ss.Call, m: L.Makes(bs, b, d), +f: Fl.Frame, +fs: Fr.Fs()) ->
  C.Reaches(bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs}), Ss.Call.step(bs, L.Call.over(d, Con{f, fs}))):
  (+n, (_, g)) = m
  (1n+n, g(f, fs))

# its value is the one of b
def helped.gives(+bs: C.Bls(), +b: Nc.Beside, +d: Ss.Call, +y: Fl.Val, +js: Fr.Fs(), m: L.Makes(bs, b, d), h: Goes(bs, d, Ss.Call.done{y}, Nc.Beside.frames(b, js))) -> Nc.Beside.gives(bs, b, y):
  +f => +fs => Cc.chain(bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs}), Ss.Call.step(bs, L.Call.over(d, Con{f, fs})), Fl.Step.ret(bs, y, Con{f, fs}), makes.first(bs, b, d, m, f, fs),
    C.reaches.to(bs, Ss.Call.step(bs, L.Call.over(d, Con{f, fs})), Ss.Call.step(bs, Ss.Give.call(y, Con{f, fs})), Fl.Step.ret(bs, y, Con{f, fs}), C.give.step(bs, y, Con{f, fs}), h(Con{f, fs}, C.like.beside(b, js, f, fs))))

def helped.wrong(+bs: C.Bls(), +b: Nc.Beside, +d: Ss.Call, +js: Fr.Fs(), m: L.Makes(bs, b, d), h: Breaks(bs, d, Nc.Beside.frames(b, js))) -> Beside.is_wrong(bs, b):
  +f => +fs => Cc.chain(bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs}), Ss.Call.step(bs, L.Call.over(d, Con{f, fs})), Fl.Step.wrong{}, makes.first(bs, b, d, m, f, fs), h(Con{f, fs}, C.like.beside(b, js, f, fs)))

# What the owner has of it
# ------------------------

# from the value x of the frame on, the owner's run comes to r and to the value y of r; or it is wrong
def Owned(+bs: C.Bls(), +fr: Fl.Frame, +x: Fl.Val, +r: Nc.Beside, +y: Fl.Val) -> Type:
  Either<(@+fs: Fr.Fs() -> C.Reaches(bs, Fl.Step.ret(bs, x, Con{fr, fs}), Fl.Step.wrong{})),
    (@+fs: Fr.Fs() -> (C.Reaches(bs, Fl.Step.ret(bs, x, Con{fr, fs}), Beside.start_of(r, fs)) & C.Reaches(bs, Beside.start_of(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)))))>

def same.found(-m: Maybe<&2, Nc.Beside>, +r: Nc.Beside, +z: Nc.Beside, e: {m == Some{r} : Maybe<&2, Nc.Beside>}, g: {m == Some{z} : Maybe<&2, Nc.Beside>}) -> {z == r : Nc.Beside}:
  K.some.inj(Nc.Beside, z, r, Equal.trans(Maybe<&2, Nc.Beside>, Some{z}, m, Some{r}, Equal.sym(Maybe<&2, Nc.Beside>, m, Some{z}, g), e))

def owned.wrong(+bs: C.Bls(), +hs: Nc.Holes(), +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, +r: Nc.Beside, +y: Fl.Val, w: Nc.Frame.is_wrong(bs, hs, Fl.Frame{f, ws}, x)) -> Owned(bs, Fl.Frame{f, ws}, x, r, y):
  (_, g) = w
  Inl{g}

def value.like(+bs: C.Bls(), b: Nc.Beside, r: Nc.Beside, +y: Fl.Val, +fs: Fr.Fs(), +q: Cc.Free(b), l: Nc.Beside.is_like(b, r), w: Nc.Beside.gives(bs, b, y)) ->
  C.Reaches(bs, Beside.start_of(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs))):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, +js2}:
      (+cd, (_, (_, (_, (s, _))))) = l
      %cd : C.Reaches(bs, Wa.St(_, u, Con{Fl.Frame{h, ws}, Fr.On(js2, fs)}), Fl.Step.ret(bs, y, Con{Fl.Frame{h, ws}, Fr.On(js2, fs)}))
      Cc.gives.back(bs, c, e, u, hs, y, Fl.Frame{h, ws}, Fr.On(js2, fs), q, A.same.of(hs, e, u, s), w(Fl.Frame{h, ws}, Fr.On(js2, fs)))

def Needed(+bs: C.Bls(), +fr: Fl.Frame, +x: Fl.Val, +b: Nc.Beside, +z: Nc.Beside, +fs: Fr.Fs()) -> Type:
  C.Reaches(bs, Fl.Step.ret(bs, x, Con{fr, fs}), Beside.start_of(z, fs)) &
    (@+y: Fl.Val -> Nc.Beside.gives(bs, b, y) -> C.Reaches(bs, Fl.Step.ret(bs, x, Con{fr, fs}), Fl.Step.ret(bs, y, Nc.Beside.frames(z, fs))))

def owned.break(+bs: C.Bls(), +fr: Fl.Frame, +x: Fl.Val, +b: Nc.Beside, +z: Nc.Beside, +d: Ss.Call, +js: Fr.Fs(), +q: Cc.Free(b), l: Nc.Beside.is_like(b, z), m: L.Makes(bs, b, d),
  w: Breaks(bs, d, Nc.Beside.frames(b, js)), +fs: Fr.Fs(), need: Needed(bs, fr, x, b, z, fs)) -> C.Reaches(bs, Fl.Step.ret(bs, x, Con{fr, fs}), Fl.Step.wrong{}):
  (s, _) = need
  Cc.chain(bs, Fl.Step.ret(bs, x, Con{fr, fs}), Beside.start_of(z, fs), Fl.Step.wrong{}, s, wrong.like(bs, b, z, fs, q, l, helped.wrong(bs, b, d, js, m, w)))

def owned.value(+bs: C.Bls(), +fr: Fl.Frame, +x: Fl.Val, +b: Nc.Beside, +z: Nc.Beside, +y: Fl.Val, +d: Ss.Call, +js: Fr.Fs(), +q: Cc.Free(b), l: Nc.Beside.is_like(b, z), m: L.Makes(bs, b, d),
  g: Goes(bs, d, Ss.Call.done{y}, Nc.Beside.frames(b, js)), +fs: Fr.Fs(), need: Needed(bs, fr, x, b, z, fs)) ->
  C.Reaches(bs, Fl.Step.ret(bs, x, Con{fr, fs}), Beside.start_of(z, fs)) & C.Reaches(bs, Beside.start_of(z, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(z, fs))):
  (s, _) = need
  (s, value.like(bs, b, z, y, fs, q, l, helped.gives(bs, b, d, y, js, m, g)))

def owned.with(+bs: C.Bls(), +fr: Fl.Frame, +x: Fl.Val, +b: Nc.Beside, +z: Nc.Beside, +d: Ss.Call, +y: Fl.Val, +js: Fr.Fs(), +q: Cc.Free(b), m: L.Makes(bs, b, d),
  h: Kept(bs, d, Ss.Call.done{y}, Nc.Beside.frames(b, js)), l: Nc.Beside.is_like(b, z), need: Nc.Beside.is_needed(bs, b, z, fr, x)) -> Owned(bs, fr, x, z, y):
  match h:
    case Inl{w}:
      Inl{+fs => owned.break(bs, fr, x, b, z, d, js, q, l, m, w, fs, need(fs))}
    case Inr{g}:
      Inr{+fs => owned.value(bs, fr, x, b, z, y, d, js, q, l, m, g, fs, need(fs))}

def owned.comes(+k: Nat, +bs: C.Bls(), +hs: Nc.Holes(), +fr: Fl.Frame, +x: Fl.Val, +b: Nc.Beside, +r: Nc.Beside, +d: Ss.Call, +y: Fl.Val, +js: Fr.Fs(), +q: Cc.Free(b),
  own: {Nc.Frame.beside(k, bs, hs, fr, x) == Some{r} : Maybe<&2, Nc.Beside>}, m: L.Makes(bs, b, d), h: Kept(bs, d, Ss.Call.done{y}, Nc.Beside.frames(b, js)),
  c: Nc.Beside.comes(k, bs, hs, b, fr, x)) -> Owned(bs, fr, x, r, y):
  (+z, (at, (l, need))) = c
  %same.found(Nc.Frame.beside(k, bs, hs, fr, x), r, z, own, at) : Owned(bs, fr, x, _, y)
  owned.with(bs, fr, x, b, z, d, y, js, q, m, h, l, need)

def owned.or(+k: Nat, +bs: C.Bls(), +hs: Nc.Holes(), +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, +b: Nc.Beside, +r: Nc.Beside, +d: Ss.Call, +y: Fl.Val, +js: Fr.Fs(), +q: Cc.Free(b),
  own: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, ws}, x) == Some{r} : Maybe<&2, Nc.Beside>}, m: L.Makes(bs, b, d), h: Kept(bs, d, Ss.Call.done{y}, Nc.Beside.frames(b, js)),
  o: Cc.Ends(k, bs, hs, b, f, ws, x)) -> Owned(bs, Fl.Frame{f, ws}, x, r, y):
  match o:
    case Inl{w}:
      owned.wrong(bs, hs, f, ws, x, r, y, w)
    case Inr{c}:
      owned.comes(k, bs, hs, Fl.Frame{f, ws}, x, b, r, d, y, js, q, own, m, h, c)

def needs.ends(-I: Type, +k: Nat, +bs: C.Bls(), +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, +ws: Fl.Val, +x: Fl.Val, like: Nc.Alike(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}),
  w: I & (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}) -> Cc.Ends(k, bs, hs, b, f, ws, x))) -> Cc.Ends(k, bs, hs, b, f, ws, x):
  (_, g) = w
  g(ws, x, like)

# the law of the fork, for what a trace says of a call that ran apart
def owned(+k: Nat, +bs: C.Bls(), +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +ws: Fl.Val, +x: Fl.Val, +b: Nc.Beside, +r: Nc.Beside, +d: Ss.Call, +y: Fl.Val, +js: Fr.Fs(),
  like: Nc.Alike(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}), +found: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : Maybe<&2, Nc.Beside>},
  own: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, ws}, x) == Some{r} : Maybe<&2, Nc.Beside>}, m: L.Makes(bs, b, d), h: Kept(bs, d, Ss.Call.done{y}, Nc.Beside.frames(b, js))) -> Owned(bs, Fl.Frame{f, ws}, x, r, y):
  owned.or(k, bs, hs, f, ws, x, b, r, d, y, js, Cc.find.free(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, Nil{}}), hs, b, found), own, m, h,
    needs.ends(Nc.Beside.is_one(bs, b), k, bs, hs, f, vs, Fl.Val.opq{}, b, ws, x, like, Cc.found.needs(bs, k, hs, f, vs, Fl.Val.opq{}, b, found)))

# The owner in the call beside
# ----------------------------

# a run that ended does not go on later
def halted(-G: Type, +m: Nat, +n: Nat, +bs: C.Bls(), +fs: Fr.Fs(), +s: Fl.Step, +le: A.T(Nat.is_le(m, n)), +h: {Rf.is_next(Fl.State.run(m, bs, s)) == False{} : Bool},
  w: Nc.Stage.holds(Nc.Stage.more{}, bs, fs, Fl.State.run(n, bs, s))) -> G:
  (+c, (+e, (+js, +q))) = w
  +stay = {Rf.run.stays(m, Nat.sub(n, m), bs, s, h) : {Fl.State.run(Nat.add(m, Nat.sub(n, m)), bs, s) == Fl.State.run(m, bs, s) : Fl.Step}}
  +same = {(%K.le.sub(m, n, le) : {Fl.State.run(_, bs, s) == Fl.State.run(m, bs, s) : Fl.Step}; stay) : {Fl.State.run(n, bs, s) == Fl.State.run(m, bs, s) : Fl.Step}}
  Rf.no.next(G, Fl.State.run(m, bs, s), Fl.State{c, e, List.append(&2, Fl.Frame, js, fs)}, h, Equal.trans(Fl.Step, Fl.State.run(m, bs, s), Fl.State.run(n, bs, s), Fl.Step.next{Fl.State{c, e, List.append(&2, Fl.Frame, js, fs)}},
    Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(m, bs, s), same), q))

def not.next(-s: Fl.Step, +t: Fl.Step, e: {s == t : Fl.Step}, h: {Rf.is_next(t) == False{} : Bool}) -> {Rf.is_next(s) == False{} : Bool}:
  %Equal.sym(Fl.Step, s, t, e) : {Rf.is_next(_) == False{} : Bool}
  h

# s: the call beside on its real frames; t: on a frame that takes no value. A call that gave its value within k steps is
# not at work after n steps, when n is not less
def early(st: Nc.Stage, -G: Type, +m: Nat, +k: Nat, +n: Nat, +bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, +y: Fl.Val, +g: Fl.Frame, +fs: Fr.Fs(), +bad: Fl.Frame,
  no: @+z: Fl.Val -> @+gs: Fr.Fs() -> {Fl.Step.ret(bs, z, Con{bad, gs}) == Fl.Step.wrong{} : Fl.Step}, +a: A.T(Nc.Stage.is_after(st, m, k)), +le: A.T(Nat.is_le(k, n)),
  hs: Nc.Stage.holds(st, bs, Con{g, fs}, Fl.State.run(m, bs, s)), ht: Nc.Stage.holds(st, bs, [bad], Fl.State.run(m, bs, t)),
  h: {Fl.State.run(k, bs, s) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}, w: Nc.Stage.holds(Nc.Stage.more{}, bs, [bad], Fl.State.run(n, bs, t))) -> G:
  match st:
    case Nc.Stage.more{}:
      Cc.more.not(G, bs, Fl.State.run(m, bs, s), y, g, fs, hs, (%Equal.sym(Nat, m, k, K.eq.nat(m, k, a)) : {Fl.State.run(_, bs, s) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}; h))
    case Nc.Stage.back{+z}:
      halted(G, m, n, bs, [bad], t, K.le.trans(m, k, n, a, le), not.next(Fl.State.run(m, bs, t), Fl.Step.wrong{}, Equal.trans(Fl.Step, Fl.State.run(m, bs, t), Fl.Step.ret(bs, z, [bad]), Fl.Step.wrong{}, ht, no(z, Nil{})), {==}), w)
    case Nc.Stage.stuck{}:
      halted(G, m, n, bs, [bad], t, K.le.trans(m, k, n, a, le), not.next(Fl.State.run(m, bs, t), Fl.Step.stuck{}, ht, {==}), w)
    case Nc.Stage.wrong{}:
      halted(G, m, n, bs, [bad], t, K.le.trans(m, k, n, a, le), not.next(Fl.State.run(m, bs, t), Fl.Step.wrong{}, ht, {==}), w)

# from the state after n steps, the one after k steps is k - n steps away
def split(+k: Nat, +n: Nat, +bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, le: A.T(Nat.is_le(n, k)), et: {Fl.State.run(n, bs, s) == t : Fl.Step}, eu: {Fl.State.run(k, bs, s) == u : Fl.Step}) -> C.Reaches(bs, t, u):
  (Nat.sub(k, n), (%et : {Fl.State.run(Nat.sub(k, n), bs, _) == u : Fl.Step}; %Rf.run.add(n, Nat.sub(k, n), bs, s) : {_ == u : Fl.Step};
    %Equal.sym(Nat, Nat.add(n, Nat.sub(k, n)), k, K.le.sub(n, k, le)) : {Fl.State.run(_, bs, s) == u : Fl.Step}; eu))

def ahead.or(+k: Nat, +n: Nat, +bs: C.Bls(), +c: Fl.Code, +u: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +fs: Fr.Fs(), +y: Fl.Val, +t: Fl.Step, +q: Ac.Sees(c, hs), +bad: Fl.Frame,
  no: @+z: Fl.Val -> @+gs: Fr.Fs() -> {Fl.Step.ret(bs, z, Con{bad, gs}) == Fl.Step.wrong{} : Fl.Step}, w: Nc.Stage.holds(Nc.Stage.more{}, bs, [bad], Fl.State.run(n, bs, Wa.St(c, u, [bad]))),
  et: {Fl.State.run(1n+n, bs, Wa.St(c, u, Con{g, fs})) == t : Fl.Step}, +ey: {Fl.State.run(k, bs, Wa.St(c, u, Con{g, fs})) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step},
  o: Gc.Alt(Gc.Le(1n+n, k), Gc.Le(1n+k, 1n+n))) -> C.Reaches(bs, t, Fl.Step.ret(bs, y, Con{g, fs})):
  match o:
    case Inl{+le}:
      split(k, 1n+n, bs, Wa.St(c, u, Con{g, fs}), t, Fl.Step.ret(bs, y, Con{g, fs}), le, et, ey)
    case Inr{+le}:
      early(Cc.stage.of(bs, k, c, u, hs, Nil{}, On.one(bs, k, c, u, hs, Nil{}, q)), C.Reaches(bs, t, Fl.Step.ret(bs, y, Con{g, fs})), Cc.stage.steps(bs, k, c, u, hs, Nil{}, On.one(bs, k, c, u, hs, Nil{}, q)), k, n, bs, Wa.St(c, u, Con{g, fs}), Wa.St(c, u, [bad]), y, g, fs, bad, no,
        Cc.stage.after(bs, k, c, u, hs, Nil{}, On.one(bs, k, c, u, hs, Nil{}, q)), le, Cc.stage.at(bs, k, c, u, hs, Nil{}, On.one(bs, k, c, u, hs, Nil{}, q), u, A.same.refl(hs, u), g, fs), Cc.stage.at(bs, k, c, u, hs, Nil{}, On.one(bs, k, c, u, hs, Nil{}, q), u, A.same.refl(hs, u), bad, Nil{}), ey, w)

def More(+bs: C.Bls(), +s: Fl.Step, +n: Nat, +fs: Fr.Fs()) -> Type:
  Nc.Stage.holds(Nc.Stage.more{}, bs, fs, Fl.State.run(n, bs, s))

def Onto(+bs: C.Bls(), +s: Fl.Step, +n: Nat, +e: Ss.Call, +fs: Fr.Fs()) -> Type:
  {Fl.State.run(1n+n, bs, s) == Ss.Call.step(bs, L.Call.over(e, fs)) : Fl.Step}

def ahead.of(+bs: C.Bls(), +c: Fl.Code, +u: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +fs: Fr.Fs(), +e: Ss.Call, +y: Fl.Val, +q: Ac.Sees(c, hs), b: C.Bad(bs), +n: Nat,
  w: @+f: Fl.Frame -> @+gs: Fr.Fs() -> More(bs, Wa.St(c, u, Con{f, gs}), n, Con{f, gs}), o: @+f: Fl.Frame -> @+gs: Fr.Fs() -> Onto(bs, Wa.St(c, u, Con{f, gs}), n, e, Con{f, gs}),
  h: C.Reaches(bs, Wa.St(c, u, Con{g, fs}), Fl.Step.ret(bs, y, Con{g, fs}))) -> C.Reaches(bs, Ss.Call.step(bs, L.Call.over(e, Con{g, fs})), Fl.Step.ret(bs, y, Con{g, fs})):
  (+bad, no) = b
  (+k, +ey) = h
  ahead.or(k, n, bs, c, u, hs, g, fs, y, Ss.Call.step(bs, L.Call.over(e, Con{g, fs})), q, bad, no,
    w(bad, Nil{}), o(g, fs), ey, M.le.or(1n+n, k))

# the owner at the call e of r comes to the value of r
def ahead(+bs: C.Bls(), r: Nc.Beside, +e: Ss.Call, +y: Fl.Val, +fs: Fr.Fs(), +q: Cc.Free(r), m: L.Makes(bs, r, e), h: C.Reaches(bs, Beside.start_of(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)))) ->
  C.Reaches(bs, Ss.Call.step(bs, L.Call.over(e, Nc.Beside.frames(r, fs))), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs))):
  match r:
    case Nc.Beside{+c, +u, +hs, +g, +gs, +js}:
      (+n, (w, o)) = m
      ahead.of(bs, c, u, hs, g, Fr.On(js, fs), e, y, q, C.bad(bs), n, w, o, h)
