# How many steps a call has left
# ==============================
#
# Left(bs, gs, s, k): the run from the step s stays above the frames gs for k steps, and then it has given them a value. FACT move: after n steps that stay above gs, so many fewer are left. FACT inner: a frame f above gs gets its value
# first, and then fewer steps are left. FACT cut: a run on some frames goes the same with gs below, and stays above gs.
#
# Starts(bs, gs): the block of the first frame is there, and starts with a value for each of its levels. Without this a value for gs could be stuck. With no frames in gs the value is that of the program.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ./below.bend as Bl
import ./over_run.bend as Ov
import ./ends_above.bend as Ea

def Bs() -> Data:
  Ov.Bs()

def Fs() -> Data:
  Ov.Fs()

def On(+js: Fs(), +gs: Fs()) -> Fs():
  List.append(&2, Fl.Frame, js, gs)

def No() -> Data:
  {False{} == True{} : Bool}

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Len(+fs: Fs()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# the state with gs below
def Low(t: Fl.State, +gs: Fs()) -> Fl.State:
  match t:
    case Fl.State{c, e, js}:
      Fl.State{c, e, On(js, gs)}

# the state is above gs
def Up(s: Fl.State, +gs: Fs()) -> Data:
  Sigma<&2, &2, Fs(), us => {Ea.Fr(s) == On(us, gs) : Fs()}>

# the step s is a state above gs, and then more holds
def Next(s: Fl.Step, +gs: Fs(), -f: Fl.State -> Data) -> Data:
  match s:
    case Fl.Step.next{+t}:
      K.P2(Up(t, gs), f(t))
    case _:
      No()

def Left(+bs: Bs(), +gs: Fs(), +s: Fl.Step, k: Nat) -> Data:
  match k:
    case 0n:
      Sigma<&2, &2, Fl.Val, y => {s == Fl.Step.ret(bs, y, gs) : Fl.Step}>
    case 1n+(+m):
      Next(s, gs, t => Left(bs, gs, Fl.State.step(bs, t), m))

# the first i steps from s end above gs, and so does s
def Stays(+bs: Bs(), +gs: Fs(), +s: Fl.Step, i: Nat) -> Data:
  match i:
    case 0n:
      Unit
    case 1n+(+m):
      Next(s, gs, t => Stays(bs, gs, Fl.State.step(bs, t), m))

def Starts(+bs: Bs(), gs: Fs()) -> Data:
  match gs:
    case Con{Fl.Frame{+g, +vs}, _}:
      Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, Fl.Way, w => Sigma<&2, &2, Nat, n => Sigma<&2, &2, Fl.Code, c =>
        K.P2({Fl.Block.find(bs, g) == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}, {Bool.and(Fl.Way.is_eq(w, Fl.Way.frame{}), Nat.is_eq(n, 1n+Fl.Val.length(vs))) == True{} : Bool})>>>>
    case Nil{}:
      Unit

# Lengths
# -------

def len.on(js: Fs(), +gs: Fs()) -> {Len(On(js, gs)) == Nat.add(Len(js), Len(gs)) : Nat}:
  match js:
    case Nil{}:
      {==}
    case Con{_, +r}:
      Equal.cong(Nat, Nat, n => 1n+n, Len(On(r, gs)), Nat.add(Len(r), Len(gs)), len.on(r, gs))

def le.right(a: Nat, +b: Nat) -> Le(b, Nat.add(a, b)):
  match a:
    case 0n:
      K.le.refl(b)
    case 1n+(+p):
      K.le.succ(b, Nat.add(p, b), le.right(p, b))

def less.no(-G: Type, a: Nat, h: Le(1n+a, a)) -> G:
  match a:
    case 0n:
      K.ff(G, h)
    case 1n+(+p):
      less.no(G, p, h)

# frames that are longer than r are not r
def long.no(-G: Type, +us: Fs(), +hs: Fs(), +r: Fs(), e: {r == On(us, hs) : Fs()}, l: Le(1n+Len(r), Len(hs))) -> G:
  less.no(G, Len(r), K.le.trans(1n+Len(r), Len(hs), Len(r), l, (%Equal.sym(Fs(), r, On(us, hs), e) : Le(Len(hs), Len(_)); %Equal.sym(Nat, Len(On(us, hs)), Nat.add(Len(us), Len(hs)), len.on(us, hs)) : Le(Len(hs), _); le.right(Len(us), Len(hs)))))

# A value for gs
# --------------

# a value for gs starts the block of the first one, on the others
def Begun(+bs: Bs(), +y: Fl.Val, gs: Fs()) -> Data:
  match gs:
    case Con{+g, +rest}:
      Sigma<&2, &2, Fl.Code, c => Sigma<&2, &2, Fl.Val, e => {Fl.Step.ret(bs, y, Con{g, rest}) == Fl.Step.next{Fl.State{c, e, rest}} : Fl.Step}>>
    case Nil{}:
      No()

def start.of(ok: Bool, +c: Fl.Code, +e: Fl.Val, +fs: Fs(), h: {ok == True{} : Bool}) -> {Fl.Step.start(ok, c, e, fs) == Fl.Step.next{Fl.State{c, e, fs}} : Fl.Step}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K.ff({Fl.Step.start(False{}, c, e, fs) == Fl.Step.next{Fl.State{c, e, fs}} : Fl.Step}, h)

def begun(+bs: Bs(), +y: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +rest: Fs(), h: Starts(bs, Con{Fl.Frame{g, vs}, rest})) -> Begun(bs, y, Con{Fl.Frame{g, vs}, rest}):
  (+f, (+w, (+n, (+c, (e, o))))) = h
  (c, (Fl.Val.con{y, vs}, (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, g), Some{Fl.Block{f, w, n, c}}, e) : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{y, vs}, rest) == Fl.Step.next{Fl.State{c, Fl.Val.con{y, vs}, rest}} : Fl.Step};
    start.of(Bool.and(Fl.Way.is_eq(w, Fl.Way.frame{}), Nat.is_eq(n, 1n+Fl.Val.length(vs))), c, Fl.Val.con{y, vs}, rest, o))))

def Is.next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

def st(r: Fl.Step, z: Fl.State) -> Fl.State:
  match r:
    case Fl.Step.next{s}:
      s
    case _:
      z

def next.of(+s: Fl.State, +t: Fl.State, e: {Fl.Step.next{s} == Fl.Step.next{t} : Fl.Step}) -> {s == t : Fl.State}:
  Equal.cong(Fl.Step, Fl.State, r => st(r, s), Fl.Step.next{s}, Fl.Step.next{t}, e)

def not.begun(-G: Type, +bs: Bs(), +y: Fl.Val, +g: Fl.Frame, +rest: Fs(), +hs: Fs(), +t: Fl.State, b: Begun(bs, y, Con{g, rest}), l: Le(1n+Len(rest), Len(hs)), u: Up(t, hs), e: {Fl.Step.next{t} == Fl.Step.ret(bs, y, Con{g, rest}) : Fl.Step}) -> G:
  (+c, (+v, f)) = b
  (+us, i) = u
  long.no(G, us, hs, rest, (%next.of(t, Fl.State{c, v, rest}, Equal.trans(Fl.Step, Fl.Step.next{t}, Fl.Step.ret(bs, y, Con{g, rest}), Fl.Step.next{Fl.State{c, v, rest}}, e, f)) : {Ea.Fr(_) == On(us, hs) : Fs()}; i), l)

# a state above hs is no value for gs, when hs has as many frames as gs or more
def not.given(-G: Type, +bs: Bs(), +y: Fl.Val, gs: Fs(), +hs: Fs(), +t: Fl.State, h: Starts(bs, gs), +l: Le(Len(gs), Len(hs)), u: Up(t, hs), e: {Fl.Step.next{t} == Fl.Step.ret(bs, y, gs) : Fl.Step}) -> G:
  match gs:
    case Con{Fl.Frame{+g, +vs}, +rest}:
      not.begun(G, bs, y, Fl.Frame{g, vs}, rest, hs, t, begun(bs, y, g, vs, rest, h), l, u, e)
    case Nil{}:
      K.ft(G, Equal.cong(Fl.Step, Bool, z => Is.next(z), Fl.Step.next{t}, Fl.Step.done{y}, e))

# stuck or wrong
def Is.bad(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}:
      True{}
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

def other.begun(-G: Type, +bs: Bs(), +y: Fl.Val, +g: Fl.Frame, +rest: Fs(), +s: Fl.Step, n: {Is.bad(s) == True{} : Bool}, b: Begun(bs, y, Con{g, rest}), e: {s == Fl.Step.ret(bs, y, Con{g, rest}) : Fl.Step}) -> G:
  (+c, (+v, f)) = b
  K.ff(G, (%Equal.trans(Fl.Step, s, Fl.Step.ret(bs, y, Con{g, rest}), Fl.Step.next{Fl.State{c, v, rest}}, e, f) : {Is.bad(_) == True{} : Bool}; n))

# a step that is stuck or wrong is no value for gs
def other.given(-G: Type, +bs: Bs(), +y: Fl.Val, gs: Fs(), +s: Fl.Step, n: {Is.bad(s) == True{} : Bool}, h: Starts(bs, gs), e: {s == Fl.Step.ret(bs, y, gs) : Fl.Step}) -> G:
  match gs:
    case Con{Fl.Frame{+g, +vs}, +rest}:
      other.begun(G, bs, y, Fl.Frame{g, vs}, rest, s, n, begun(bs, y, g, vs, rest, h), e)
    case Nil{}:
      K.ff(G, (%e : {Is.bad(_) == True{} : Bool}; n))

# Fewer steps
# -----------

def Moved(+bs: Bs(), +gs: Fs(), +s: Fl.Step, +n: Nat, +k: Nat) -> Data:
  Sigma<&2, &2, Nat, i => K.P2({k == Nat.add(n, i) : Nat}, Left(bs, gs, Fl.State.run(n, bs, s), i))>

def moved.up(+bs: Bs(), +gs: Fs(), +t: Fl.State, +n: Nat, +k: Nat, h: Moved(bs, gs, Fl.State.step(bs, t), n, k)) -> Moved(bs, gs, Fl.Step.next{t}, 1n+n, 1n+k):
  (+i, (e, l)) = h
  (i, (Equal.cong(Nat, Nat, z => 1n+z, k, Nat.add(n, i), e), l))

# FACT: n steps above gs
def move(n: Nat, k: Nat, s: Fl.Step, +bs: Bs(), +gs: Fs(), +b: Starts(bs, gs), h: Left(bs, gs, s, k), u: Stays(bs, gs, s, n)) -> Moved(bs, gs, s, n, k):
  match n k s:
    case 0n +k0 +s0:
      (k0, ({==}, h))
    case 1n+(+m) 1n+(+j) Fl.Step.next{+t}:
      (_, l) = h
      (_, v) = u
      moved.up(bs, gs, t, m, j, move(m, j, Fl.State.step(bs, t), bs, gs, b, l, v))
    case 1n+(+m) 0n Fl.Step.next{+t}:
      (+y, e) = h
      (a, _) = u
      not.given(Moved(bs, gs, Fl.Step.next{t}, 1n+m, 0n), bs, y, gs, gs, t, b, K.le.refl(Len(gs)), a, e)
    case 1n+(+m) +k0 Fl.Step.done{+v}:
      K.ff(Moved(bs, gs, Fl.Step.done{v}, 1n+m, k0), u)
    case 1n+(+m) +k0 Fl.Step.stuck{}:
      K.ff(Moved(bs, gs, Fl.Step.stuck{}, 1n+m, k0), u)
    case 1n+(+m) +k0 Fl.Step.wrong{}:
      K.ff(Moved(bs, gs, Fl.Step.wrong{}, 1n+m, k0), u)

# A frame above gs
# ----------------

# x goes to hs after 1 + i steps, and then j are left for gs
def Inner(+bs: Bs(), +gs: Fs(), +hs: Fs(), +s: Fl.Step, +k: Nat, +i: Nat, +j: Nat, +x: Fl.Val) -> Data:
  K.P2({k == 1n+Nat.add(i, j) : Nat}, K.P2({Fl.State.run(1n+i, bs, s) == Fl.Step.ret(bs, x, hs) : Fl.Step}, K.P2(Left(bs, hs, s, 1n+i), Left(bs, gs, Fl.Step.ret(bs, x, hs), j))))

def Gets(+bs: Bs(), +gs: Fs(), +hs: Fs(), +s: Fl.Step, +k: Nat) -> Data:
  Sigma<&2, &2, Nat, i => Sigma<&2, &2, Nat, j => Sigma<&2, &2, Fl.Val, x => Inner(bs, gs, hs, s, k, i, j, x)>>>

def gets.up(+bs: Bs(), +gs: Fs(), +hs: Fs(), +t: Fl.State, +k: Nat, u: Up(t, hs), h: Gets(bs, gs, hs, Fl.State.step(bs, t), k)) -> Gets(bs, gs, hs, Fl.Step.next{t}, 1n+k):
  (+i, (+j, (+x, (e, (r, (l, m)))))) = h
  (1n+i, (j, (x, (Equal.cong(Nat, Nat, z => 1n+z, k, 1n+Nat.add(i, j), e), (r, ((u, l), m))))))

def gets.now(+bs: Bs(), +gs: Fs(), +hs: Fs(), +t: Fl.State, +k: Nat, +x: Fl.Val, u: Up(t, hs), +e: {Fl.State.step(bs, t) == Fl.Step.ret(bs, x, hs) : Fl.Step}, h: Left(bs, gs, Fl.State.step(bs, t), k)) -> Gets(bs, gs, hs, Fl.Step.next{t}, 1n+k):
  (0n, (k, (x, ({==}, (e, ((u, (x, e)), (%e : Left(bs, gs, _, k); h)))))))

def Below(+k: Nat, +bs: Bs(), +gs: Fs(), +hs: Fs()) -> Type:
  @+t: Fl.State -> Up(t, hs) -> Left(bs, gs, Fl.Step.next{t}, k) -> Gets(bs, gs, hs, Fl.Step.next{t}, k)

def other.left(-G: Type, k: Nat, +s: Fl.Step, +bs: Bs(), +gs: Fs(), n: {Is.bad(s) == True{} : Bool}, b: Starts(bs, gs), h: Left(bs, gs, s, k)) -> G:
  match k s:
    case 0n +s0:
      (+y, e) = h
      other.given(G, bs, y, gs, s0, n, b, e)
    case 1n+_ Fl.Step.next{_}:
      K.ff(G, n)
    case 1n+_ Fl.Step.done{_}:
      K.ff(G, h)
    case 1n+_ Fl.Step.stuck{}:
      K.ff(G, h)
    case 1n+_ Fl.Step.wrong{}:
      K.ff(G, h)

def inner.above(s: Fl.Step, +t: Fl.State, +k: Nat, +bs: Bs(), +gs: Fs(), +hs: Fs(), +b: Starts(bs, gs), +e: {Fl.State.step(bs, t) == s : Fl.Step}, u: Up(t, hs), a: Ov.Above(s, hs), h: Left(bs, gs, s, k), ih: Below(k, bs, gs, hs)) -> Gets(bs, gs, hs, Fl.Step.next{t}, 1n+k):
  match s:
    case Fl.Step.next{Fl.State{+c, +v, +js}}:
      gets.up(bs, gs, hs, t, k, u, (%Equal.sym(Fl.Step, Fl.State.step(bs, t), Fl.Step.next{Fl.State{c, v, js}}, e) : Gets(bs, gs, hs, _, k); ih(Fl.State{c, v, js})(a)(h)))
    case Fl.Step.done{+v}:
      Empty.absurd(Gets(bs, gs, hs, Fl.Step.next{t}, 1n+k), a)
    case Fl.Step.stuck{}:
      other.left(Gets(bs, gs, hs, Fl.Step.next{t}, 1n+k), k, Fl.Step.stuck{}, bs, gs, {==}, b, h)
    case Fl.Step.wrong{}:
      other.left(Gets(bs, gs, hs, Fl.Step.next{t}, 1n+k), k, Fl.Step.wrong{}, bs, gs, {==}, b, h)

def inner.if(q: Bool, +z: Bool, +t: Fl.State, +k: Nat, +bs: Bs(), +gs: Fs(), +hs: Fs(), +b: Starts(bs, gs), u: Up(t, hs), a: Ov.If(q, K.P2({z == True{} : Bool}, Ov.Gets(bs, Fl.State.step(bs, t), hs)), Ov.Above(Fl.State.step(bs, t), hs)),
  h: Left(bs, gs, Fl.State.step(bs, t), k), ih: Below(k, bs, gs, hs)) -> Gets(bs, gs, hs, Fl.Step.next{t}, 1n+k):
  match q:
    case True{}:
      (_, (+x, +e)) = a
      gets.now(bs, gs, hs, t, k, x, u, e, h)
    case False{}:
      inner.above(Fl.State.step(bs, t), t, k, bs, gs, hs, b, {==}, u, a, h, ih)

def inner.of(+z: Bool, +t: Fl.State, +k: Nat, +bs: Bs(), +gs: Fs(), +hs: Fs(), +b: Starts(bs, gs), u: Up(t, hs), a: Ov.Splits(bs, z, Fl.State.step(bs, t), hs), h: Left(bs, gs, Fl.State.step(bs, t), k), ih: Below(k, bs, gs, hs)) -> Gets(bs, gs, hs, Fl.Step.next{t}, 1n+k):
  (q, g) = a
  inner.if(q, z, t, k, bs, gs, hs, b, u, g, h, ih)

# FACT: hs are frames above gs, or gs. A run above hs gives them a value first
def inner(k: Nat, t: Fl.State, +bs: Bs(), +gs: Fs(), +f: Fl.Frame, +fs: Fs(), +b: Starts(bs, gs), +l: Le(Len(gs), Len(Con{f, fs})), +u: Up(t, Con{f, fs}), h: Left(bs, gs, Fl.Step.next{t}, k)) -> Gets(bs, gs, Con{f, fs}, Fl.Step.next{t}, k):
  match k t:
    case 0n +t0:
      (+y, e) = h
      not.given(Gets(bs, gs, Con{f, fs}, Fl.Step.next{t0}, 0n), bs, y, gs, Con{f, fs}, t0, b, l, u, e)
    case 1n+(+m) Fl.State{+c, +v, +js}:
      (+top, +o) = u
      (_, i) = h
      inner.of(Ov.Quits(c, top), Fl.State{c, v, js}, m, bs, gs, Con{f, fs}, b, (top, o), (%Equal.sym(Fs(), js, On(top, Con{f, fs}), o) : Ov.Splits(bs, Ov.Quits(c, top), Fl.State.step(bs, Fl.State{c, v, _}), Con{f, fs}); Ov.split(c, bs, v, top, f, fs)), i,
        +t2 => +u2 => h2 => inner(m, t2, bs, gs, f, fs, b, l, u2, h2))

# More frames below
# -----------------

def over.up(+bs: Bs(), +t: Fl.State, +gs: Fs()) -> Up(Low(t, gs), gs):
  match t:
    case Fl.State{_, _, +js}:
      (js, {==})

def cut.step(s: Fl.Step, +n: Nat, +bs: Bs(), +t: Fl.State, +gs: Fs(), +u: Fl.State, +e: {Fl.State.step(bs, t) == s : Fl.Step}, h: {Fl.State.run(n, bs, s) == Fl.Step.next{u} : Fl.Step}, ih: @+t2: Fl.State -> {Fl.State.run(n, bs, Fl.Step.next{t2}) == Fl.Step.next{u} : Fl.Step} -> Stays(bs, gs, Fl.Step.next{Low(t2, gs)}, n)) ->
  Stays(bs, gs, Fl.State.step(bs, Low(t, gs)), n):
  match s t:
    case Fl.Step.next{Fl.State{+c2, +e2, +js2}} Fl.State{+c, +v, +js}:
      %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, v, On(js, gs)}), Fl.Step.next{Fl.State{c2, e2, On(js2, gs)}}, Bl.next(c, bs, v, js, gs, Fl.State{c2, e2, js2}, e)) : Stays(bs, gs, _, n)
      ih(Fl.State{c2, e2, js2})(h)
    case Fl.Step.done{+v} +t0:
      Bl.not.next(Stays(bs, gs, Fl.State.step(bs, Low(t0, gs)), n), Fl.State.run(n, bs, Fl.Step.done{v}), u, Bl.stays.done(n, bs, v), h)
    case Fl.Step.stuck{} +t0:
      Bl.not.next(Stays(bs, gs, Fl.State.step(bs, Low(t0, gs)), n), Fl.State.run(n, bs, Fl.Step.stuck{}), u, Bl.stays.stuck(n, bs), h)
    case Fl.Step.wrong{} +t0:
      Bl.not.next(Stays(bs, gs, Fl.State.step(bs, Low(t0, gs)), n), Fl.State.run(n, bs, Fl.Step.wrong{}), u, Bl.stays.wrong(n, bs), h)

# FACT: a run that comes to the state u from t
def cut(n: Nat, +bs: Bs(), +t: Fl.State, +gs: Fs(), +u: Fl.State, +h: {Fl.State.run(n, bs, Fl.Step.next{t}) == Fl.Step.next{u} : Fl.Step}) -> Stays(bs, gs, Fl.Step.next{Low(t, gs)}, n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+m):
      (over.up(bs, t, gs), cut.step(Fl.State.step(bs, t), m, bs, t, gs, u, {==}, h, +t2 => h2 => cut(m, bs, t2, gs, u, h2)))
