
# Steps inside a block
# --------------------

def Inner.on(out: Bool, more: Unit -> Maybe<&2, Fl.State>) -> Maybe<&2, Fl.State>:
  match out:
    case True{}:
      None{}
    case False{}:
      more(Unit{})

# where the machine is j steps after s, while it stays in the block
def Inner.at(j: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step) -> Maybe<&2, Fl.State>:
  match j s:
    case 0n Fl.Step.next{t}:
      Some{t}
    case 1n+m Fl.Step.next{Fl.State{+c, +e, +js}}:
      Inner.on(Ex.Leaver(c), u => Inner.at(m, bs, Fl.State.step(bs, Fl.State{c, e, js})))
    case _ _:
      None{}

def Goes(+j: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +t: Fl.State) -> Data:
  {Inner.at(j, bs, s) == Some{t} : Maybe<&2, Fl.State>}

def goes.not(-G: Type, j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.State, h: Goes(j, bs, Fl.Step.wrong{}, t)) -> G:
  match j:
    case 0n:
      K.none.some(Fl.State, G, t, h)
    case 1n+_:
      K.none.some(Fl.State, G, t, h)

def goes.stuck(-G: Type, j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.State, h: Goes(j, bs, Fl.Step.stuck{}, t)) -> G:
  match j:
    case 0n:
      K.none.some(Fl.State, G, t, h)
    case 1n+_:
      K.none.some(Fl.State, G, t, h)

def goes.out(-G: Type, +m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +t: Fl.State, l: A.T(Ex.Leaver(c)), h: Goes(1n+m, bs, Wa.St(c, e, js), t)) -> G:
  K.none.some(Fl.State, G, t, (%l : {Inner.on(_, u => Inner.at(m, bs, Fl.State.step(bs, Fl.State{c, e, js}))) == Some{t} : Maybe<&2, Fl.State>}; h))

def goes.step(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +t: Fl.State, +s: Fl.Step, l: A.F(Ex.Leaver(c)), q: {Fl.State.step(bs, Fl.State{c, e, js}) == s : Fl.Step}, h: Goes(1n+m, bs, Wa.St(c, e, js), t)) -> Goes(m, bs, s, t):
  %q : {Inner.at(m, bs, _) == Some{t} : Maybe<&2, Fl.State>}
  %l : {Inner.on(_, u => Inner.at(m, bs, Fl.State.step(bs, Fl.State{c, e, js}))) == Some{t} : Maybe<&2, Fl.State>}
  h

# Names of frames
# ---------------

def Frame.is(f: Fl.Frame, g: Nt.Fn) -> Bool:
  match f:
    case Fl.Frame{h, _}:
      Nt.Fn.is_eq(h, g)

# no frame of us has the name g
def Clear(us: C.Fs(), +g: Nt.Fn) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{f, rest}:
      Gc.And(A.F(Frame.is(f, g)), Clear(rest, g))

def clear.on(us: C.Fs(), +f: Fl.Frame, +g: Nt.Fn, h: Clear(us, g), n: A.F(Frame.is(f, g))) -> Clear(C.On(us, [f]), g):
  match us:
    case Nil{}:
      (n, Unit{})
    case Con{_, +rest}:
      (a, b) = h
      (a, clear.on(rest, f, g, b, n))

def Runs(+j: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +us: C.Fs(), +d: Fl.Code, +u: Fl.Val) -> Type:
  @+fs: C.Fs() -> {Fl.State.run(j, bs, Wa.St(c, e, fs)) == Wa.St(d, u, C.On(us, fs)) : Fl.Step}

# from c on the machine pushed us, none of them with the name g
def Bare(+j: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs()) -> Type:
  Sigma<C.Fs(), us => {fs == C.On(us, js) : C.Fs()} & Clear(us, g) & Runs(j, bs, c, e, us, d, u)>

def runs.up(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +c2: Fl.Code, +e2: Fl.Val, +us: C.Fs(), +d: Fl.Code, +u: Fl.Val, q: @+fs: C.Fs() -> {Fl.State.step(bs, Fl.State{c, e, fs}) == Wa.St(c2, e2, fs) : Fl.Step}, r: Runs(m, bs, c2, e2, us, d, u)) -> Runs(1n+m, bs, c, e, us, d, u):
  +fs => (%Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, fs}), Wa.St(c2, e2, fs), q(fs)) : {Fl.State.run(m, bs, _) == Wa.St(d, u, C.On(us, fs)) : Fl.Step}; r(fs))

def bare.up(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +c2: Fl.Code, +e2: Fl.Val, +js: C.Fs(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(),
  q: @+fs: C.Fs() -> {Fl.State.step(bs, Fl.State{c, e, fs}) == Wa.St(c2, e2, fs) : Fl.Step}, h: Bare(m, bs, c2, e2, js, g, d, u, fs)) -> Bare(1n+m, bs, c, e, js, g, d, u, fs):
  (+us, (a, (b, r))) = h
  (us, (a, (b, runs.up(m, bs, c, e, c2, e2, us, d, u, q, r))))

def runs.push(+m: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +c2: Fl.Code, +e: Fl.Val, +ws: Fl.Val, +us: C.Fs(), +d: Fl.Code, +u: Fl.Val, +v: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}, r: Runs(m, bs, c2, e, us, d, u)) ->
  Runs(1n+m, bs, Fl.Code.push{f, as, c2}, e, C.On(us, [Fl.Frame{f, ws}]), d, u):
  +fs => (%Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{Fl.Code.push{f, as, c2}, e, fs}), Wa.St(c2, e, Con{Fl.Frame{f, ws}, fs}), Re.push.on(bs, f, as, c2, e, ws, fs, v)) :
    {Fl.State.run(m, bs, _) == Wa.St(d, u, C.On(C.On(us, [Fl.Frame{f, ws}]), fs)) : Fl.Step};
    %Equal.sym(C.Fs(), C.On(C.On(us, [Fl.Frame{f, ws}]), fs), C.On(us, Con{Fl.Frame{f, ws}, fs}), C.on.on(us, [Fl.Frame{f, ws}], fs)) : {Fl.State.run(m, bs, Wa.St(c2, e, Con{Fl.Frame{f, ws}, fs})) == Wa.St(d, u, _) : Fl.Step};
    r(Con{Fl.Frame{f, ws}, fs}))

def pushed.on(+us: C.Fs(), +f: Fl.Frame, +js: C.Fs(), +fs: C.Fs(), h: {fs == C.On(us, Con{f, js}) : C.Fs()}) -> {fs == C.On(C.On(us, [f]), js) : C.Fs()}:
  %Equal.sym(C.Fs(), C.On(C.On(us, [f]), js), C.On(us, Con{f, js}), C.on.on(us, [f], js)) : {fs == _ : C.Fs()}
  h

def bare.push(+m: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +c2: Fl.Code, +e: Fl.Val, +ws: Fl.Val, +js: C.Fs(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), +v: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()},
  n: A.F(Nt.Fn.is_eq(f, g)), h: Bare(m, bs, c2, e, Con{Fl.Frame{f, ws}, js}, g, d, u, fs)) -> Bare(1n+m, bs, Fl.Code.push{f, as, c2}, e, js, g, d, u, fs):
  (+us, (a, (b, r))) = h
  (C.On(us, [Fl.Frame{f, ws}]), (pushed.on(us, Fl.Frame{f, ws}, js, fs, a), (clear.on(us, Fl.Frame{f, ws}, g, b, n), runs.push(m, bs, f, as, c2, e, ws, us, d, u, v, r))))

def one.none(b: Bool, h: {Bool.pick(Nat, b, 1n, 0n) == 0n : Nat}) -> A.F(b):
  match b:
    case True{}:
      K.zero.succ(A.F(True{}), 0n, Equal.sym(Nat, 1n, 0n, h))
    case False{}:
      {==}

# a code that pushes no g
def ZeroPath(+j: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn) -> Type:
  @+c: Fl.Code -> @+e: Fl.Val -> @+js: C.Fs() -> @+d: Fl.Code -> @+u: Fl.Val -> @+fs: C.Fs() -> Zero(c, g) -> Goes(j, bs, Wa.St(c, e, js), Fl.State{d, u, fs}) -> Bare(j, bs, c, e, js, g, d, u, fs)

def zero.push(v: A.MV(), +m: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +c2: Fl.Code, +e: Fl.Val, +js: C.Fs(), +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), +q: {Fl.Atom.vals(e, as) == v : A.MV()},
  +z: Zero(Fl.Code.push{f, as, c2}, g), h: Goes(1n+m, bs, Wa.St(Fl.Code.push{f, as, c2}, e, js), Fl.State{d, u, fs}), ih: ZeroPath(m, bs, g)) -> Bare(1n+m, bs, Fl.Code.push{f, as, c2}, e, js, g, d, u, fs):
  match v:
    case Some{+ws}:
      +ab = add.none(One(f, g), P(c2, g), z)
      bare.push(m, bs, f, as, c2, e, ws, js, g, d, u, fs, q, one.none(Nt.Fn.is_eq(f, g), K.p2.fst({One(f, g) == 0n : Nat}, {P(c2, g) == 0n : Nat}, ab)),
        ih(c2, e, Con{Fl.Frame{f, ws}, js}, d, u, fs, K.p2.snd({One(f, g) == 0n : Nat}, {P(c2, g) == 0n : Nat}, ab), goes.step(m, bs, Fl.Code.push{f, as, c2}, e, js, Fl.State{d, u, fs}, Wa.St(c2, e, Con{Fl.Frame{f, ws}, js}), {==}, Re.push.on(bs, f, as, c2, e, ws, js, q), h)))
    case None{}:
      goes.not(Bare(1n+m, bs, Fl.Code.push{f, as, c2}, e, js, g, d, u, fs), m, bs, Fl.State{d, u, fs}, goes.step(m, bs, Fl.Code.push{f, as, c2}, e, js, Fl.State{d, u, fs}, Fl.Step.wrong{}, {==},
        (%Equal.sym(A.MV(), Fl.Atom.vals(e, as), None{}, q) : {Fl.Step.with(_, vs => Wa.St(c2, e, Con{Fl.Frame{f, vs}, js})) == Fl.Step.wrong{} : Fl.Step}; {==}), h))

def zero.next(+c: Fl.Code, +c2: Fl.Code, +k: Nat, +g: Nt.Fn, z: Zero(c, g), h: Ac.Good(Ac.Want.kid{c}, c2, k)) -> Zero(c2, g):
  (+i, e) = h
  kid.zero(c, i, Ac.Kid{c2, k}, g, e, z)

# what an instruction does, for all frames
def Kid.ok(+c: Fl.Code) -> Fl.Code -> Nat -> Data:
  c0 => k0 => Ac.Good(Ac.Want.kid{c}, c0, k0)

def once(+bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +t: A.T(Ac.Head(c, Nil{}))) -> Ac.Instr(bs, c, Nil{}, e, Kid.ok(c)):
  Ac.inner(bs, Nil{}, e, Ac.Want.kid{c}, c, t, Wt.nexts.kid(c))

def act.of(-bs: List<&2, Fl.Block>, -c: Fl.Code, -e: Fl.Val, i: Ac.Instr(bs, c, Nil{}, e, Kid.ok(c))) -> Ac.Act:
  (o, _) = i
  o

def act.good(-bs: List<&2, Fl.Block>, -c: Fl.Code, -e: Fl.Val, i: Ac.Instr(bs, c, Nil{}, e, Kid.ok(c))) -> Ac.Act.ok(act.of(bs, c, e, i), Kid.ok(c)):
  (_, r) = i
  (k, _) = r
  k

def act.eq(-bs: List<&2, Fl.Block>, -c: Fl.Code, +e: Fl.Val, i: Ac.Instr(bs, c, Nil{}, e, Kid.ok(c)), +fs: C.Fs()) -> {Fl.State.step(bs, Fl.State{c, e, fs}) == Ac.Act.step(act.of(bs, c, e, i), e, fs) : Fl.Step}:
  (_, r) = i
  (_, f) = r
  f(e, A.same.refl(Nil{}, e), fs)

def Which(+bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +t: A.T(Ac.Head(c, Nil{}))) -> Ac.Act:
  act.of(bs, c, e, once(bs, c, e, t))

def which.good(+bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +t: A.T(Ac.Head(c, Nil{})), +o: Ac.Act, w: {Which(bs, c, e, t) == o : Ac.Act}) -> Ac.Act.ok(o, Kid.ok(c)):
  %w : Ac.Act.ok(_, Kid.ok(c))
  act.good(bs, c, e, once(bs, c, e, t))

def which.step(+bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +t: A.T(Ac.Head(c, Nil{})), +o: Ac.Act, w: {Which(bs, c, e, t) == o : Ac.Act}, +fs: C.Fs()) -> {Fl.State.step(bs, Fl.State{c, e, fs}) == Ac.Act.step(o, e, fs) : Fl.Step}:
  %w : {Fl.State.step(bs, Fl.State{c, e, fs}) == Ac.Act.step(_, e, fs) : Fl.Step}
  act.eq(bs, c, e, once(bs, c, e, t), fs)

def zero.act(o: Ac.Act, +m: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), +l: A.F(Ex.Leaver(c)), +z: Zero(c, g), +t: A.T(Ac.Head(c, Nil{})),
  +w: {Which(bs, c, e, t) == o : Ac.Act}, h: Goes(1n+m, bs, Wa.St(c, e, js), Fl.State{d, u, fs}), ih: ZeroPath(m, bs, g)) -> Bare(1n+m, bs, c, e, js, g, d, u, fs):
  match o:
    case Ac.Act.stay{+c2}:
      bare.up(m, bs, c, e, c2, e, js, g, d, u, fs, +gs => which.step(bs, c, e, t, Ac.Act.stay{c2}, w, gs),
        ih(c2, e, js, d, u, fs, zero.next(c, c2, 0n, g, z, which.good(bs, c, e, t, Ac.Act.stay{c2}, w)), goes.step(m, bs, c, e, js, Fl.State{d, u, fs}, Wa.St(c2, e, js), l, which.step(bs, c, e, t, Ac.Act.stay{c2}, w, js), h)))
    case Ac.Act.bind{+c2, +vs}:
      bare.up(m, bs, c, e, c2, Fl.Val.append(e, vs), js, g, d, u, fs, +gs => which.step(bs, c, e, t, Ac.Act.bind{c2, vs}, w, gs),
        ih(c2, Fl.Val.append(e, vs), js, d, u, fs, zero.next(c, c2, Fl.Val.length(vs), g, z, which.good(bs, c, e, t, Ac.Act.bind{c2, vs}, w)),
          goes.step(m, bs, c, e, js, Fl.State{d, u, fs}, Wa.St(c2, Fl.Val.append(e, vs), js), l, which.step(bs, c, e, t, Ac.Act.bind{c2, vs}, w, js), h)))
    case Ac.Act.stuck{}:
      goes.stuck(Bare(1n+m, bs, c, e, js, g, d, u, fs), m, bs, Fl.State{d, u, fs}, goes.step(m, bs, c, e, js, Fl.State{d, u, fs}, Fl.Step.stuck{}, l, which.step(bs, c, e, t, Ac.Act.stuck{}, w, js), h))
    case Ac.Act.wrong{}:
      goes.not(Bare(1n+m, bs, c, e, js, g, d, u, fs), m, bs, Fl.State{d, u, fs}, goes.step(m, bs, c, e, js, Fl.State{d, u, fs}, Fl.Step.wrong{}, l, which.step(bs, c, e, t, Ac.Act.wrong{}, w, js), h))

def zero.way(+m: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), +z: Zero(c, g), h: Goes(1n+m, bs, Wa.St(c, e, js), Fl.State{d, u, fs}), ih: ZeroPath(m, bs, g), w: Way(c)) ->
  Bare(1n+m, bs, c, e, js, g, d, u, fs):
  match w:
    case Inl{Tuple{+t, Tuple{+l, _}}}:
      zero.act(Which(bs, c, e, t), m, bs, g, c, e, js, d, u, fs, l, z, t, {==}, h, ih)
    case Inr{Inl{l}}:
      goes.out(Bare(1n+m, bs, c, e, js, g, d, u, fs), m, bs, c, e, js, Fl.State{d, u, fs}, l, h)
    case Inr{Inr{Tuple{+f, Tuple{+as, Tuple{+c2, +q}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{f, as, c2}, q) : Bare(1n+m, bs, _, e, js, g, d, u, fs)
      zero.push(Fl.Atom.vals(e, as), m, bs, g, f, as, c2, e, js, d, u, fs, {==}, (%q : Zero(_, g); z), (%q : Goes(1n+m, bs, Wa.St(_, e, js), Fl.State{d, u, fs}); h), ih)

def here.code(s: Fl.State) -> Fl.Code:
  match s:
    case Fl.State{c, _, _}:
      c

def here.env(s: Fl.State) -> Fl.Val:
  match s:
    case Fl.State{_, e, _}:
      e

def here.frames(s: Fl.State) -> C.Fs():
  match s:
    case Fl.State{_, _, fs}:
      fs

def bare.here(+bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), +h: {Fl.State{c, e, js} == Fl.State{d, u, fs} : Fl.State}) -> Bare(0n, bs, c, e, js, g, d, u, fs):
  %Equal.cong(Fl.State, Fl.Code, s => here.code(s), Fl.State{c, e, js}, Fl.State{d, u, fs}, h) : Bare(0n, bs, c, e, js, g, _, u, fs)
  %Equal.cong(Fl.State, Fl.Val, s => here.env(s), Fl.State{c, e, js}, Fl.State{d, u, fs}, h) : Bare(0n, bs, c, e, js, g, c, _, fs)
  %Equal.cong(Fl.State, C.Fs(), s => here.frames(s), Fl.State{c, e, js}, Fl.State{d, u, fs}, h) : Bare(0n, bs, c, e, js, g, c, e, _)
  (Nil{}, ({==}, (Unit{}, +gs => {==})))

def zero.path(j: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn) -> ZeroPath(j, bs, g):
  match j:
    case 0n:
      +c => +e => +js => +d => +u => +fs => z => h => bare.here(bs, c, e, js, g, d, u, fs, K.some.inj(Fl.State, Fl.State{c, e, js}, Fl.State{d, u, fs}, h))
    case 1n+(+m):
      +c => +e => +js => +d => +u => +fs => +z => h => zero.way(m, bs, g, c, e, js, d, u, fs, z, h, zero.path(m, bs, g), way(c))

# The frame of the call beside
# ----------------------------

# among the frames us that c pushed on js, gf has the name g, and it is the frame of the call that Beside.find comes to.
# The machine is in the code of this call and pushed vs there
def Found(+j: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +hs: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +us: C.Fs()) -> Type:
  Sigma<Nc.Beside, b => Sigma<C.Fs(), vs => Sigma<Fl.Frame, gf => Sigma<C.Fs(), rs => Sigma<Nat, i =>
    {Nc.Beside.find(j, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()} & {Nc.Beside.frames(b, Nil{}) == Con{gf, C.On(rs, js)} : C.Fs()} & A.T(Frame.is(gf, g)) & {us == C.On(vs, Con{gf, rs}) : C.Fs()} &
      Clear(vs, g) & (@+fs: C.Fs() -> {Fl.State.run(i, bs, Nc.Beside.start(b, Nc.Beside.values(b), fs)) == Wa.St(d, u, C.On(vs, fs)) : Fl.Step})>>>>>

def Seen(+j: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +hs: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs()) -> Type:
  Sigma<C.Fs(), us => {fs == C.On(us, js) : C.Fs()} & Either<Clear(us, g), Found(j, bs, c, e, js, hs, g, d, u, us)>>

def seen.bare(+j: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: C.Fs(), +hs: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), h: Bare(j, bs, c, e, js, g, d, u, fs)) -> Seen(j, bs, c, e, js, hs, g, d, u, fs):
  (+us, (a, (b, _))) = h
  (us, (a, Inl{b}))

def found.up(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +c2: Fl.Code, +e2: Fl.Val, +js: C.Fs(), +hs: Nc.Holes(), +hs2: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +us: C.Fs(),
  q: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Nc.Beside.find(m, bs, Wa.St(c2, e2, js), hs2) : Wa.MB()}, h: Found(m, bs, c2, e2, js, hs2, g, d, u, us)) -> Found(1n+m, bs, c, e, js, hs, g, d, u, us):
  (+b, (+vs, (+gf, (+rs, (+i, (f, r)))))) = h
  (b, (vs, (gf, (rs, (i, (Equal.trans(Wa.MB(), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(m, bs, Wa.St(c2, e2, js), hs2), Some{b}, q, f), r))))))

def seen.or(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +c2: Fl.Code, +e2: Fl.Val, +js: C.Fs(), +hs: Nc.Holes(), +hs2: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +us: C.Fs(),
  q: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Nc.Beside.find(m, bs, Wa.St(c2, e2, js), hs2) : Wa.MB()}, o: Either<Clear(us, g), Found(m, bs, c2, e2, js, hs2, g, d, u, us)>) -> Either<Clear(us, g), Found(1n+m, bs, c, e, js, hs, g, d, u, us)>:
  match o:
    case Inl{b}:
      Inl{b}
    case Inr{f}:
      Inr{found.up(m, bs, c, e, c2, e2, js, hs, hs2, g, d, u, us, q, f)}

def seen.up(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +c2: Fl.Code, +e2: Fl.Val, +js: C.Fs(), +hs: Nc.Holes(), +hs2: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(),
  q: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Nc.Beside.find(m, bs, Wa.St(c2, e2, js), hs2) : Wa.MB()}, h: Seen(m, bs, c2, e2, js, hs2, g, d, u, fs)) -> Seen(1n+m, bs, c, e, js, hs, g, d, u, fs):
  (+us, (a, o)) = h
  (us, (a, seen.or(m, bs, c, e, c2, e2, js, hs, hs2, g, d, u, us, q, o)))

# the push of a frame that waits for no call beside
def found.push(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +c2: Fl.Code, +f: Fl.Frame, +js: C.Fs(), +hs: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +us: C.Fs(),
  q: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Nc.Beside.find(m, bs, Wa.St(c2, e, Con{f, js}), hs) : Wa.MB()}, h: Found(m, bs, c2, e, Con{f, js}, hs, g, d, u, us)) -> Found(1n+m, bs, c, e, js, hs, g, d, u, C.On(us, [f])):
  (+b, (+vs, (+gf, (+rs, (+i, (e1, (e2, (n, (+e3, r))))))))) = h
  (b, (vs, (gf, (C.On(rs, [f]), (i, (Equal.trans(Wa.MB(), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(m, bs, Wa.St(c2, e, Con{f, js}), hs), Some{b}, q, e1),
    ((%Equal.sym(C.Fs(), C.On(C.On(rs, [f]), js), C.On(rs, Con{f, js}), C.on.on(rs, [f], js)) : {Nc.Beside.frames(b, Nil{}) == Con{gf, _} : C.Fs()}; e2), (n,
      ((%Equal.sym(C.Fs(), us, C.On(vs, Con{gf, rs}), e3) : {C.On(_, [f]) == C.On(vs, Con{gf, C.On(rs, [f])}) : C.Fs()}; C.on.on(vs, Con{gf, rs}, [f])), r)))))))))

def seen.push.or(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +c2: Fl.Code, +f: Fl.Frame, +js: C.Fs(), +hs: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +us: C.Fs(), n: A.F(Frame.is(f, g)),
  q: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Nc.Beside.find(m, bs, Wa.St(c2, e, Con{f, js}), hs) : Wa.MB()}, o: Either<Clear(us, g), Found(m, bs, c2, e, Con{f, js}, hs, g, d, u, us)>) -> Either<Clear(C.On(us, [f]), g), Found(1n+m, bs, c, e, js, hs, g, d, u, C.On(us, [f]))>:
  match o:
    case Inl{b}:
      Inl{clear.on(us, f, g, b, n)}
    case Inr{h}:
      Inr{found.push(m, bs, c, e, c2, f, js, hs, g, d, u, us, q, h)}

def seen.push(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +c2: Fl.Code, +f: Fl.Frame, +js: C.Fs(), +hs: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), n: A.F(Frame.is(f, g)),
  q: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Nc.Beside.find(m, bs, Wa.St(c2, e, Con{f, js}), hs) : Wa.MB()}, h: Seen(m, bs, c2, e, Con{f, js}, hs, g, d, u, fs)) -> Seen(1n+m, bs, c, e, js, hs, g, d, u, fs):
  (+us, (a, o)) = h
  (C.On(us, [f]), (pushed.on(us, f, js, fs, a), seen.push.or(m, bs, c, e, c2, f, js, hs, g, d, u, us, n, q, o)))

def seen.name(b0: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +c2: Fl.Code, +e: Fl.Val, +ws: Fl.Val, +js: C.Fs(), +hs: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), +same: {Nt.Fn.is_eq(f, g) == b0 : Bool},
  q: {Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.push{f, as, c2}, e, js), hs) == Some{Nc.Beside{c2, e, hs, Fl.Frame{f, ws}, Nc.Holes.frame(as, hs), js}} : Wa.MB()}, +us: C.Fs(), a: {fs == C.On(us, Con{Fl.Frame{f, ws}, js}) : C.Fs()}, b: Clear(us, g), r: Runs(m, bs, c2, e, us, d, u)) ->
  Seen(1n+m, bs, Fl.Code.push{f, as, c2}, e, js, hs, g, d, u, fs):
  match b0:
    case True{}:
      (C.On(us, [Fl.Frame{f, ws}]), (pushed.on(us, Fl.Frame{f, ws}, js, fs, a), Inr{(Nc.Beside{c2, e, hs, Fl.Frame{f, ws}, Nc.Holes.frame(as, hs), js}, (us, (Fl.Frame{f, ws}, (Nil{}, (m, (q,
        (Equal.cong(C.Fs(), C.Fs(), z => Con{Fl.Frame{f, ws}, z}, C.On(js, Nil{}), js, C.on.nil(js)), (same, ({==}, (b, r))))))))))}))
    case False{}:
      (C.On(us, [Fl.Frame{f, ws}]), (pushed.on(us, Fl.Frame{f, ws}, js, fs, a), Inl{clear.on(us, Fl.Frame{f, ws}, g, b, same)}))

# the push of the frame of a call beside, which has the name g or another one
def seen.first(b0: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +c2: Fl.Code, +e: Fl.Val, +ws: Fl.Val, +js: C.Fs(), +hs: Nc.Holes(), +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: C.Fs(), +same: {Nt.Fn.is_eq(f, g) == b0 : Bool},
  q: {Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.push{f, as, c2}, e, js), hs) == Some{Nc.Beside{c2, e, hs, Fl.Frame{f, ws}, Nc.Holes.frame(as, hs), js}} : Wa.MB()}, h: Bare(m, bs, c2, e, Con{Fl.Frame{f, ws}, js}, g, d, u, fs)) ->
  Seen(1n+m, bs, Fl.Code.push{f, as, c2}, e, js, hs, g, d, u, fs):
  (+us, (a, (b, r))) = h
  seen.name(b0, m, bs, f, as, c2, e, ws, js, hs, g, d, u, fs, same, q, us, a, b, r)

# a code that lists each push of g
def FullPath(+j: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn) -> Type:
  @+c: Fl.Code -> @+e: Fl.Val -> @+js: C.Fs() -> @+hs: Nc.Holes() -> @+d: Fl.Code -> @+u: Fl.Val -> @+fs: C.Fs() -> Full(c, Fl.Val.length(e), hs, g) -> Goes(j, bs, Wa.St(c, e, js), Fl.State{d, u, fs}) -> Seen(j, bs, c, e, js, hs, g, d, u, fs)

def push.good(+o: Nat, +p: Nat, +w: Nat, h: Gc.Le(Nat.add(Nat.add(o, p), w), Nat.add(o, w))) -> {p == 0n : Nat}:
  none.of(p, w, le.cancel(o, Nat.add(p, w), w, le.left(o, p, w, Nat.add(o, w), h)))

# s: what is listed after the push
def full.good(s: Nc.Reads, -f: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), +ws: Sc.Ws(), +p: Nat, +g: Nt.Fn, b: A.T(Nc.Reads.is_beside(s)), h: Gc.Le(Nat.add(Nat.add(One(f, g), p), N(ws, g)), N(Sc.W(Nc.Reads.push(f, as, hs, s, ws)), g))) -> {p == 0n : Nat}:
  match s:
    case Nc.Reads{True{}, True{}, _}:
      push.good(One(f, g), p, N(ws, g), h)
    case Nc.Reads{True{}, False{}, _}:
      K.ff({p == 0n : Nat}, b)
    case Nc.Reads{False{}, True{}, _}:
      K.ff({p == 0n : Nat}, b)
    case Nc.Reads{False{}, False{}, _}:
      K.ff({p == 0n : Nat}, b)

def full.skip(s: Nc.Reads, -f: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), -ws: Sc.Ws(), -x: Nat, -g: Nt.Fn, b: A.F(Nc.Reads.is_beside(s)), h: Gc.Le(x, N(Sc.W(Nc.Reads.push(f, as, hs, s, ws)), g))) -> Gc.Le(x, N(Sc.W(s), g)):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      K.ft(Gc.Le(x, N(Sc.W(Nc.Reads{True{}, True{}, Nil{}}), g)), b)
    case Nc.Reads{True{}, False{}, _}:
      h
    case Nc.Reads{False{}, True{}, _}:
      h
    case Nc.Reads{False{}, False{}, _}:
      h
