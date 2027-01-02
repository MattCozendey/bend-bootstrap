# Drive, codes: states that are right
# ===================================
#
# Where K is when a state is right, and how to show that the next state is right.

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
# the laws of other packages that the proofs use are filled in these files
import ./tab_names.bend as Tn
import ./name_pair.bend as Sname_p
import ./terms.bend as Te

# Modes
# -----

def tasks(o: Dr.Mode) -> List<&2, Nat>:
  match o:
    case Dr.Mode{tk, _, _, _, _, _, _}:
      tk

def moved.start(o: Dr.Mode) -> {Dr.Mode.start(Dr.Mode.moved(o)) == Dr.Mode.start(o) : Maybe<&2, List<&2, Dr.Sym>>}:
  match o:
    case Dr.Mode{_, _, _, _, _, True{}, _}:
      {==}
    case Dr.Mode{_, _, _, _, _, False{}, _}:
      {==}

# Facts of a state
# ----------------

# R.StOk, for any mode o
def Ok(-u: Dr.Run, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat) -> Data:
  R.P6(R.TabOk(t, x, env, r), R.At(x, n, D.St.pos(Dr.St{u, fs, t, o}, R.Cx.defs(x), r, R.Cx.frames(x))), R.Went(Dr.Mode.goes(o), x, n),
    R.Room(u, fs, Dr.Mode.start(o), x, r, n), R.Tasks(tasks(o), r), {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool})

def ok.out(-u: Dr.Run, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, h: Ok(u, fs, t, o, x, env, r, n)) -> R.StOk(Dr.St{u, fs, t, o}, x, env, r, n):
  match o:
    case Dr.Mode{_, _, _, _, _, _, _}:
      h

# the frames fs of a state are gs in K
def Below(-fs: List<&2, Dr.Fr>, -x: R.Cx, -r: D.Rho(), -gs: List<&2, Cd.Frame>) -> Data:
  {R.den.frames(x, r, fs) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}

def ok.use(+u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, -G: Type, h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n),
  f: @+tb: R.TabOk(t, x, env, r) -> @+at: R.At(x, n, D.St.pos(Dr.St{u, fs, t, o}, R.Cx.defs(x), r, R.Cx.frames(x))) -> @+w: R.Went(Dr.Mode.goes(o), x, n) ->
    @+m: R.Room(u, fs, Dr.Mode.start(o), x, r, n) -> @+k: R.Tasks(tasks(o), r) -> @+p: {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool} -> G) -> G:
  -t3 = R.Went(Dr.Mode.goes(o), x, n)
  -t2 = R.At(x, n, D.St.pos(Dr.St{u, fs, t, o}, R.Cx.defs(x), r, R.Cx.frames(x)))
  -t1 = R.Room(u, fs, Dr.Mode.start(o), x, r, n)
  Kt.both(R.TabOk(t, x, env, r), R.P5(t2, t3, t1, R.Tasks(tasks(o), r), {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}), G, {\{Dr.Mode: _ => _ => _ => _ => _ => _ => _ => h2 => h2; \{}} : @o2: Dr.Mode -> @h2: R.StOk(Dr.St{u, fs, t, o2}, x, env, r, n) -> Ok(u, fs, t, o2, x, env, r, n)}(o, h), tb => q => Kt.both(t2, Kt.P4(t3, t1, R.Tasks(tasks(o), r), {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}), G, q, at => q2 => Ki.p4.use(t3, t1, R.Tasks(tasks(o), r), {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}, G, q2, w => m => k => p => f(tb, at, w, m, k, p))))

# Places
# ------

def here.of(m: Maybe<&2, List<&2, Cd.Frame>>, k: Maybe<&2, Cd.Val>, +c: Cd.Code, +s: Cd.Step, -G: Type,
  h: {D.Frames.then(m, gs => D.Step.map(k, xs => Te.next.State(c, xs, gs))) == Some{s} : Maybe<&2, Cd.Step>},
  f: @+xs: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: {m == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>} -> @+b: R.Is(k, xs) -> @+e: {s == Te.next.State(c, xs, gs) : Cd.Step} -> G) -> G:
  match m k:
    case Some{+gs} Some{+xs}:
      f(xs, gs, {==}, {==}, Equal.sym(Cd.Step, Te.next.State(c, xs, gs), s, Kt.some.inj(Cd.Step, Te.next.State(c, xs, gs), s, h)))
    case Some{_} None{}:
      Kt.none.some(Cd.Step, G, s, h)
    case None{} _:
      Kt.none.some(Cd.Step, G, s, h)

# K is at the code c, with the values xs of the environment and the frames gs
def here.use(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, +x: R.Cx, +r: D.Rho(), +n: Nat, -G: Type,
  h: R.At(x, n, D.St.pos(Te.st.code(c, e, fs, t, o), R.Cx.defs(x), r, R.Cx.frames(x))),
  f: @+xs: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: Below(fs, x, r, gs) -> @+b: R.Is(R.den.defs(x, r, e), xs) -> @+k: {R.Cx.at(x, n) == Te.next.State(c, xs, gs) : Cd.Step} -> G) -> G:
  here.of(R.den.frames(x, r, fs), R.den.defs(x, r, e), c, R.Cx.at(x, n), G, h, f)

def give.of(m: Maybe<&2, List<&2, Cd.Frame>>, k: Maybe<&2, Cd.Val>, +s: Cd.Step, -G: Type,
  h: {D.Frames.then(m, gs => D.Step.map(k, v => Cd.Step.ret(v, gs))) == Some{s} : Maybe<&2, Cd.Step>},
  f: @+v: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: {m == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>} -> @+b: R.Is(k, v) -> @+e: {s == Cd.Step.ret(v, gs) : Cd.Step} -> G) -> G:
  match m k:
    case Some{+gs} Some{+v}:
      f(v, gs, {==}, {==}, Equal.sym(Cd.Step, Cd.Step.ret(v, gs), s, Kt.some.inj(Cd.Step, Cd.Step.ret(v, gs), s, h)))
    case Some{_} None{}:
      Kt.none.some(Cd.Step, G, s, h)
    case None{} _:
      Kt.none.some(Cd.Step, G, s, h)

# K gives the value v to the frames gs
def give.use(+y: Dr.Sym, +fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, +x: R.Cx, +r: D.Rho(), +n: Nat, -G: Type,
  h: R.At(x, n, D.St.pos(Dr.St{Dr.Run.val{y}, fs, t, o}, R.Cx.defs(x), r, R.Cx.frames(x))),
  f: @+v: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: Below(fs, x, r, gs) -> @+b: R.is.defs(x, r, y, v) -> @+k: {R.Cx.at(x, n) == Cd.Step.ret(v, gs) : Cd.Step} -> G) -> G:
  give.of(R.den.frames(x, r, fs), D.Sym.den(R.Cx.defs(x), r, y), R.Cx.at(x, n), G, h, f)

def tasks.grow(tk: List<&2, Nat>, +r: D.Rho(), +p: D.Rho(), +g: R.Grown(r, p), h: R.Tasks(tk, r)) -> R.Tasks(tk, p):
  match tk:
    case Nil{}:
      Unit{}
    case Con{+i, rest}:
      (a, b) = h
      ({\{Tuple: +v => e => (v, T.sym.grow(Nil{}, r, p, g, Dr.Sym.nam{i}, v, e)); \{}} : @h2: R.Named(r, i) -> R.Named(p, i)}(a), tasks.grow(rest, r, p, g, b))

# Places that are right
# ---------------------

def st.code(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, tb: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, a: Below(fs, x, r, gs),
  +xs: Cd.Val, b: R.Is(R.den.defs(x, r, e), xs), k: {R.Cx.at(x, n) == Te.next.State(c, xs, gs) : Cd.Step}, w: R.Went(Dr.Mode.goes(o), x, n), m: R.Kept(Dr.Mode.start(o), fs, x, r, n),
  tk: R.Tasks(tasks(o), r), p: {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}) -> R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n):
  -t1 = Te.next.State(c, xs, gs)
  ok.out(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, (tb, ((%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, R.den.frames(x, r, fs), Some{gs}, a) :
      {D.Frames.then(_, hs => D.Step.map(R.den.defs(x, r, e), ys => Te.next.State(c, ys, hs))) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
    (%Equal.sym(Maybe<&2, Cd.Val>, R.den.defs(x, r, e), Some{xs}, b) : {D.Step.map(_, ys => Te.next.State(c, ys, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
      (%Equal.sym(Cd.Step, R.Cx.at(x, n), t1, k) : {Some{t1} == Some{_} : Maybe<&2, Cd.Step>}; {==}
        : {Some{t1} == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>})
      : {D.Step.map(R.den.defs(x, r, e), ys => Te.next.State(c, ys, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>})), (w, (m, (tk, p))))))

def st.val(+y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, tb: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +a: Below(fs, x, r, gs),
  +v: Cd.Val, +b: R.is.defs(x, r, y, v), k: {R.Cx.at(x, n) == Cd.Step.ret(v, gs) : Cd.Step}, w: R.Went(Dr.Mode.goes(o), x, n), m: R.Held(x, n, 4n, R.Hands(v, gs)),
  tk: R.Tasks(tasks(o), r), p: {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}) -> R.StOk(Dr.St{Dr.Run.val{y}, fs, t, o}, x, env, r, n):
  -t1 = D.Sym.den(R.Cx.defs(x), r, y)
  ok.out(Dr.Run.val{y}, fs, t, o, x, env, r, n, (tb, ((%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, R.den.frames(x, r, fs), Some{gs}, a) :
      {D.Frames.then(_, hs => D.Step.map(t1, z => Cd.Step.ret(z, hs))) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
    (%Equal.sym(Maybe<&2, Cd.Val>, t1, Some{v}, b) : {D.Step.map(_, z => Cd.Step.ret(z, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
      %Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.ret(v, gs), k) : {Some{Cd.Step.ret(v, gs)} == Some{_} : Maybe<&2, Cd.Step>}
      {==}
      : {D.Step.map(t1, z => Cd.Step.ret(z, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>})),
    (w, ((gs, (a, (%Equal.sym(Maybe<&2, Cd.Val>, t1, Some{v}, b) : R.Held(x, n, 4n, Nat.add(R.Maybe.words(_), Sp.Frames.words(gs))); m))), (tk, p))))))

# The next step
# -------------

def went.le(go: Bool, +x: R.Cx, +n: Nat, h: R.Went(go, x, n)) -> Ki.Le(R.Cx.start(x), n):
  match go:
    case True{}:
      Kt.le.trans(R.Cx.start(x), 1n+R.Cx.start(x), n, Kt.le.succ(R.Cx.start(x), R.Cx.start(x), Kt.le.refl(R.Cx.start(x))), Kt.lt.le(R.Cx.start(x), n, h))
    case False{}:
      h

def went.next(+go: Bool, +x: R.Cx, +n: Nat, h: R.Went(go, x, n)) -> Ki.Lt(R.Cx.start(x), 1n+n):
  Kt.le.lt(R.Cx.start(x), 1n+n, went.le(go, x, n, h))

# the mode of the next state says that the block did a step
def went.moved(+o: Dr.Mode, -x: R.Cx, -n: Nat, h: Ki.Lt(R.Cx.start(x), n)) -> R.Went(Dr.Mode.goes(Dr.Mode.moved(o)), x, n):
  %Equal.sym(Bool, Dr.Mode.goes(Dr.Mode.moved(o)), True{}, {\{Dr.Mode: _ => _ => _ => _ => _ => \{True: _ => {==}; \{False: _ => {==}; \{}}}; \{}} : @o2: Dr.Mode -> Kt.Yes(Dr.Mode.goes(Dr.Mode.moved(o2)))}(o)) : R.Went(_, x, n)
  h

def tasks.moved(+o: Dr.Mode, +r: D.Rho(), +p: D.Rho(), g: R.Grown(r, p), h: R.Tasks(tasks(o), r)) -> R.Tasks(tasks(Dr.Mode.moved(o)), p):
  %Equal.sym(List<&2, Nat>, tasks(Dr.Mode.moved(o)), tasks(o), {\{Dr.Mode: _ => _ => _ => _ => _ => \{True: _ => {==}; \{False: _ => {==}; \{}}}; \{}} : @o2: Dr.Mode -> {tasks(Dr.Mode.moved(o2)) == tasks(o2) : List<&2, Nat>}}(o)) : R.Tasks(_, p)
  tasks.grow(tasks(o), r, p, g, h)

def plain.moved(+o: Dr.Mode, -x: R.Cx, h: {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}) -> {Dr.Mode.has_plain(Dr.Mode.moved(o)) == R.Cx.plain(x) : Bool}:
  %h : {Dr.Mode.has_plain(Dr.Mode.moved(o)) == _ : Bool}
  {\{Dr.Mode: _ => _ => _ => _ => _ => \{True: _ => {==}; \{False: _ => {==}; \{}}}; \{}} : @o2: Dr.Mode -> {Dr.Mode.has_plain(Dr.Mode.moved(o2)) == Dr.Mode.has_plain(o2) : Bool}}(o)

# s goes on with the code c2, and the same frames
def go.at(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n),
  +c2: Cd.Code, +e2: List<&2, Dr.Sym>, +t2: Dr.Tab, +env2: Fl.Val, +p: D.Rho(), +g: R.Grown(r, p), +tb: R.TabOk(t2, x, env2, p), +gs: List<&2, Cd.Frame>, +a: Below(fs, x, r, gs),
  +xs: Cd.Val, +b: R.is.defs2(x, p, e2, xs), +k: {R.Cx.at(x, 1n+n) == Te.next.State(c2, xs, gs) : Cd.Step}) -> R.StOk(Dr.St.go(Te.st.code(c, e, fs, t, o), c2, e2, t2), x, env2, p, 1n+n):
  ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, R.StOk(Dr.St.go(Te.st.code(c, e, fs, t, o), c2, e2, t2), x, env2, p, 1n+n), h,
    _ => _ => w => m => tk => pl => st.code(c2, e2, fs, t2, Dr.Mode.moved(o), x, env2, p, 1n+n, tb, gs, T.frs.grow(R.Cx.defs(x), r, p, g, fs, R.Cx.frames(x), gs, a), xs, b, k,
      went.moved(o, x, 1n+n, went.next(Dr.Mode.goes(o), x, n, w)), (%Equal.sym(Maybe<&2, List<&2, Dr.Sym>>, Dr.Mode.start(Dr.Mode.moved(o)), Dr.Mode.start(o), moved.start(o)) : R.Kept(_, fs, x, p, 1n+n); {\{Some: e3 => \{Tuple: +xs2 => \{Tuple: +gs2 => \{Tuple: a2 => \{Tuple: b2 => m2 => (xs2, (gs2, (T.syms.grow(R.Cx.defs(x), r, p, g, e3, xs2, a2), (T.frs.grow(R.Cx.defs(x), r, p, g, fs, R.Cx.frames(x), gs2, b2), Ru.held.later(x, n, 4n, Nat.add(Sp.Val.words(xs2, True{}), Sp.Frames.words(gs2)), m2))))); \{}}; \{}}; \{}}; \{}}; \{None: h2 => Unit{}; \{}}} : @ev2: Maybe<&2, List<&2, Dr.Sym>> -> @h2: R.Kept(ev2, fs, x, r, n) -> R.Kept(ev2, fs, x, p, 1n+n)}(Dr.Mode.start(o), m)), tasks.moved(o, r, p, g, tk), plain.moved(o, x, pl)))

def right(-s: Dr.St, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n)) -> R.Right(s, x, env):
  (r, (n, h))

def go.next(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n),
  +c2: Cd.Code, +e2: List<&2, Dr.Sym>, +t2: Dr.Tab, +env2: Fl.Val, +p: D.Rho(), +g: R.Grown(r, p), +tb: R.TabOk(t2, x, env2, p), +gs: List<&2, Cd.Frame>, +a: Below(fs, x, r, gs),
  +xs: Cd.Val, +b: R.is.defs2(x, p, e2, xs), +k: {R.Cx.at(x, 1n+n) == Te.next.State(c2, xs, gs) : Cd.Step}) -> R.Right(Dr.St.go(Te.st.code(c, e, fs, t, o), c2, e2, t2), x, env2):
  right(Dr.St.go(Te.st.code(c, e, fs, t, o), c2, e2, t2), x, env2, p, 1n+n, go.at(c, e, fs, t, o, x, env, r, n, h, c2, e2, t2, env2, p, g, tb, gs, a, xs, b, k))

# the table of a state that is right
def tab.of(+u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n)) -> R.TabOk(t, x, env, r):
  ok.use(u, fs, t, o, x, env, r, n, R.TabOk(t, x, env, r), h, tb => _ => _ => _ => _ => _ => tb)

# s goes on with the code c2, where the symbols and the table are the same
def go.same(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n),
  +c2: Cd.Code, +e2: List<&2, Dr.Sym>, +gs: List<&2, Cd.Frame>, +a: Below(fs, x, r, gs), +xs: Cd.Val, +b: R.is.defs2(x, r, e2, xs),
  +k: {R.Cx.at(x, 1n+n) == Te.next.State(c2, xs, gs) : Cd.Step}) -> R.Right(Dr.St.go(Te.st.code(c, e, fs, t, o), c2, e2, t), x, env):
  go.next(c, e, fs, t, o, x, env, r, n, h, c2, e2, t, env, r, Sname_p.grown.refl(r), tab.of(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, h), gs, a, xs, b, k)

# With a frame more
# -----------------

def framed.goes(o: Dr.Mode) -> {Dr.Mode.goes(Dr.Mode.framed(o)) == Dr.Mode.goes(o) : Bool}:
  match o:
    case Dr.Mode{_, _, _, _, _, _, _}:
      {==}

def framed.start(o: Dr.Mode) -> {Dr.Mode.start(Dr.Mode.framed(o)) == None{} : Maybe<&2, List<&2, Dr.Sym>>}:
  match o:
    case Dr.Mode{_, _, _, _, _, _, _}:
      {==}

def framed.tasks(o: Dr.Mode) -> {tasks(Dr.Mode.framed(o)) == tasks(o) : List<&2, Nat>}:
  match o:
    case Dr.Mode{_, _, _, _, _, _, _}:
      {==}

def framed.plain(o: Dr.Mode) -> {Dr.Mode.has_plain(Dr.Mode.framed(o)) == Dr.Mode.has_plain(o) : Bool}:
  match o:
    case Dr.Mode{_, _, _, _, _, _, _}:
      {==}

def below.con(+f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +x: R.Cx, +r: D.Rho(), +ws: Cd.Val, +gs: List<&2, Cd.Frame>, h: R.is.defs2(x, r, vs, ws), a: Below(fs, x, r, gs)) ->
  Below(Con{Dr.Fr{f, vs, mk}, fs}, x, r, Con{Cd.Frame{f, ws}, gs}):
  %Equal.sym(Maybe<&2, Cd.Val>, R.den.defs(x, r, vs), Some{ws}, h) : {D.Frame.cons(f, _, R.den.frames(x, r, fs)) == Some{Con{Cd.Frame{f, ws}, gs}} : Maybe<&2, List<&2, Cd.Frame>>}
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, R.den.frames(x, r, fs), Some{gs}, a) : {D.Frame.cons(f, Some{ws}, _) == Some{Con{Cd.Frame{f, ws}, gs}} : Maybe<&2, List<&2, Cd.Frame>>}
  {==}

# s goes on with the code c2, and with the frame f more
def go.frame(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n),
  +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +c2: Cd.Code, +e2: List<&2, Dr.Sym>, +t2: Dr.Tab, +p: D.Rho(), +g: R.Grown(r, p), +tb: R.TabOk(t2, x, env, p), +gs: List<&2, Cd.Frame>, +a: Below(fs, x, r, gs),
  +ws: Cd.Val, +d: R.is.defs2(x, p, vs, ws), +xs: Cd.Val, +b: R.is.defs2(x, p, e2, xs), +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, xs, Con{Cd.Frame{f, ws}, gs}}} : Cd.Step}) ->
  R.Right(Dr.St.go(Dr.St.frame(Te.st.code(c, e, fs, t, o), Dr.Fr{f, vs, mk}), c2, e2, t2), x, env):
  +t1 = Dr.Mode.framed(o)
  ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, R.Right(Dr.St.go(Dr.St.frame(Te.st.code(c, e, fs, t, o), Dr.Fr{f, vs, mk}), c2, e2, t2), x, env), h,
    _ => _ => w => _ => tk => pl => (p, (1n+n, st.code(c2, e2, Con{Dr.Fr{f, vs, mk}, fs}, t2, Dr.Mode.moved(t1), x, env, p, 1n+n, tb, Con{Cd.Frame{f, ws}, gs},
      below.con(f, vs, mk, fs, x, p, ws, gs, d, T.frs.grow(R.Cx.defs(x), r, p, g, fs, R.Cx.frames(x), gs, a)), xs, b, k,
      went.moved(t1, x, 1n+n, went.next(Dr.Mode.goes(o), x, n, w)), (%Equal.sym(Maybe<&2, List<&2, Dr.Sym>>, Dr.Mode.start(Dr.Mode.moved(t1)), None{}, (%framed.start(o) : {Dr.Mode.start(Dr.Mode.moved(t1)) == _ : Maybe<&2, List<&2, Dr.Sym>>}; moved.start(t1))) : R.Kept(_, Con{Dr.Fr{f, vs, mk}, fs}, x, p, 1n+n); Unit{}),
      tasks.moved(t1, r, p, g, (%Equal.sym(List<&2, Nat>, tasks(t1), tasks(o), framed.tasks(o)) : R.Tasks(_, r); tk)),
      plain.moved(t1, x, (%pl : {Dr.Mode.has_plain(t1) == _ : Bool}; framed.plain(o)))))))

# With a value for the frames
# ---------------------------

# the frames of s get the value v after some steps
def val.at(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n),
  +y: Dr.Sym, +t2: Dr.Tab, +p: D.Rho(), +g: R.Grown(r, p), +tb: R.TabOk(t2, x, env, p), +gs: List<&2, Cd.Frame>, +a: Below(fs, x, r, gs), +v: Cd.Val, +b: R.is.defs(x, p, y, v),
  +j: Nat, +k: {R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, +m: R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs))) ->
  R.StOk(Dr.St{Dr.Run.val{y}, fs, t2, Dr.Mode.moved(o)}, x, env, p, 1n+Nat.add(n, j)):
  ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, R.StOk(Dr.St{Dr.Run.val{y}, fs, t2, Dr.Mode.moved(o)}, x, env, p, 1n+Nat.add(n, j)), h,
    _ => _ => w => _ => tk => pl => st.val(y, fs, t2, Dr.Mode.moved(o), x, env, p, 1n+Nat.add(n, j), tb, gs, T.frs.grow(R.Cx.defs(x), r, p, g, fs, R.Cx.frames(x), gs, a), v, b, k,
      went.moved(o, x, 1n+Nat.add(n, j), Kt.le.lt(R.Cx.start(x), 1n+Nat.add(n, j), Kt.le.trans(R.Cx.start(x), n, Nat.add(n, j), went.le(Dr.Mode.goes(o), x, n, w), Kt.le.add(n, j)))), m, tasks.moved(o, r, p, g, tk), plain.moved(o, x, pl)))
