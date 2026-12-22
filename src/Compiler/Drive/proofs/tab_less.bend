# Drive: names that stand for more
# ================================
#
# p says less than q (Less) when each name that stands for a value in p stands for the
# same one in q. A table that grows, and a hole whose value becomes known, are both so.
# What a symbol, a node, a frame or a state stands for stays.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K

def Less(p: D.Rho(), q: D.Rho()) -> Data:
  match p q:
    case Nil{} _:
      Unit
    case Con{None{}, r} Con{_, s}:
      Less(r, s)
    case Con{Some{v}, r} Con{w, s}:
      R.P2(R.Is(w, v), Less(r, s))
    case Con{_, _} Nil{}:
      Empty

def less.refl(p: D.Rho()) -> Less(p, p):
  match p:
    case Nil{}:
      Unit{}
    case Con{None{}, r}:
      less.refl(r)
    case Con{Some{_}, r}:
      ({==}, less.refl(r))

# more names
def less.append(r: D.Rho(), -q: D.Rho()) -> Less(r, List.append(&2, Maybe<&2, Cd.Val>, r, q)):
  match r:
    case Nil{}:
      Unit{}
    case Con{None{}, s}:
      less.append(s, q)
    case Con{Some{_}, s}:
      ({==}, less.append(s, q))

def less.grown(+r: D.Rho(), -p: D.Rho(), g: R.Grown(r, p)) -> Less(r, p):
  (q, e) = g
  %Equal.sym(D.Rho(), p, List.append(&2, Maybe<&2, Cd.Val>, r, q), e) : Less(r, _)
  less.append(r, q)

def less.at(p: D.Rho(), q: D.Rho(), i: Nat, -v: Cd.Val, l: Less(p, q), h: R.Is(D.Rho.at(p, i), v)) -> R.Is(D.Rho.at(q, i), v):
  match p q i:
    case Nil{} _ _:
      K.no(R.Is(D.Rho.at(q, i), v), v, h)
    case Con{None{}, r} Con{w, s} 0n:
      K.no(R.Is(w, v), v, h)
    case Con{None{}, r} Con{_, s} 1n+j:
      less.at(r, s, j, v, l, h)
    case Con{Some{u}, r} Con{w, s} 0n:
      (e, _) = l
      Equal.trans(Maybe<&2, Cd.Val>, w, Some{u}, Some{v}, e, h)
    case Con{Some{u}, r} Con{_, s} 1n+j:
      (_, m) = l
      less.at(r, s, j, v, m, h)
    case Con{_, _} Nil{} _:
      Empty.absurd(R.Is(None{}, v), l)

def less.trans(p: D.Rho(), q: D.Rho(), r: D.Rho(), l: Less(p, q), m: Less(q, r)) -> Less(p, r):
  match p q r:
    case Nil{} _ _:
      Unit{}
    case Con{None{}, p1} Con{None{}, q1} Con{_, r1}:
      less.trans(p1, q1, r1, l, m)
    case Con{None{}, p1} Con{Some{_}, q1} Con{_, r1}:
      (_, m1) = m
      less.trans(p1, q1, r1, l, m1)
    case Con{None{}, p1} Con{None{}, q1} Nil{}:
      Empty.absurd(Less(p, Nil{}), m)
    case Con{None{}, p1} Con{Some{_}, q1} Nil{}:
      Empty.absurd(Less(p, Nil{}), m)
    case Con{Some{v}, p1} Con{None{}, q1} _:
      (e, _) = l
      K.no(Less(p, r), v, e)
    case Con{Some{v}, p1} Con{Some{u}, q1} Con{w, r1}:
      (e, l1) = l
      (f, m1) = m
      (Equal.trans(Maybe<&2, Cd.Val>, w, Some{u}, Some{v}, f, e), less.trans(p1, q1, r1, l1, m1))
    case Con{Some{v}, p1} Con{Some{u}, q1} Nil{}:
      Empty.absurd(Less(p, Nil{}), m)
    case Con{None{}, _} Nil{} _:
      Empty.absurd(Less(p, r), l)
    case Con{Some{_}, _} Nil{} _:
      Empty.absurd(Less(p, r), l)

# Symbols
# -------

def con.none(-y: Cd.Val) -> {Cd.Atom.vals.con(Some{y}, None{}) == None{} : Maybe<&2, Cd.Val>}:
  {==}

def sym(+kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: Less(p, q), s: Dr.Sym, -v: Cd.Val, h: R.Is(D.Sym.den(kd, p, s), v)) -> R.Is(D.Sym.den(kd, q, s), v):
  match s:
    case Dr.Sym.nam{i}:
      less.at(p, q, i, v, l, h)
    case Dr.Sym.imm{_}:
      h
    case Dr.Sym.con{+a, +b}:
      K.lift2(m => n => Cd.Atom.vals.con(m, n), D.Sym.den(kd, p, a), D.Sym.den(kd, p, b), D.Sym.den(kd, q, a), D.Sym.den(kd, q, b), v, y => {==}, y => {==},
        y => e => sym(kd, p, q, l, a, y, e), y => e => sym(kd, p, q, l, b, y, e), h)

def syms(+kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: Less(p, q), ss: List<&2, Dr.Sym>, -v: Cd.Val, h: R.Is(D.Syms.den(kd, p, ss), v)) -> R.Is(D.Syms.den(kd, q, ss), v):
  match ss:
    case Nil{}:
      h
    case Con{+s, +rest}:
      K.lift2(m => n => Cd.Atom.vals.con(m, n), D.Sym.den(kd, p, s), D.Syms.den(kd, p, rest), D.Sym.den(kd, q, s), D.Syms.den(kd, q, rest), v, y => {==}, y => {==},
        y => e => sym(kd, p, q, l, s, y, e), y => e => syms(kd, p, q, l, rest, y, e), h)

# Nodes
# -----

def node(+kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: Less(p, q), nd: Dr.Node, -v: Cd.Val, h: R.Is(D.Node.den(kd, p, nd), v)) -> R.Is(D.Node.den(kd, q, nd), v):
  match nd:
    case Dr.Node.tup{k, +a, +b}:
      K.lift2(m => n => D.Pair.den(k, m, n), D.Sym.den(kd, p, a), D.Sym.den(kd, p, b), D.Sym.den(kd, q, a), D.Sym.den(kd, q, b), v, y => {==}, y => {==},
        y => e => sym(kd, p, q, l, a, y, e), y => e => sym(kd, p, q, l, b, y, e), h)
    case Dr.Node.row{Con{+a, +as}}:
      K.lift(m => D.Row.den(m), D.Syms.den(kd, p, Con{a, as}), D.Syms.den(kd, q, Con{a, as}), v, {==}, y => e => syms(kd, p, q, l, Con{a, as}, y, e), h)
    case Dr.Node.row{Nil{}}:
      h
    case Dr.Node.ctor{k, +as}:
      K.lift(m => D.Ctor.den(k, m), D.Syms.den(kd, p, as), D.Syms.den(kd, q, as), v, {==}, y => e => syms(kd, p, q, l, as, y, e), h)
    case Dr.Node.fun{d, f, +vs}:
      K.lift(m => D.Val.map(m, xs => Cd.Val.fun{d, f, xs}), D.Syms.den(kd, p, vs), D.Syms.den(kd, q, vs), v, {==}, y => e => syms(kd, p, q, l, vs, y, e), h)
    case Dr.Node.pap{k, d, +x}:
      K.lift(m => D.Val.map(m, xs => Cd.Val.pap{k, d, xs}), D.Sym.den(kd, p, x), D.Sym.den(kd, q, x), v, {==}, y => e => sym(kd, p, q, l, x, y, e), h)
    case Dr.Node.exp{f, +vs}:
      K.lift(m => D.Val.map(m, xs => Cd.Val.exp{f, xs}), D.Syms.den(kd, p, vs), D.Syms.den(kd, q, vs), v, {==}, y => e => syms(kd, p, q, l, vs, y, e), h)
    case Dr.Node.any{}:
      h
    case Dr.Node.norm{_}:
      h
    case Dr.Node.view{_, _}:
      h
    case Dr.Node.two{_, _, _}:
      h
    case Dr.Node.part{_, _, _}:
      h
    case Dr.Node.rest{_, _}:
      h
    case Dr.Node.tail{_, _, _}:
      h
    case Dr.Node.open{_}:
      h
    case Dr.Node.prim{_, _, _}:
      h
    case Dr.Node.pick{_, _, _, _, _}:
      h

# Frames
# ------

def FramesAre(-m: Maybe<&2, List<&2, Cd.Frame>>, -gs: List<&2, Cd.Frame>) -> Data:
  {m == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}

def cons(-f: Cd.Code, m: Maybe<&2, Cd.Val>, n: Maybe<&2, List<&2, Cd.Frame>>, -m2: Maybe<&2, Cd.Val>, -n2: Maybe<&2, List<&2, Cd.Frame>>, -gs: List<&2, Cd.Frame>,
  f1: @y: Cd.Val -> R.Is(m, y) -> R.Is(m2, y), f2: @hs: List<&2, Cd.Frame> -> FramesAre(n, hs) -> FramesAre(n2, hs), h: FramesAre(D.Frame.cons(f, m, n), gs)) -> FramesAre(D.Frame.cons(f, m2, n2), gs):
  match m n:
    case Some{+y} Some{+hs}:
      %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{y}, f1(y, {==})) : FramesAre(D.Frame.cons(f, _, n2), gs)
      %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, n2, Some{hs}, f2(hs, {==})) : FramesAre(D.Frame.cons(f, Some{y}, _), gs)
      h
    case Some{_} None{}:
      K.none.some(List<&2, Cd.Frame>, FramesAre(D.Frame.cons(f, m2, n2), gs), gs, h)
    case None{} _:
      K.none.some(List<&2, Cd.Frame>, FramesAre(D.Frame.cons(f, m2, n2), gs), gs, h)

def frs(+kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: Less(p, q), fs: List<&2, Dr.Fr>, +kf: List<&2, Cd.Frame>, -gs: List<&2, Cd.Frame>, h: FramesAre(D.Frs.den(kd, p, fs, kf), gs)) ->
  FramesAre(D.Frs.den(kd, q, fs, kf), gs):
  match fs:
    case Nil{}:
      h
    case Con{Dr.Fr{+f, +vs, _}, +rest}:
      cons(f, D.Syms.den(kd, p, vs), D.Frs.den(kd, p, rest, kf), D.Syms.den(kd, q, vs), D.Frs.den(kd, q, rest, kf), gs,
        y => e => syms(kd, p, q, l, vs, y, e), hs => e => frs(kd, p, q, l, rest, kf, hs, e), h)

# Places
# ------

def StepIs(-m: Maybe<&2, Cd.Step>, -s: Cd.Step) -> Data:
  {m == Some{s} : Maybe<&2, Cd.Step>}

def no.step(-G: Type, -s: Cd.Step, h: StepIs(None{}, s)) -> G:
  K.none.some(Cd.Step, G, s, h)

def step(-F: Cd.Val -> Cd.Step, m: Maybe<&2, Cd.Val>, -m2: Maybe<&2, Cd.Val>, -s: Cd.Step, f: @y: Cd.Val -> R.Is(m, y) -> R.Is(m2, y), h: StepIs(D.Step.map(m, F), s)) -> StepIs(D.Step.map(m2, F), s):
  match m:
    case Some{+y}:
      %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{y}, f(y, {==})) : StepIs(D.Step.map(_, F), s)
      h
    case None{}:
      no.step(StepIs(D.Step.map(m2, F), s), s, h)

def step2(-F: Cd.Val -> Cd.Val -> Cd.Step, m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -m2: Maybe<&2, Cd.Val>, -n2: Maybe<&2, Cd.Val>, -s: Cd.Step, f: @y: Cd.Val -> R.Is(m, y) -> R.Is(m2, y),
  g: @y: Cd.Val -> R.Is(n, y) -> R.Is(n2, y), h: StepIs(D.Step.map2(m, n, F), s)) -> StepIs(D.Step.map2(m2, n2, F), s):
  match m n:
    case Some{+y} Some{+z}:
      %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{y}, f(y, {==})) : StepIs(D.Step.map2(_, n2, F), s)
      %Equal.sym(Maybe<&2, Cd.Val>, n2, Some{z}, g(z, {==})) : StepIs(D.Step.map2(Some{y}, _, F), s)
      h
    case Some{_} None{}:
      no.step(StepIs(D.Step.map2(m2, n2, F), s), s, h)
    case None{} _:
      no.step(StepIs(D.Step.map2(m2, n2, F), s), s, h)

def run(r: Dr.Run, +kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: Less(p, q), +kf: List<&2, Cd.Frame>, -s: Cd.Step, h: StepIs(D.Run.pos(r, kd, p, kf), s)) -> StepIs(D.Run.pos(r, kd, q, kf), s):
  match r:
    case Dr.Run.code{c, +e}:
      step(xs => Cd.Step.next{Cd.State{c, xs, kf}}, D.Syms.den(kd, p, e), D.Syms.den(kd, q, e), s, y => i => syms(kd, p, q, l, e, y, i), h)
    case Dr.Run.val{+x}:
      step(v => Cd.Step.ret(v, kf), D.Sym.den(kd, p, x), D.Sym.den(kd, q, x), s, y => i => sym(kd, p, q, l, x, y, i), h)
    case Dr.Run.app{d, +f, +x}:
      step2(g => y => Cd.Step.app(kd, d, g, y, kf), D.Sym.den(kd, p, f), D.Sym.den(kd, p, x), D.Sym.den(kd, q, f), D.Sym.den(kd, q, x), s,
        y => i => sym(kd, p, q, l, f, y, i), y => i => sym(kd, p, q, l, x, y, i), h)
    case Dr.Run.args{k, +a}:
      step(xs => Cd.Step.call(Cd.Def.find(kd, k), xs, kf), D.Sym.den(kd, p, a), D.Sym.den(kd, q, a), s, y => i => sym(kd, p, q, l, a, y, i), h)

# what a place on some frames says
def then.use(m: Maybe<&2, List<&2, Cd.Frame>>, -F: List<&2, Cd.Frame> -> Maybe<&2, Cd.Step>, -s: Cd.Step, -G: Data, h: StepIs(D.Frames.then(m, F), s),
  f: @+gs: List<&2, Cd.Frame> -> FramesAre(m, gs) -> StepIs(F(gs), s) -> G) -> G:
  match m:
    case Some{+gs}:
      f(gs, {==}, h)
    case None{}:
      no.step(G, s, h)

def then.mk(-m: Maybe<&2, List<&2, Cd.Frame>>, -F: List<&2, Cd.Frame> -> Maybe<&2, Cd.Step>, -s: Cd.Step, -gs: List<&2, Cd.Frame>, e: FramesAre(m, gs), h: StepIs(F(gs), s)) -> StepIs(D.Frames.then(m, F), s):
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, m, Some{gs}, e) : StepIs(D.Frames.then(_, F), s)
  h

# the same place, with names that stand for more
def pos(r: Dr.Run, +fs: List<&2, Dr.Fr>, -t: Dr.Tab, -t2: Dr.Tab, -o: Dr.Mode, -o2: Dr.Mode, +kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: Less(p, q), +kf: List<&2, Cd.Frame>, -s: Cd.Step,
  h: StepIs(D.St.pos(Dr.St{r, fs, t, o}, kd, p, kf), s)) -> StepIs(D.St.pos(Dr.St{r, fs, t2, o2}, kd, q, kf), s):
  then.use(D.Frs.den(kd, p, fs, kf), gs => D.Run.pos(r, kd, p, gs), s, StepIs(D.St.pos(Dr.St{r, fs, t2, o2}, kd, q, kf), s), h,
    gs => e => i => then.mk(D.Frs.den(kd, q, fs, kf), g => D.Run.pos(r, kd, q, g), s, gs, frs(kd, p, q, l, fs, kf, gs, e), run(r, kd, p, q, l, gs, s, i)))
