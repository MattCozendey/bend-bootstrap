# Build: a run of the optimizer that takes its decisions from the log of another one
# ==================================================================================
#
# The optimizer asks its oracle in one place (Chooser.ask), and nothing else looks at
# it. So a run whose oracle is the log of a run with fuel is the same run.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/fast_run.bend as Fr
import ../../../Shared/proofs/nums.bend as Nu

# Lists of choices
# ----------------

def Choices() -> Data:
  List<&2, Dr.Choice>

def then(xs: Choices(), ys: Choices()) -> Choices():
  List.append(&2, Dr.Choice, xs, ys)

def then.assoc(xs: Choices(), +ys: Choices(), +zs: Choices()) -> {then(then(xs, ys), zs) == then(xs, then(ys, zs)) : Choices()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Choices(), Choices(), l => Con{x, l}, then(then(rest, ys), zs), then(rest, then(ys, zs)), then.assoc(rest, ys, zs))

def rev.then(xs: Choices(), +ys: Choices(), +r: Choices()) -> {Dr.Choices.rev(then(xs, ys), r) == Dr.Choices.rev(ys, Dr.Choices.rev(xs, r)) : Choices()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rev.then(rest, ys, Con{x, r})

def rev.rev(xs: Choices(), +a: Choices(), +r: Choices()) -> {Dr.Choices.rev(Dr.Choices.rev(xs, a), r) == Dr.Choices.rev(a, then(xs, r)) : Choices()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rev.rev(rest, Con{x, a}, r)

# Runs
# ----

# choosers after the choices lg: with fuel, and with the choices cs of a log
def With(n: Nat, g: Nat, lg: Choices()) -> Dr.Chooser:
  Dr.Chooser{Dr.Oracle.fuel{n, g}, lg}

def Told(cs: Choices(), lg: Choices()) -> Dr.Chooser:
  Dr.Chooser{Dr.Oracle.log{cs}, lg}

# r: a run with fuel, after the choices lg; g: the same run, from any chooser. It
# made the choices cs, and from a log that starts with them g gives the same. A run
# ends as mk says, with a result and a world
def Follows(-X: Data, -R: Data, -mk: X -> Dr.World -> Dr.Chooser -> R, -r: R, -lg: Choices(), -g: Dr.Chooser -> R) -> Type:
  Sigma<&2, &1, Choices(), cs => Sigma<&2, &1, X, x => Sigma<&2, &1, Dr.World, w => Sigma<&2, &1, Nat, n => Sigma<&2, &1, Nat, z =>
    Sigma<&2, &1, {r == mk(x, w, With(n, z, Dr.Choices.rev(cs, lg))) : R}, _ =>
      @+rest: Choices() -> {g(Told(then(cs, rest), lg)) == mk(x, w, Told(rest, Dr.Choices.rev(cs, lg))) : R}>>>>>>

# what a run that follows its log is good for
def use(-X: Data, -R: Data, -mk: X -> Dr.World -> Dr.Chooser -> R, -r: R, -lg: Choices(), -g: Dr.Chooser -> R, -P: Type, f: Follows(X, R, mk, r, lg, g),
  k: @+cs: Choices() -> @+x: X -> @+w: Dr.World -> @+n: Nat -> @+z: Nat -> @+e: {r == mk(x, w, With(n, z, Dr.Choices.rev(cs, lg))) : R} ->
    (@+rest: Choices() -> {g(Told(then(cs, rest), lg)) == mk(x, w, Told(rest, Dr.Choices.rev(cs, lg))) : R}) -> P) -> P:
  (+cs, (+x, (+w, (+n, (+z, (+e, t)))))) = f
  k(cs, x, w, n, z, e, t)

# the same for a run q that is r, from any chooser
def same(-X: Data, -R: Data, -mk: X -> Dr.World -> Dr.Chooser -> R, -r: R, -q: R, +lg: Choices(), -g: Dr.Chooser -> R, -j: Dr.Chooser -> R, a: {q == r : R}, b: @+h: Dr.Chooser -> {j(h) == g(h) : R}, f: Follows(X, R, mk, r, lg, g)) -> Follows(X, R, mk, q, lg, j):
  (+cs, (+x, (+w, (+n, (+z, (+e, t)))))) = f
  Tuple{cs, Tuple{x, Tuple{w, Tuple{n, Tuple{z, Tuple{
    (%Equal.sym(R, q, r, a) : {_ == mk(x, w, With(n, z, Dr.Choices.rev(cs, lg))) : R}; e),
    +rest => (%Equal.sym(R, j(Told(then(cs, rest), lg)), g(Told(then(cs, rest), lg)), b(Told(then(cs, rest), lg))) : {_ == mk(x, w, Told(rest, Dr.Choices.rev(cs, lg))) : R}; t(rest))}}}}}}

# a run that asks nothing
def quiet(-X: Data, -R: Data, -mk: X -> Dr.World -> Dr.Chooser -> R, +x: X, +w: Dr.World, +n: Nat, +z: Nat, +lg: Choices()) -> Follows(X, R, mk, mk(x, w, With(n, z, lg)), lg, h => mk(x, w, h)):
  Tuple{Nil{}, Tuple{x, Tuple{w, Tuple{n, Tuple{z, Tuple{{==}, +rest => {==}}}}}}}

# a run r that made the choices cs, and then goes on as post says
def seq.two(-X: Data, -R: Data, -mk: X -> Dr.World -> Dr.Chooser -> R, -Y: Data, -S: Data, -nk: Y -> Dr.World -> Dr.Chooser -> S, -post: R -> S, -q: S, -g: Dr.Chooser -> R, +lg: Choices(), +cs: Choices(), +x: X, +w: Dr.World,
  t: @+rest: Choices() -> {g(Told(then(cs, rest), lg)) == mk(x, w, Told(rest, Dr.Choices.rev(cs, lg))) : R}, f: Follows(Y, S, nk, q, Dr.Choices.rev(cs, lg), h => post(mk(x, w, h)))) -> Follows(Y, S, nk, q, lg, h => post(g(h))):
  (+ds, (+y, (+v, (+m, (+k, (+e, u)))))) = f
  Tuple{then(cs, ds), Tuple{y, Tuple{v, Tuple{m, Tuple{k, Tuple{
    (%Equal.sym(Choices(), Dr.Choices.rev(then(cs, ds), lg), Dr.Choices.rev(ds, Dr.Choices.rev(cs, lg)), rev.then(cs, ds, lg)) : {q == nk(y, v, With(m, k, _)) : S}; e
      : {q == nk(y, v, With(m, k, Dr.Choices.rev(then(cs, ds), lg))) : S}),
    +rest => (%Equal.sym(Choices(), then(then(cs, ds), rest), then(cs, then(ds, rest)), then.assoc(cs, ds, rest)) : {post(g(Told(_, lg))) == nk(y, v, Told(rest, Dr.Choices.rev(then(cs, ds), lg))) : S};
      %Equal.sym(Choices(), Dr.Choices.rev(then(cs, ds), lg), Dr.Choices.rev(ds, Dr.Choices.rev(cs, lg)), rev.then(cs, ds, lg)) : {post(g(Told(then(cs, then(ds, rest)), lg))) == nk(y, v, Told(rest, _)) : S};
      %Equal.sym(R, g(Told(then(cs, then(ds, rest)), lg)), mk(x, w, Told(then(ds, rest), Dr.Choices.rev(cs, lg))), t(then(ds, rest))) : {post(_) == nk(y, v, Told(rest, Dr.Choices.rev(ds, Dr.Choices.rev(cs, lg)))) : S};
      u(rest) : {post(g(Told(then(then(cs, ds), rest), lg))) == nk(y, v, Told(rest, Dr.Choices.rev(then(cs, ds), lg))) : S})}}}}}}

# FACT: when a run follows its log, and what comes after it too, then both together
def seq(-X: Data, -R: Data, -mk: X -> Dr.World -> Dr.Chooser -> R, -Y: Data, -S: Data, -nk: Y -> Dr.World -> Dr.Chooser -> S, -post: R -> S, -r: R, -g: Dr.Chooser -> R, +lg: Choices(), f: Follows(X, R, mk, r, lg, g),
  next: @+x: X -> @+w: Dr.World -> @+n: Nat -> @+z: Nat -> @+l: Choices() -> Follows(Y, S, nk, post(mk(x, w, With(n, z, l))), l, h => post(mk(x, w, h)))) -> Follows(Y, S, nk, post(r), lg, h => post(g(h))):
  use(X, R, mk, r, lg, g, Follows(Y, S, nk, post(r), lg, h => post(g(h))), f, +cs => +x => +w => +n => +z => +e => t =>
    (%Equal.sym(R, r, mk(x, w, With(n, z, Dr.Choices.rev(cs, lg))), e) : Follows(Y, S, nk, post(_), lg, h => post(g(h)));
     seq.two(X, R, mk, Y, S, nk, post, post(mk(x, w, With(n, z, Dr.Choices.rev(cs, lg)))), g, lg, cs, x, w, t, next(x, w, n, z, Dr.Choices.rev(cs, lg)))
     : Follows(Y, S, nk, post(r), lg, h => post(g(h)))))

# Acts
# ----

# the run r of one block follows its log
def Drives(-r: Dr.Driven, -lg: Choices(), -g: Dr.Chooser -> Dr.Driven) -> Type:
  Follows(Maybe<&2, Fl.Code>, Dr.Driven, c => w => h => Dr.Driven{c, w, h}, r, lg, g)

def stop(+c: Maybe<&2, Fl.Code>, +w: Dr.World, +n: Nat, +z: Nat, +lg: Choices()) -> Drives(Dr.Driven{c, w, With(n, z, lg)}, lg, h => Dr.Driven{c, w, h}):
  quiet(Maybe<&2, Fl.Code>, Dr.Driven, c0 => w0 => h => Dr.Driven{c0, w0, h}, c, w, n, z, lg)

def and.then(-post: Dr.Driven -> Dr.Driven, -r: Dr.Driven, -g: Dr.Chooser -> Dr.Driven, +lg: Choices(), f: Drives(r, lg, g),
  next: @+c: Maybe<&2, Fl.Code> -> @+w: Dr.World -> @+n: Nat -> @+z: Nat -> @+l: Choices() -> Drives(post(Dr.Driven{c, w, With(n, z, l)}), l, h => post(Dr.Driven{c, w, h}))) -> Drives(post(r), lg, h => post(g(h))):
  seq(Maybe<&2, Fl.Code>, Dr.Driven, c => w => h => Dr.Driven{c, w, h}, Maybe<&2, Fl.Code>, Dr.Driven, c => w => h => Dr.Driven{c, w, h}, post, r, g, lg, f, next)

def coded.ok(r: Dr.Coded, +n: Nat, +z: Nat, +lg: Choices()) -> Drives(Dr.Coded.driven(r, With(n, z, lg)), lg, h => Dr.Coded.driven(r, h)):
  match r:
    case Dr.Coded{+c, +w}:
      stop(c, w, n, z, lg)

def bind.at(+b: Dr.Bind, c: Maybe<&2, Fl.Code>, +w: Dr.World, +n: Nat, +z: Nat, +l: Choices()) -> Drives(Dr.Driven.bind(b, Dr.Driven{c, w, With(n, z, l)}), l, h => Dr.Driven.bind(b, Dr.Driven{c, w, h})):
  match c:
    case Some{+c0}:
      stop(Some{Dr.Bind.code(b, c0)}, w, n, z, l)
    case None{}:
      stop(None{}, w, n, z, l)

def bind.ok(+b: Dr.Bind, -r: Dr.Driven, -g: Dr.Chooser -> Dr.Driven, +lg: Choices(), f: Drives(r, lg, g)) -> Drives(Dr.Driven.bind(b, r), lg, h => Dr.Driven.bind(b, g(h))):
  and.then(x => Dr.Driven.bind(b, x), r, g, lg, f, +c => +w => +n => +z => +l => bind.at(b, c, w, n, z, l))

def held.ok(b: Maybe<&2, Dr.Bind>, -r: Dr.Driven, -g: Dr.Chooser -> Dr.Driven, +lg: Choices(), f: Drives(r, lg, g)) -> Drives(Dr.Driven.held(b, r), lg, h => Dr.Driven.held(b, g(h))):
  match b:
    case Some{+b0}:
      bind.ok(b0, r, g, lg, f)
    case None{}:
      f

def guard.at(+t: Nt.Num, +a: Fl.Atom, +no: Fl.Code, c: Maybe<&2, Fl.Code>, +w: Dr.World, +n: Nat, +z: Nat, +l: Choices()) -> Drives(Dr.Driven.guard(t, a, no, Dr.Driven{c, w, With(n, z, l)}), l, h => Dr.Driven.guard(t, a, no, Dr.Driven{c, w, h})):
  match c:
    case Some{+c0}:
      stop(Some{Fl.Code.num{t, a, c0, no}}, w, n, z, l)
    case None{}:
      stop(None{}, w, n, z, l)

def guard.ok(+t: Nt.Num, +a: Fl.Atom, +no: Fl.Code, -r: Dr.Driven, -g: Dr.Chooser -> Dr.Driven, +lg: Choices(), f: Drives(r, lg, g)) -> Drives(Dr.Driven.guard(t, a, no, r), lg, h => Dr.Driven.guard(t, a, no, g(h))):
  and.then(x => Dr.Driven.guard(t, a, no, x), r, g, lg, f, +c => +w => +n => +z => +l => guard.at(t, a, no, c, w, n, z, l))

def fork.of.at(+f: Dr.Fork, +o: Fl.Code, +c: Fl.Code, d: Maybe<&2, Fl.Code>, +w: Dr.World, +n: Nat, +z: Nat, +l: Choices()) -> Drives(Dr.Driven.fork.of(f, o, c, Dr.Driven{d, w, With(n, z, l)}), l, h => Dr.Driven.fork.of(f, o, c, Dr.Driven{d, w, h})):
  match d:
    case Some{+d0}:
      stop(Some{Dr.Fork.code(f, o, c, d0)}, w, n, z, l)
    case None{}:
      stop(None{}, w, n, z, l)

def fork.at(+f: Dr.Fork, +o: Fl.Code, -next: Dr.World -> Dr.Chooser -> Dr.Driven, c: Maybe<&2, Fl.Code>, +w: Dr.World, +n: Nat, +z: Nat, +l: Choices(), k: Drives(next(w, With(n, z, l)), l, h => next(w, h))) ->
  Drives(Dr.Driven.fork(f, o, Dr.Driven{c, w, With(n, z, l)}, next), l, h => Dr.Driven.fork(f, o, Dr.Driven{c, w, h}, next)):
  match c:
    case Some{+c0}:
      and.then(x => Dr.Driven.fork.of(f, o, c0, x), next(w, With(n, z, l)), h => next(w, h), l, k, +d => +w1 => +n1 => +z1 => +l1 => fork.of.at(f, o, c0, d, w1, n1, z1, l1))
    case None{}:
      stop(None{}, w, n, z, l)

def fork.ok(+f: Dr.Fork, +o: Fl.Code, -r: Dr.Driven, -g: Dr.Chooser -> Dr.Driven, -next: Dr.World -> Dr.Chooser -> Dr.Driven, +lg: Choices(), a: Drives(r, lg, g),
  k: @+w: Dr.World -> @+n: Nat -> @+z: Nat -> @+l: Choices() -> Drives(next(w, With(n, z, l)), l, h => next(w, h))) -> Drives(Dr.Driven.fork(f, o, r, next), lg, h => Dr.Driven.fork(f, o, g(h), next)):
  and.then(x => Dr.Driven.fork(f, o, x, next), r, g, lg, a, +c => +w => +n => +z => +l => fork.at(f, o, next, c, w, n, z, l, k(w, n, z, l)))

# next: what follows a jump to the plain version
def new.ok(r: Dr.Placed, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Chooser -> Dr.Driven, +n: Nat, +z: Nat, +lg: Choices(),
  k: @+c: Fl.Code -> @+w: Dr.World -> Drives(next(c, w, With(n, z, lg)), lg, h => next(c, w, h))) ->
  Drives(Dr.Plain.new(r, cx, t, c => w => next(c, w, With(n, z, lg))), lg, h => Dr.Plain.new(r, cx, t, c => w => next(c, w, h))):
  match r:
    case Dr.Placed{+u, +w}:
      k(Dr.Plain.code(cx, u, t), Dr.World.plain(w, Some{u}))

def jump.ok(~limits: Cfg.Limits, w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Chooser -> Dr.Driven, +n: Nat, +z: Nat, +lg: Choices(),
  k: @+c: Fl.Code -> @+w1: Dr.World -> Drives(next(c, w1, With(n, z, lg)), lg, h => next(c, w1, h))) ->
  Drives(Dr.Plain.jump(~limits, w, cx, t, c => w1 => next(c, w1, With(n, z, lg))), lg, h => Dr.Plain.jump(~limits, w, cx, t, c => w1 => next(c, w1, h))):
  match w:
    case Dr.World{+u, +ms, +td, +a, Some{+p}}:
      k(Dr.Plain.code(cx, p, t), Dr.World{u, ms, td, a, Some{p}})
    case Dr.World{+u, +ms, +td, +a, None{}}:
      new.ok(Dr.World.place(~limits, Dr.World{u, ms, td, a, None{}}, Dr.Tpl.plain(t)), cx, t, next, n, z, lg, k)

# The oracle
# ----------

# a run that asks for x first, gets it, and goes on as f says
def first(-X: Data, -R: Data, -mk: X -> Dr.World -> Dr.Chooser -> R, -r: R, +lg: Choices(), +x: Dr.Choice, -next: Dr.Chooser -> R, -g: Dr.Chooser -> R, f: Follows(X, R, mk, r, Con{x, lg}, next),
  same: @+cs: Choices() -> {g(Told(Con{x, cs}, lg)) == next(Told(cs, Con{x, lg})) : R}) -> Follows(X, R, mk, r, lg, g):
  (+cs, (+c, (+w, (+n, (+z, (+e, t)))))) = f
  Tuple{Con{x, cs}, Tuple{c, Tuple{w, Tuple{n, Tuple{z, Tuple{e,
    +rest => Equal.trans(R, g(Told(Con{x, then(cs, rest)}, lg)), next(Told(then(cs, rest), Con{x, lg})), mk(c, w, Told(rest, Dr.Choices.rev(cs, Con{x, lg}))), same(then(cs, rest)), t(rest))}}}}}}

# what the log of the choice x of k gives
def told.ok(+u: Bool, +k: List<&2, Word(8n)>, +y: Nat, +yes: Dr.St, +no: Dr.St, -next: Dr.St -> Dr.Chooser -> Dr.Driven, +lg: Choices(), +cs: Choices()) ->
  {Dr.Chosen.go(Dr.Chooser.ask(Told(Con{Dr.Choice{k, u}, cs}, lg), y, k), yes, no, next) == Dr.Chosen.go(Dr.Chosen{u, Told(cs, Con{Dr.Choice{k, u}, lg})}, yes, no, next) : Dr.Driven}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Dr.Chosen.go(Dr.Chooser.log(_, u, cs, k, lg), yes, no, next) == Dr.Chosen.go(Dr.Chosen{u, Told(cs, Con{Dr.Choice{k, u}, lg})}, yes, no, next) : Dr.Driven}
  {==}

def ask.if(u: Bool, +k: List<&2, Word(8n)>, +y: Nat, +yes: Dr.St, +no: Dr.St, -next: Dr.St -> Dr.Chooser -> Dr.Driven, +n: Nat, +z: Nat, +lg: Choices(),
  f: @+s: Dr.St -> @+m: Nat -> @+a: Nat -> @+l: Choices() -> Drives(next(s, With(m, a, l)), l, h => next(s, h))) ->
  Drives(Dr.Chosen.go(Dr.Chooser.fuel(u, n, z, y, k, lg), yes, no, next), lg, h => Dr.Chosen.go(Dr.Chooser.ask(h, y, k), yes, no, next)):
  match u:
    case True{}:
      first(Maybe<&2, Fl.Code>, Dr.Driven, c => w => h => Dr.Driven{c, w, h}, next(yes, With(Nat.sub(n, 1n), Nat.sub(z, y), Con{Dr.Choice{k, True{}}, lg})), lg, Dr.Choice{k, True{}}, h => next(yes, h), h => Dr.Chosen.go(Dr.Chooser.ask(h, y, k), yes, no, next),
        f(yes, Nat.sub(n, 1n), Nat.sub(z, y), Con{Dr.Choice{k, True{}}, lg}), +cs => told.ok(True{}, k, y, yes, no, next, lg, cs))
    case False{}:
      first(Maybe<&2, Fl.Code>, Dr.Driven, c => w => h => Dr.Driven{c, w, h}, next(no, With(n, z, Con{Dr.Choice{k, False{}}, lg})), lg, Dr.Choice{k, False{}}, h => next(no, h), h => Dr.Chosen.go(Dr.Chooser.ask(h, y, k), yes, no, next),
        f(no, n, z, Con{Dr.Choice{k, False{}}, lg}), +cs => told.ok(False{}, k, y, yes, no, next, lg, cs))

# FACT: a question with fuel has the answer that its log gives
def ask.ok(+k: List<&2, Word(8n)>, +y: Nat, +yes: Dr.St, +no: Dr.St, -next: Dr.St -> Dr.Chooser -> Dr.Driven, +n: Nat, +z: Nat, +lg: Choices(),
  f: @+s: Dr.St -> @+m: Nat -> @+a: Nat -> @+l: Choices() -> Drives(next(s, With(m, a, l)), l, h => next(s, h))) ->
  Drives(Dr.Chosen.go(Dr.Chooser.ask(With(n, z, lg), y, k), yes, no, next), lg, h => Dr.Chosen.go(Dr.Chooser.ask(h, y, k), yes, no, next)):
  ask.if(Dr.Oracle.lets(Bool.and(Nat.is_lt(0n, n), Nat.is_le(y, z)), k), k, y, yes, no, next, n, z, lg, f)

# The loop
# --------

def small.ok(b: Bool, +r: Nat, -ys: Nat -> Dr.Chooser -> Dr.Driven, -nz: Dr.Chooser -> Dr.Driven, +m: Nat, +z: Nat, +lg: Choices(), y: @+r: Nat -> Drives(ys(r, With(m, z, lg)), lg, h => ys(r, h)), n: Drives(nz(With(m, z, lg)), lg, h => nz(h))) ->
  Drives(Dr.Shape.if(b, r, r0 => ys(r0, With(m, z, lg)), u => nz(With(m, z, lg))), lg, h => Dr.Shape.if(b, r, r0 => ys(r0, h), u => nz(h))):
  match b:
    case True{}:
      y(r)
    case False{}:
      n

def shape.ok(r: Maybe<&2, Nat>, -ys: Nat -> Dr.Chooser -> Dr.Driven, -nz: Dr.Chooser -> Dr.Driven, +m: Nat, +z: Nat, +lg: Choices(), y: @+r: Nat -> Drives(ys(r, With(m, z, lg)), lg, h => ys(r, h)), n: Drives(nz(With(m, z, lg)), lg, h => nz(h))) ->
  Drives(Dr.Shape.then(r, r0 => ys(r0, With(m, z, lg)), u => nz(With(m, z, lg))), lg, h => Dr.Shape.then(r, r0 => ys(r0, h), u => nz(h))):
  match r:
    case Some{+r0}:
      small.ok(Nat.is_lt(r0, Nu.n16()), r0, ys, nz, m, z, lg, y, n)
    case None{}:
      n

def hold.ok(~limits: Cfg.Limits, r: Dr.Held, +p: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +m: Nat, +z: Nat, +lg: Choices(), ih: @+r: Dr.Acted -> Drives(Dr.Drive.run(~limits, p, cx, t, r, With(m, z, lg)), lg, h => Dr.Drive.run(~limits, p, cx, t, r, h))) ->
  Drives(Dr.Held.then(r, b => s => w => Dr.Driven.held(b, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), With(m, z, lg)))), lg, h => Dr.Held.then(r, b => s => w => Dr.Driven.held(b, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h)))):
  match r:
    case Dr.Held{+b, +s, +w}:
      held.ok(b, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), With(m, z, lg)), h => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), lg, ih(Dr.World.next(~limits, cx, s, w)))

# FACT: a block that is made with fuel is made again from its log
def run.ok(~limits: Cfg.Limits, n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, r: Dr.Acted, +m: Nat, +z: Nat, +lg: Choices()) -> Drives(Dr.Drive.run(~limits, n, cx, t, r, With(m, z, lg)), lg, h => Dr.Drive.run(~limits, n, cx, t, r, h)):
  match n r:
    case 0n Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      coded.ok(Dr.End.code(~limits, e, ps, cx, w), m, z, lg)
    case 1n+p Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      coded.ok(Dr.End.code(~limits, e, ps, cx, w), m, z, lg)
    case 0n Dr.Acted{Dr.Act.step{_}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.bind{_, _}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.hold{_, _, _, _, _}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.fork{_, _, _}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.guard{_, _, _}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.shape{_, _, _, _, _, _, _, _}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.ask{_, _, _, _}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.memo{_}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.fields{_}, +w}:
      stop(None{}, w, m, z, lg)
    case 0n Dr.Acted{Dr.Act.fail{}, +w}:
      stop(None{}, w, m, z, lg)
    case 1n+p Dr.Acted{Dr.Act.fields{_}, +w}:
      stop(None{}, w, m, z, lg)
    case 1n+p Dr.Acted{Dr.Act.fail{}, +w}:
      stop(None{}, w, m, z, lg)
    case 1n+(+p) Dr.Acted{Dr.Act.step{+s}, +w}:
      run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), m, z, lg)
    case 1n+(+p) Dr.Acted{Dr.Act.bind{+b, +s}, +w}:
      bind.ok(b, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), With(m, z, lg)), h => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), lg, run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), m, z, lg))
    case 1n+(+p) Dr.Acted{Dr.Act.hold{+f, +as, +i, +nd, +s}, +w}:
      hold.ok(~limits, Dr.Placed.held(Dr.World.place(~limits, w, f), cx, f, as, i, nd, s), p, cx, t, m, z, lg, +r1 => run.ok(~limits, p, cx, t, r1, m, z, lg))
    case 1n+(+p) Dr.Acted{Dr.Act.guard{+u, +a, +s}, +w}:
      jump.ok(~limits, w, cx, t, c => w2 => h => Dr.Driven.guard(u, a, c, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h)), m, z, lg,
        +c => +w2 => guard.ok(u, a, c, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), With(m, z, lg)), h => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h), lg, run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), m, z, lg)))
    case 1n+(+p) Dr.Acted{Dr.Act.ask{+y, +k, +yes, +no}, +w}:
      ask.ok(k, y, yes, no, s => h => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), m, z, lg, +s => +m1 => +z1 => +l1 => run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), m1, z1, l1))
    case 1n+(+p) Dr.Acted{Dr.Act.memo{+s}, +w}:
      run.ok(~limits, p, cx, t, Dr.World.recall(~limits, s, w), m, z, lg)
    case 1n+(+p) Dr.Acted{Dr.Act.fork{+f, +s, +mm}, +w}:
      fork.ok(f, Fl.Code.stuck{}, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), With(m, z, lg)), h => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, mm, w2), h2), lg, run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), m, z, lg),
        +w2 => +m1 => +z1 => +l1 => run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, mm, w2), m1, z1, l1))
    case 1n+(+p) Dr.Acted{Dr.Act.shape{+a, +k, +x, +y, +v, +s, +mm, +g}, +w}:
      shape.ok(Dr.Drive.guess(~limits, Cfg.limit(~Dr.Guess.limit(limits)), cx, Dr.St.act(~limits, cx, Dr.St.opened(s, y, v, k))), r => h => Dr.Plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, r}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, mm, w2), h2))), h => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, g, w), h), m, z, lg,
        +r => jump.ok(~limits, w, cx, t, o => w1 => h => Dr.Driven.fork(Dr.Fork.arm{a, k, r}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, mm, w2), h2)), m, z, lg,
          +o => +w1 => fork.ok(Dr.Fork.arm{a, k, r}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), With(m, z, lg)), h => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, mm, w2), h2), lg, run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), m, z, lg),
            +w2 => +m1 => +z1 => +l1 => run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, mm, w2), m1, z1, l1))),
        run.ok(~limits, p, cx, t, Dr.World.next(~limits, cx, g, w), m, z, lg))

# Blocks
# ------

# the run r of some blocks follows its log
def Builds(-r: Dr.Blocks, -lg: Choices(), -g: Dr.Chooser -> Dr.Blocks) -> Type:
  Follows(Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, r, lg, g)

def halt(+bs: Maybe<&2, List<&2, Fl.Block>>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Blocks{bs, w, With(m, z, lg)}, lg, h => Dr.Blocks{bs, w, h}):
  quiet(Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b0 => w0 => h => Dr.Blocks{b0, w0, h}, bs, w, m, z, lg)

def drive.of.ok(~limits: Cfg.Limits, s: Maybe<&2, Dr.St>, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Drives(Dr.Tpl.drive.of(~limits, s, cx, t, w, With(m, z, lg)), lg, h => Dr.Tpl.drive.of(~limits, s, cx, t, w, h)):
  match s:
    case Some{+s0}:
      same(Maybe<&2, Fl.Code>, Dr.Driven, c => w1 => h => Dr.Driven{c, w1, h}, Dr.Drive.run(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), With(m, z, lg)), Dr.Tpl.drive.of(~limits, Some{s0}, cx, t, w, With(m, z, lg)), lg,
        h => Dr.Drive.run(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), h), h => Dr.Tpl.drive.of(~limits, Some{s0}, cx, t, w, h),
        Fr.drive.of(~limits, s0, cx, t, w, With(m, z, lg)), h => Fr.drive.of(~limits, s0, cx, t, w, h),
        run.ok(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), m, z, lg))
    case None{}:
      stop(None{}, w, m, z, lg)

def block.at(c: Maybe<&2, Fl.Code>, +t: Dr.Tpl, +f: Nt.Fn, +bs: List<&2, Fl.Block>, -next: List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices(), k: @+bs: List<&2, Fl.Block> -> Builds(next(bs, w, With(m, z, lg)), lg, h => next(bs, w, h))) ->
  Builds(Dr.Driven.block(Dr.Driven{c, w, With(m, z, lg)}, c => Dr.Tpl.block(t, f, c), bs, next), lg, h => Dr.Driven.block(Dr.Driven{c, w, h}, c => Dr.Tpl.block(t, f, c), bs, next)):
  match c:
    case Some{+c0}:
      k(Con{Dr.Tpl.block(t, f, c0), bs})
    case None{}:
      halt(None{}, w, m, z, lg)

def tpl.ok(~limits: Cfg.Limits, +t: Dr.Tpl, +cx: Dr.Ctx, +f: Nt.Fn, +bs: List<&2, Fl.Block>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices(), -next: List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks, k: @+bs: List<&2, Fl.Block> -> @+w: Dr.World -> @+m: Nat -> @+z: Nat -> @+l: Choices() -> Builds(next(bs, w, With(m, z, l)), l, h => next(bs, w, h))) ->
  Builds(Dr.Tpl.run(~limits, t, cx, f, bs, w, With(m, z, lg), next), lg, h => Dr.Tpl.run(~limits, t, cx, f, bs, w, h, next)):
  seq(Maybe<&2, Fl.Code>, Dr.Driven, c => w => h => Dr.Driven{c, w, h}, Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, r => Dr.Driven.block(r, c => Dr.Tpl.block(t, f, c), bs, next), Dr.Tpl.drive(~limits, t, cx, w, With(m, z, lg)), h => Dr.Tpl.drive(~limits, t, cx, w, h), lg,
    drive.of.ok(~limits, Dr.Tpl.start(~limits, t, cx), cx, t, w, m, z, lg), +c => +w1 => +m1 => +z1 => +l1 => block.at(c, t, f, bs, next, w1, m1, z1, l1, +bs2 => k(bs2, w1, m1, z1, l1)))

def todos.ok(~limits: Cfg.Limits, td: List<&2, Dr.Todo>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Todos.run(~limits, td, cx, bs, w, With(m, z, lg)), lg, h => Dr.Todos.run(~limits, td, cx, bs, w, h)):
  match td:
    case Nil{}:
      halt(Some{bs}, w, m, z, lg)
    case Con{Dr.Todo{+u, +t}, +rest}:
      tpl.ok(~limits, t, cx, Dr.Ctx.fn(cx, u), bs, w, m, z, lg, bs2 => w2 => h2 => Dr.Todos.run(~limits, rest, cx, bs2, w2, h2), +bs2 => +w2 => +m2 => +z2 => +l2 => todos.ok(~limits, rest, cx, bs2, w2, m2, z2, l2))

# r: some blocks, and what follows them
def and.build(-post: Dr.Blocks -> Dr.Blocks, -r: Dr.Blocks, -g: Dr.Chooser -> Dr.Blocks, +lg: Choices(), f: Builds(r, lg, g),
  next: @+b: Maybe<&2, List<&2, Fl.Block>> -> @+w: Dr.World -> @+n: Nat -> @+z: Nat -> @+l: Choices() -> Builds(post(Dr.Blocks{b, w, With(n, z, l)}), l, h => post(Dr.Blocks{b, w, h}))) -> Builds(post(r), lg, h => post(g(h))):
  seq(Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, post, r, g, lg, f, next)

def more.ok(b: Bool, +bs: List<&2, Fl.Block>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices(), -next: List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks, k: Builds(next(bs, w, With(m, z, lg)), lg, h => next(bs, w, h))) ->
  Builds(Dr.Rounds.if(b, bs, w, With(m, z, lg), next), lg, h => Dr.Rounds.if(b, bs, w, h, next)):
  match b:
    case True{}:
      k
    case False{}:
      halt(Some{bs}, w, m, z, lg)

def rounds.at(~limits: Cfg.Limits, n: Nat, +cx: Dr.Ctx, +u: Nat, b: Maybe<&2, List<&2, Fl.Block>>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Rounds.run(~limits, n, cx, u, Dr.Blocks{b, w, With(m, z, lg)}), lg, h => Dr.Rounds.run(~limits, n, cx, u, Dr.Blocks{b, w, h})):
  match n b:
    case 0n Some{_}:
      halt(None{}, w, m, z, lg)
    case 0n None{}:
      halt(None{}, w, m, z, lg)
    case 1n+p None{}:
      halt(None{}, w, m, z, lg)
    case 1n+(+p) Some{+bs}:
      more.ok(Nat.is_lt(u, Dr.World.count(w)), bs, w, m, z, lg, bs2 => w2 => h2 => Dr.Rounds.run(~limits, p, cx, Dr.World.count(w2), Dr.Todos.run(~limits, Dr.Todos.new(w2, u), cx, bs2, w2, h2)),
        and.build(r => Dr.Rounds.run(~limits, p, cx, Dr.World.count(w), r), Dr.Todos.run(~limits, Dr.Todos.new(w, u), cx, bs, w, With(m, z, lg)), h => Dr.Todos.run(~limits, Dr.Todos.new(w, u), cx, bs, w, h), lg, todos.ok(~limits, Dr.Todos.new(w, u), cx, bs, w, m, z, lg),
          +b1 => +w1 => +m1 => +z1 => +l1 => rounds.at(~limits, p, cx, Dr.World.count(w), b1, w1, m1, z1, l1)))

def rounds.ok(~limits: Cfg.Limits, +n: Nat, +cx: Dr.Ctx, +u: Nat, -r: Dr.Blocks, -g: Dr.Chooser -> Dr.Blocks, +lg: Choices(), f: Builds(r, lg, g)) -> Builds(Dr.Rounds.run(~limits, n, cx, u, r), lg, h => Dr.Rounds.run(~limits, n, cx, u, g(h))):
  and.build(b => Dr.Rounds.run(~limits, n, cx, u, b), r, g, lg, f, +b1 => +w1 => +m1 => +z1 => +l1 => rounds.at(~limits, n, cx, u, b1, w1, m1, z1, l1))

# The first blocks
# ----------------

def arith.ok(r: Dr.Placed, +ts: List<&2, Nt.Num>, +d: Fc.Does, +cx: Dr.Ctx, +n: Nat, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Arith.worker(r, ts, d, cx, n, With(m, z, lg)), lg, h => Dr.Arith.worker(r, ts, d, cx, n, h)):
  match r:
    case Dr.Placed{+u, +w}:
      halt(Some{[Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, n, Dr.Guards.code(ts, 0n, Fl.Code.jump{Dr.Ctx.fn(cx, u), Dr.Levels.of(n, 0n)}, Dr.Does.code(d, n))}]}, w, m, z, lg)

def first.ok(~limits: Cfg.Limits, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Tpl.first(~limits, t, cx, w, With(m, z, lg)), lg, h => Dr.Tpl.first(~limits, t, cx, w, h)):
  tpl.ok(~limits, t, cx, Dr.Ctx.fn(cx, 0n), Nil{}, w, m, z, lg, bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}, +bs => +w2 => +m2 => +z2 => +l2 => halt(Some{bs}, w2, m2, z2, l2))

def worker.ok(~limits: Cfg.Limits, i: Fc.Info, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Worker.run(~limits, i, t, cx, w, With(m, z, lg)), lg, h => Dr.Worker.run(~limits, i, t, cx, w, h)):
  match i:
    case Fc.Info{_, _, _, Some{Fc.Arith{+ts, +d}}, _}:
      arith.ok(Dr.World.place(~limits, w, t), ts, d, cx, Dr.Tpl.count(t), m, z, lg)
    case Fc.Info{_, _, _, Some{Fc.Arith.word{_}}, _}:
      first.ok(~limits, t, cx, w, m, z, lg)
    case Fc.Info{_, _, _, Some{Fc.Arith.nat{}}, _}:
      first.ok(~limits, t, cx, w, m, z, lg)
    case Fc.Info{_, _, _, Some{Fc.Arith.form{_}}, _}:
      first.ok(~limits, t, cx, w, m, z, lg)
    case Fc.Info{_, _, _, None{}, _}:
      first.ok(~limits, t, cx, w, m, z, lg)

# the first block of a loop
def loop.block.ok(r: Dr.Placed, +u: Nat, +ks: Dr.Kinds(), +cx: Dr.Ctx, +n: Nat, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Loop.block(r, u, ks, cx, n, With(m, z, lg)), lg, h => Dr.Loop.block(r, u, ks, cx, n, h)):
  match r:
    case Dr.Placed{+v, +w}:
      halt(Some{[Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, n, Dr.Kinds.code(ks, 0n, Fl.Code.jump{Dr.Ctx.fn(cx, v), Dr.Levels.of(n, 0n)}, Fl.Code.jump{Dr.Ctx.fn(cx, u), Dr.Levels.of(n, 0n)})}]}, w, m, z, lg)

def loop.placed.ok(~limits: Cfg.Limits, r: Dr.Placed, +t: Dr.Tpl, +ks: Dr.Kinds(), +cx: Dr.Ctx, +n: Nat, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Loop.placed(~limits, r, t, ks, cx, n, With(m, z, lg)), lg, h => Dr.Loop.placed(~limits, r, t, ks, cx, n, h)):
  match r:
    case Dr.Placed{+u, +w}:
      loop.block.ok(Dr.World.place(~limits, w, t), u, ks, cx, n, m, z, lg)

def loop.ok(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ks: Dr.Kinds(), +cx: Dr.Ctx, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Loop.first(~limits, k, ds, ks, cx, w, With(m, z, lg)), lg, h => Dr.Loop.first(~limits, k, ds, ks, cx, w, h)):
  loop.placed.ok(~limits, Dr.World.place(~limits, w, Dr.Loop.tpl(k, ds, ks)), Dr.Loop.plain(k, ds), ks, cx, List.length(&2, Bool, ds), m, z, lg)

def vals.ok(~limits: Cfg.Limits, ds: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) ->
  Builds(Dr.Vals.run(~limits, ds, i, k, all, cx, bs, w, With(m, z, lg)), lg, h => Dr.Vals.run(~limits, ds, i, k, all, cx, bs, w, h)):
  match ds:
    case Nil{}:
      halt(None{}, w, m, z, lg)
    case Con{+d, Nil{}}:
      halt(Some{Con{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(True{}, k, i, Nil{})}, bs}}, w, m, z, lg)
    case Con{+d, Con{+e, +rest}}:
      tpl.ok(~limits, Dr.Def.part(k, d, i, all), cx, Dr.Ctx.fn(cx, i), bs, w, m, z, lg, bs2 => w2 => h2 => Dr.Vals.run(~limits, Con{e, rest}, 1n+i, k, all, cx, bs2, w2, h2),
        +bs2 => +w2 => +m2 => +z2 => +l2 => vals.ok(~limits, Con{e, rest}, 1n+i, k, all, cx, bs2, w2, m2, z2, l2))
