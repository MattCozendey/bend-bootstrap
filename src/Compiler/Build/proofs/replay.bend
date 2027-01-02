# Build: a run of the optimizer that takes its decisions from the log of another one
# ==================================================================================
#
# The optimizer asks its oracle in one place (Chooser.ask), and nothing else looks at
# it. So a run whose oracle is the log of a run with fuel is the same run.

import Base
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
import ../../../Shared/proofs/split.bend as By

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

# FACT: when a run follows its log, and what comes after it too, then both together
def seq(-X: Data, -R: Data, -mk: X -> Dr.World -> Dr.Chooser -> R, -Y: Data, -S: Data, -nk: Y -> Dr.World -> Dr.Chooser -> S, -post: R -> S, -r: R, -g: Dr.Chooser -> R, +lg: Choices(), f: Follows(X, R, mk, r, lg, g),
  next: @+x: X -> @+w: Dr.World -> @+n: Nat -> @+z: Nat -> @+l: Choices() -> Follows(Y, S, nk, post(mk(x, w, With(n, z, l))), l, h => post(mk(x, w, h)))) -> Follows(Y, S, nk, post(r), lg, h => post(g(h))):
  use(X, R, mk, r, lg, g, Follows(Y, S, nk, post(r), lg, h => post(g(h))), f, +cs => +x => +w => +n => +z => +e => t =>
    (%Equal.sym(R, r, mk(x, w, With(n, z, Dr.Choices.rev(cs, lg))), e) : Follows(Y, S, nk, post(_), lg, h => post(g(h)));
     {\{Tuple: +ds => \{Tuple: +y => \{Tuple: +v => \{Tuple: +m => \{Tuple: +k => \{Tuple: +e2 => u => Tuple{then(cs, ds), Tuple{y, Tuple{v, Tuple{m, Tuple{k, Tuple{ (%Equal.sym(Choices(), Dr.Choices.rev(then(cs, ds), lg), Dr.Choices.rev(ds, Dr.Choices.rev(cs, lg)), rev.then(cs, ds, lg)) : {post(mk(x, w, With(n, z, Dr.Choices.rev(cs, lg)))) == nk(y, v, With(m, k, _)) : S}; e2 : {post(mk(x, w, With(n, z, Dr.Choices.rev(cs, lg)))) == nk(y, v, With(m, k, Dr.Choices.rev(then(cs, ds), lg))) : S}), +rest => (%Equal.sym(Choices(), then(then(cs, ds), rest), then(cs, then(ds, rest)), then.assoc(cs, ds, rest)) : {post(g(Told(_, lg))) == nk(y, v, Told(rest, Dr.Choices.rev(then(cs, ds), lg))) : S}; %Equal.sym(Choices(), Dr.Choices.rev(then(cs, ds), lg), Dr.Choices.rev(ds, Dr.Choices.rev(cs, lg)), rev.then(cs, ds, lg)) : {post(g(Told(then(cs, then(ds, rest)), lg))) == nk(y, v, Told(rest, _)) : S}; %Equal.sym(R, g(Told(then(cs, then(ds, rest)), lg)), mk(x, w, Told(then(ds, rest), Dr.Choices.rev(cs, lg))), t(then(ds, rest))) : {post(_) == nk(y, v, Told(rest, Dr.Choices.rev(ds, Dr.Choices.rev(cs, lg)))) : S}; u(rest) : {post(g(Told(then(then(cs, ds), rest), lg))) == nk(y, v, Told(rest, Dr.Choices.rev(then(cs, ds), lg))) : S})}}}}}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @f2: Follows(Y, S, nk, post(mk(x, w, With(n, z, Dr.Choices.rev(cs, lg)))), Dr.Choices.rev(cs, lg), h3 => post(mk(x, w, h3))) -> Follows(Y, S, nk, post(mk(x, w, With(n, z, Dr.Choices.rev(cs, lg)))), lg, h3 => post(g(h3)))}(next(x, w, n, z, Dr.Choices.rev(cs, lg)))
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

def bind.ok(+b: Dr.Bind, -r: Dr.Driven, -g: Dr.Chooser -> Dr.Driven, +lg: Choices(), f: Drives(r, lg, g)) -> Drives(Dr.Driven.bind(b, r), lg, h => Dr.Driven.bind(b, g(h))):
  and.then(x => Dr.Driven.bind(b, x), r, g, lg, f, +c => +w => +n => +z => +l => By.maybe(Fl.Code, c, c2 => Drives(Dr.Driven.bind(b, Dr.Driven{c2, w, With(n, z, l)}), l, h2 => Dr.Driven.bind(b, Dr.Driven{c2, w, h2})), stop(None{}, w, n, z, l), +c0 => stop(Some{Dr.Bind.code(b, c0)}, w, n, z, l)))

def fork.ok(+f: Dr.Fork, +o: Fl.Code, -r: Dr.Driven, -g: Dr.Chooser -> Dr.Driven, -next: Dr.World -> Dr.Chooser -> Dr.Driven, +lg: Choices(), a: Drives(r, lg, g),
  k: @+w: Dr.World -> @+n: Nat -> @+z: Nat -> @+l: Choices() -> Drives(next(w, With(n, z, l)), l, h => next(w, h))) -> Drives(Dr.Driven.fork(f, o, r, next), lg, h => Dr.Driven.fork(f, o, g(h), next)):
  and.then(x => Dr.Driven.fork(f, o, x, next), r, g, lg, a, +c => +w => +n => +z => +l => By.maybe(Fl.Code, c, c2 => Drives(Dr.Driven.fork(f, o, Dr.Driven{c2, w, With(n, z, l)}, next), l, h3 => Dr.Driven.fork(f, o, Dr.Driven{c2, w, h3}, next)), stop(None{}, w, n, z, l), +c0 => and.then(x2 => Dr.Driven.fork.of(f, o, c0, x2), next(w, With(n, z, l)), h3 => next(w, h3), l, k(w, n, z, l), +d => +w1 => +n1 => +z1 => +l1 => By.maybe(Fl.Code, d, d2 => Drives(Dr.Driven.fork.of(f, o, c0, Dr.Driven{d2, w1, With(n1, z1, l1)}), l1, h2 => Dr.Driven.fork.of(f, o, c0, Dr.Driven{d2, w1, h2})), stop(None{}, w1, n1, z1, l1), +d0 => stop(Some{Dr.Fork.code(f, o, c0, d0)}, w1, n1, z1, l1)))))

def jump.ok(w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Chooser -> Dr.Driven, +n: Nat, +z: Nat, +lg: Choices(),
  k: @+c: Fl.Code -> @+w1: Dr.World -> Drives(next(c, w1, With(n, z, lg)), lg, h => next(c, w1, h))) ->
  Drives(Dr.Plain.jump(w, cx, t, c => w1 => next(c, w1, With(n, z, lg))), lg, h => Dr.Plain.jump(w, cx, t, c => w1 => next(c, w1, h))):
  match w:
    case Dr.World{+u, +ms, +td, +a, Some{+p}}:
      k(Dr.Plain.code(cx, p, t), w)
    case Dr.World{+u, +ms, +td, +a, None{}}:
      {\{Dr.Placed: +u2 => +w2 => k(Dr.Plain.code(cx, u2, t), Dr.World.plain(w2, Some{u2})); \{}} : @r2: Dr.Placed -> Drives(Dr.Plain.new(r2, cx, t, c3 => w3 => next(c3, w3, With(n, z, lg))), lg, h3 => Dr.Plain.new(r2, cx, t, c3 => w3 => next(c3, w3, h3)))}(Dr.World.place(w, Dr.Tpl.plain(t)))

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

def shape.ok(r: Maybe<&2, Nat>, -ys: Nat -> Dr.Chooser -> Dr.Driven, -nz: Dr.Chooser -> Dr.Driven, +m: Nat, +z: Nat, +lg: Choices(), y: @+r: Nat -> Drives(ys(r, With(m, z, lg)), lg, h => ys(r, h)), n: Drives(nz(With(m, z, lg)), lg, h => nz(h))) ->
  Drives(Dr.Shape.then(r, r0 => ys(r0, With(m, z, lg)), u => nz(With(m, z, lg))), lg, h => Dr.Shape.then(r, r0 => ys(r0, h), u => nz(h))):
  match r:
    case Some{+r0}:
      By.bool(Nat.is_lt(r0, 16n), b => Drives(Dr.Shape.if(b, r0, r02 => ys(r02, With(m, z, lg)), u2 => nz(With(m, z, lg))), lg, h2 => Dr.Shape.if(b, r0, r02 => ys(r02, h2), u2 => nz(h2))), y(r0), n)
    case None{}:
      n

def hold.ok(r: Dr.Held, +p: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +m: Nat, +z: Nat, +lg: Choices(), ih: @+r: Dr.Acted -> Drives(Dr.Drive.run(p, cx, t, r, With(m, z, lg)), lg, h => Dr.Drive.run(p, cx, t, r, h))) ->
  Drives(Dr.Held.then(r, b => s => w => Dr.Driven.held(b, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), With(m, z, lg)))), lg, h => Dr.Held.then(r, b => s => w => Dr.Driven.held(b, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h)))):
  match r:
    case Dr.Held{+b, +s, +w}:
      match b:
        case Some{+b0}:
          bind.ok(b0, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), With(m, z, lg)), h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), lg, ih(Dr.World.next(cx, s, w)))
        case None{}:
          ih(Dr.World.next(cx, s, w))

# FACT: a block that is made with fuel is made again from its log
def run.ok(n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, r: Dr.Acted, +m: Nat, +z: Nat, +lg: Choices()) -> Drives(Dr.Drive.run(n, cx, t, r, With(m, z, lg)), lg, h => Dr.Drive.run(n, cx, t, r, h)):
  match n r:
    case 0n Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      coded.ok(Dr.End.code(e, ps, cx, w), m, z, lg)
    case 1n+p Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      coded.ok(Dr.End.code(e, ps, cx, w), m, z, lg)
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
      run.ok(p, cx, t, Dr.World.next(cx, s, w), m, z, lg)
    case 1n+(+p) Dr.Acted{Dr.Act.bind{+b, +s}, +w}:
      bind.ok(b, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), With(m, z, lg)), h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), lg, run.ok(p, cx, t, Dr.World.next(cx, s, w), m, z, lg))
    case 1n+(+p) Dr.Acted{Dr.Act.hold{+f, +as, +i, +nd, +s}, +w}:
      hold.ok(Dr.Placed.held(Dr.World.place(w, f), cx, f, as, i, nd, s), p, cx, t, m, z, lg, +r1 => run.ok(p, cx, t, r1, m, z, lg))
    case 1n+(+p) Dr.Acted{Dr.Act.guard{+u, +a, +s}, +w}:
      jump.ok(w, cx, t, c => w2 => h => Dr.Driven.guard(u, a, c, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w2), h)), m, z, lg,
        +c => +w2 => and.then(x2 => Dr.Driven.guard(u, a, c, x2), Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w2), With(m, z, lg)), h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w2), h), lg, run.ok(p, cx, t, Dr.World.next(cx, s, w2), m, z, lg), +c3 => +w3 => +n2 => +z2 => +l => By.maybe(Fl.Code, c3, c2 => Drives(Dr.Driven.guard(u, a, c, Dr.Driven{c2, w3, With(n2, z2, l)}), l, h22 => Dr.Driven.guard(u, a, c, Dr.Driven{c2, w3, h22})), stop(None{}, w3, n2, z2, l), +c0 => stop(Some{Fl.Code.num{u, a, c0, c}}, w3, n2, z2, l))))
    case 1n+(+p) Dr.Acted{Dr.Act.ask{+y, +k, +yes, +no}, +w}:
      {\{True: first(Maybe<&2, Fl.Code>, Dr.Driven, c4 => w4 => h23 => Dr.Driven{c4, w4, h23}, Dr.Drive.run(p, cx, t, Dr.World.next(cx, yes, w), With(Nat.sub(m, 1n), Nat.sub(z, y), Con{Dr.Choice{k, True{}}, lg})), lg, Dr.Choice{k, True{}}, h23 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, yes, w), h23), h23 => Dr.Chosen.go(Dr.Chooser.ask(h23, y, k), yes, no, s => h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h)), run.ok(p, cx, t, Dr.World.next(cx, yes, w), Nat.sub(m, 1n), Nat.sub(z, y), Con{Dr.Choice{k, True{}}, lg}), +cs => told.ok(True{}, k, y, yes, no, s => h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), lg, cs)); \{False: first(Maybe<&2, Fl.Code>, Dr.Driven, c4 => w4 => h23 => Dr.Driven{c4, w4, h23}, Dr.Drive.run(p, cx, t, Dr.World.next(cx, no, w), With(m, z, Con{Dr.Choice{k, False{}}, lg})), lg, Dr.Choice{k, False{}}, h23 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, no, w), h23), h23 => Dr.Chosen.go(Dr.Chooser.ask(h23, y, k), yes, no, s => h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h)), run.ok(p, cx, t, Dr.World.next(cx, no, w), m, z, Con{Dr.Choice{k, False{}}, lg}), +cs => told.ok(False{}, k, y, yes, no, s => h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), lg, cs)); \{}}} : @u2: Bool -> Drives(Dr.Chosen.go(Dr.Chooser.fuel(u2, m, z, y, k, lg), yes, no, s => h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h)), lg, h3 => Dr.Chosen.go(Dr.Chooser.ask(h3, y, k), yes, no, s => h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h)))}(Dr.Oracle.lets(Bool.and(Nat.is_lt(0n, m), Nat.is_le(y, z)), k))
    case 1n+(+p) Dr.Acted{Dr.Act.memo{+s}, +w}:
      run.ok(p, cx, t, Dr.World.recall(s, w), m, z, lg)
    case 1n+(+p) Dr.Acted{Dr.Act.fork{+f, +s, +mm}, +w}:
      fork.ok(f, Fl.Code.stuck{}, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), With(m, z, lg)), h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, mm, w2), h2), lg, run.ok(p, cx, t, Dr.World.next(cx, s, w), m, z, lg),
        +w2 => +m1 => +z1 => +l1 => run.ok(p, cx, t, Dr.World.next(cx, mm, w2), m1, z1, l1))
    case 1n+(+p) Dr.Acted{Dr.Act.shape{+a, +k, +x, +y, +v, +s, +mm, +g}, +w}:
      shape.ok(Dr.Drive.guess(U32.to_nat(400), cx, Dr.St.act(cx, Dr.St.opened(s, y, v, k))), r => h => Dr.Plain.jump(w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, r}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, mm, w2), h2))), h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, g, w), h), m, z, lg,
        +r => jump.ok(w, cx, t, o => w1 => h => Dr.Driven.fork(Dr.Fork.arm{a, k, r}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, mm, w2), h2)), m, z, lg,
          +o => +w1 => fork.ok(Dr.Fork.arm{a, k, r}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), With(m, z, lg)), h => Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, mm, w2), h2), lg, run.ok(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, v, r), w1), m, z, lg),
            +w2 => +m1 => +z1 => +l1 => run.ok(p, cx, t, Dr.World.next(cx, mm, w2), m1, z1, l1))),
        run.ok(p, cx, t, Dr.World.next(cx, g, w), m, z, lg))

# Blocks
# ------

# the run r of some blocks follows its log
def Builds(-r: Dr.Blocks, -lg: Choices(), -g: Dr.Chooser -> Dr.Blocks) -> Type:
  Follows(Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, r, lg, g)

def halt(+bs: Maybe<&2, List<&2, Fl.Block>>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Blocks{bs, w, With(m, z, lg)}, lg, h => Dr.Blocks{bs, w, h}):
  quiet(Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b0 => w0 => h => Dr.Blocks{b0, w0, h}, bs, w, m, z, lg)

def block.at(c: Maybe<&2, Fl.Code>, +t: Dr.Tpl, +f: Nt.Fn, +bs: List<&2, Fl.Block>, -next: List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices(), k: @+bs: List<&2, Fl.Block> -> Builds(next(bs, w, With(m, z, lg)), lg, h => next(bs, w, h))) ->
  Builds(Dr.Driven.block(Dr.Driven{c, w, With(m, z, lg)}, c => Dr.Tpl.block(t, f, c), bs, next), lg, h => Dr.Driven.block(Dr.Driven{c, w, h}, c => Dr.Tpl.block(t, f, c), bs, next)):
  match c:
    case Some{+c0}:
      k(Con{Dr.Tpl.block(t, f, c0), bs})
    case None{}:
      halt(c, w, m, z, lg)

def tpl.ok(+t: Dr.Tpl, +cx: Dr.Ctx, +f: Nt.Fn, +bs: List<&2, Fl.Block>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices(), -next: List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks, k: @+bs: List<&2, Fl.Block> -> @+w: Dr.World -> @+m: Nat -> @+z: Nat -> @+l: Choices() -> Builds(next(bs, w, With(m, z, l)), l, h => next(bs, w, h))) ->
  Builds(Dr.Tpl.run(t, cx, f, bs, w, With(m, z, lg), next), lg, h => Dr.Tpl.run(t, cx, f, bs, w, h, next)):
  seq(Maybe<&2, Fl.Code>, Dr.Driven, c => w => h => Dr.Driven{c, w, h}, Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, r => Dr.Driven.block(r, c => Dr.Tpl.block(t, f, c), bs, next), Dr.Tpl.drive(t, cx, w, With(m, z, lg)), h => Dr.Tpl.drive(t, cx, w, h), lg,
    By.maybe(Dr.St, Dr.Tpl.start(t, cx), s => Drives(Dr.Tpl.drive.of(s, cx, t, w, With(m, z, lg)), lg, h2 => Dr.Tpl.drive.of(s, cx, t, w, h2)), stop(None{}, w, m, z, lg), +s0 => same(Maybe<&2, Fl.Code>, Dr.Driven, c2 => w12 => h2 => Dr.Driven{c2, w12, h2}, Dr.Drive.run(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s0, Dr.World.plain(w, None{})), With(m, z, lg)), Dr.Tpl.drive.of(Some{s0}, cx, t, w, With(m, z, lg)), lg, h2 => Dr.Drive.run(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s0, Dr.World.plain(w, None{})), h2), h2 => Dr.Tpl.drive.of(Some{s0}, cx, t, w, h2), Fr.drive.of(s0, cx, t, w, With(m, z, lg)), h2 => Fr.drive.of(s0, cx, t, w, h2), run.ok(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s0, Dr.World.plain(w, None{})), m, z, lg))), +c => +w1 => +m1 => +z1 => +l1 => block.at(c, t, f, bs, next, w1, m1, z1, l1, +bs2 => k(bs2, w1, m1, z1, l1)))

def todos.ok(td: List<&2, Dr.Todo>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Todos.run(td, cx, bs, w, With(m, z, lg)), lg, h => Dr.Todos.run(td, cx, bs, w, h)):
  match td:
    case Nil{}:
      halt(Some{bs}, w, m, z, lg)
    case Con{Dr.Todo{+u, +t}, +rest}:
      tpl.ok(t, cx, Dr.Ctx.fn(cx, u), bs, w, m, z, lg, bs2 => w2 => h2 => Dr.Todos.run(rest, cx, bs2, w2, h2), +bs2 => +w2 => +m2 => +z2 => +l2 => todos.ok(rest, cx, bs2, w2, m2, z2, l2))

# r: some blocks, and what follows them
def and.build(-post: Dr.Blocks -> Dr.Blocks, -r: Dr.Blocks, -g: Dr.Chooser -> Dr.Blocks, +lg: Choices(), f: Builds(r, lg, g),
  next: @+b: Maybe<&2, List<&2, Fl.Block>> -> @+w: Dr.World -> @+n: Nat -> @+z: Nat -> @+l: Choices() -> Builds(post(Dr.Blocks{b, w, With(n, z, l)}), l, h => post(Dr.Blocks{b, w, h}))) -> Builds(post(r), lg, h => post(g(h))):
  seq(Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, post, r, g, lg, f, next)

def rounds.at(n: Nat, +cx: Dr.Ctx, +u: Nat, b: Maybe<&2, List<&2, Fl.Block>>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Rounds.run(n, cx, u, Dr.Blocks{b, w, With(m, z, lg)}), lg, h => Dr.Rounds.run(n, cx, u, Dr.Blocks{b, w, h})):
  match n b:
    case 0n Some{_}:
      halt(None{}, w, m, z, lg)
    case 0n None{}:
      halt(b, w, m, z, lg)
    case 1n+p None{}:
      halt(b, w, m, z, lg)
    case 1n+(+p) Some{+bs}:
      By.bool(Nat.is_lt(u, Dr.World.count(w)), b2 => Builds(Dr.Rounds.if(b2, bs, w, With(m, z, lg), bs2 => w2 => h2 => Dr.Rounds.run(p, cx, Dr.World.count(w2), Dr.Todos.run(Dr.Todos.new(w2, u), cx, bs2, w2, h2))), lg, h3 => Dr.Rounds.if(b2, bs, w, h3, bs2 => w2 => h2 => Dr.Rounds.run(p, cx, Dr.World.count(w2), Dr.Todos.run(Dr.Todos.new(w2, u), cx, bs2, w2, h2)))), and.build(r => Dr.Rounds.run(p, cx, Dr.World.count(w), r), Dr.Todos.run(Dr.Todos.new(w, u), cx, bs, w, With(m, z, lg)), h => Dr.Todos.run(Dr.Todos.new(w, u), cx, bs, w, h), lg, todos.ok(Dr.Todos.new(w, u), cx, bs, w, m, z, lg), +b1 => +w1 => +m1 => +z1 => +l1 => rounds.at(p, cx, Dr.World.count(w), b1, w1, m1, z1, l1)), halt(Some{bs}, w, m, z, lg))

def rounds.ok(+n: Nat, +cx: Dr.Ctx, +u: Nat, -r: Dr.Blocks, -g: Dr.Chooser -> Dr.Blocks, +lg: Choices(), f: Builds(r, lg, g)) -> Builds(Dr.Rounds.run(n, cx, u, r), lg, h => Dr.Rounds.run(n, cx, u, g(h))):
  and.build(b => Dr.Rounds.run(n, cx, u, b), r, g, lg, f, +b1 => +w1 => +m1 => +z1 => +l1 => rounds.at(n, cx, u, b1, w1, m1, z1, l1))

def first.ok(+t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Tpl.first(t, cx, w, With(m, z, lg)), lg, h => Dr.Tpl.first(t, cx, w, h)):
  tpl.ok(t, cx, Dr.Ctx.fn(cx, 0n), Nil{}, w, m, z, lg, bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}, +bs => +w2 => +m2 => +z2 => +l2 => halt(Some{bs}, w2, m2, z2, l2))

def worker.ok(i: Fc.Info, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Worker.run(i, t, cx, w, With(m, z, lg)), lg, h => Dr.Worker.run(i, t, cx, w, h)):
  match i:
    case Fc.Info{_, _, _, Some{Fc.Arith{+ts, +d}}, _}:
      {\{Dr.Placed: +u => +w2 => halt(Some{[Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(t), Dr.Guards.code(ts, 0n, Fl.Code.jump{Dr.Ctx.fn(cx, u), Dr.Levels.of(Dr.Tpl.count(t), 0n)}, Dr.Does.code(d, Dr.Tpl.count(t)))}]}, w2, m, z, lg); \{}} : @r2: Dr.Placed -> Builds(Dr.Arith.worker(r2, ts, d, cx, Dr.Tpl.count(t), With(m, z, lg)), lg, h3 => Dr.Arith.worker(r2, ts, d, cx, Dr.Tpl.count(t), h3))}(Dr.World.place(w, t))
    case Fc.Info{_, _, _, Some{Fc.Arith.word{_}}, _}:
      first.ok(t, cx, w, m, z, lg)
    case Fc.Info{_, _, _, Some{Fc.Arith.nat{}}, _}:
      first.ok(t, cx, w, m, z, lg)
    case Fc.Info{_, _, _, Some{Fc.Arith.form{_}}, _}:
      first.ok(t, cx, w, m, z, lg)
    case Fc.Info{_, _, _, None{}, _}:
      first.ok(t, cx, w, m, z, lg)

def loop.placed.ok(r: Dr.Placed, +t: Dr.Tpl, +ks: Dr.Kinds(), +cx: Dr.Ctx, +n: Nat, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Loop.placed(r, t, ks, cx, n, With(m, z, lg)), lg, h => Dr.Loop.placed(r, t, ks, cx, n, h)):
  match r:
    case Dr.Placed{+u, +w}:
      {\{Dr.Placed: +v => +w2 => halt(Some{[Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, n, Dr.Kinds.code(ks, 0n, Fl.Code.jump{Dr.Ctx.fn(cx, v), Dr.Levels.of(n, 0n)}, Fl.Code.jump{Dr.Ctx.fn(cx, u), Dr.Levels.of(n, 0n)})}]}, w2, m, z, lg); \{}} : @r2: Dr.Placed -> Builds(Dr.Loop.block(r2, u, ks, cx, n, With(m, z, lg)), lg, h3 => Dr.Loop.block(r2, u, ks, cx, n, h3))}(Dr.World.place(w, t))

def loop.ok(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ks: Dr.Kinds(), +cx: Dr.Ctx, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) -> Builds(Dr.Loop.first(k, ds, ks, cx, w, With(m, z, lg)), lg, h => Dr.Loop.first(k, ds, ks, cx, w, h)):
  loop.placed.ok(Dr.World.place(w, Dr.Loop.tpl(k, ds, ks)), Dr.Loop.plain(k, ds), ks, cx, List.length(&2, Bool, ds), m, z, lg)

def vals.ok(ds: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +m: Nat, +z: Nat, +lg: Choices()) ->
  Builds(Dr.Vals.run(ds, i, k, all, cx, bs, w, With(m, z, lg)), lg, h => Dr.Vals.run(ds, i, k, all, cx, bs, w, h)):
  match ds:
    case Nil{}:
      halt(None{}, w, m, z, lg)
    case Con{+d, Nil{}}:
      halt(Some{Con{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(True{}, k, i, Nil{})}, bs}}, w, m, z, lg)
    case Con{+d, Con{+e, +rest}}:
      tpl.ok(Dr.Def.part(k, d, i, all), cx, Dr.Ctx.fn(cx, i), bs, w, m, z, lg, bs2 => w2 => h2 => Dr.Vals.run(Con{e, rest}, 1n+i, k, all, cx, bs2, w2, h2),
        +bs2 => +w2 => +m2 => +z2 => +l2 => vals.ok(Con{e, rest}, 1n+i, k, all, cx, bs2, w2, m2, z2, l2))
