# which pushed frame is the one of the call beside
# ================================================
#
# The machine sees only the names of the frames above the one that waited (Select/forks.bend: Block.sure). A frame with
# such a name is the one of the call beside that Frame.beside finds, for the helper and for the owner.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Native/proofs/alike.bend as A
import ../../Native/proofs/acts.bend as Ac
import ../../Native/proofs/exits.bend as Ex
import ../../Native/proofs/scan.bend as Sc
import ../../Native/proofs/one.bend as On
import ../../Native/proofs/walk.bend as Wa
import ../../Native/proofs/reach.bend as Re
import ../../Native/proofs/waits.bend as Wt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/vals.bend as Vs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../forks.bend as Fo
import ./lanes_calls.bend as C

def P(c: Fl.Code, +g: Nt.Fn) -> Nat:
  Fo.Code.pushes(c, g)

def N(ws: Sc.Ws(), +g: Nt.Fn) -> Nat:
  Fo.Rejoins.count(ws, g)

def One(f: Nt.Fn, g: Nt.Fn) -> Nat:
  Bool.pick(Nat, Nt.Fn.is_eq(f, g), 1n, 0n)

# Numbers
# -------

def le.cancel(a: Nat, -b: Nat, -c: Nat, h: Gc.Le(Nat.add(a, b), Nat.add(a, c))) -> Gc.Le(b, c):
  match a:
    case 0n:
      h
    case 1n+p:
      le.cancel(p, b, c, h)

# a + (b + c) in place of (a + b) + c, on the left and on the right
def le.left(+a: Nat, +b: Nat, +c: Nat, -d: Nat, h: Gc.Le(Nat.add(Nat.add(a, b), c), d)) -> Gc.Le(Nat.add(a, Nat.add(b, c)), d):
  %K.add.assoc(a, b, c) : Gc.Le(_, d)
  h

def le.right(+a: Nat, +b: Nat, +c: Nat, -d: Nat, h: Gc.Le(d, Nat.add(a, Nat.add(b, c)))) -> Gc.Le(d, Nat.add(Nat.add(a, b), c)):
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c)) : Gc.Le(d, _)
  h

def none.of(+p: Nat, +w: Nat, h: Gc.Le(Nat.add(p, w), w)) -> {p == 0n : Nat}:
  K.le.zero(p, le.cancel(w, p, 0n, (%K.add.comm(p, w) : Gc.Le(_, Nat.add(w, 0n)); %Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : Gc.Le(Nat.add(p, w), _); h)))

def add.none(a: Nat, b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> K.P2({a == 0n : Nat}, {b == 0n : Nat}):
  match a:
    case 0n:
      ({==}, h)
    case 1n+(+p):
      K.zero.succ(K.P2({1n+p == 0n : Nat}, {b == 0n : Nat}), Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, h))

# What a scan lists
# -----------------

def Few(-s: Nc.Reads, +p: Nat, +ws: Sc.Ws(), +g: Nt.Fn) -> Data:
  Gc.Le(N(Sc.W(s), g), Nat.add(p, N(ws, g)))

def use.count(b: Bool, -s: Nc.Reads, +ws: Sc.Ws(), +p: Nat, +g: Nt.Fn, h: Few(s, p, ws, g)) -> Few(Nc.Reads.use(b, s, ws), p, ws, g):
  match b:
    case True{}:
      h
    case False{}:
      K.le.right(p, N(ws, g))

def op.count(+b: Bool, m: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Nc.Reads, +ws: Sc.Ws(), +p: Nat, +g: Nt.Fn, h: @+k: Nc.Holes() -> Few(more(k), p, ws, g)) -> Few(Nc.Reads.op(b, m, more, ws), p, ws, g):
  match m:
    case Some{+k}:
      %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.hide(b, more(k))), Sc.W(more(k)), Wt.hide.waits(b, more(k))) : Gc.Le(N(_, g), Nat.add(p, N(ws, g)))
      h(k)
    case None{}:
      K.le.right(p, N(ws, g))

def push.more(+o: Nat, +p: Nat, +w: Nat, -n: Nat, h: Gc.Le(n, Nat.add(p, w))) -> Gc.Le(n, Nat.add(Nat.add(o, p), w)):
  le.right(o, p, w, n, K.le.trans(n, Nat.add(p, w), Nat.add(o, Nat.add(p, w)), h, K.le.right(o, Nat.add(p, w))))

def push.count(s: Nc.Reads, +f: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), +ws: Sc.Ws(), +p: Nat, +g: Nt.Fn, h: Few(s, p, ws, g)) -> Few(Nc.Reads.push(f, as, hs, s, ws), Nat.add(One(f, g), p), ws, g):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      le.right(One(f, g), p, N(ws, g), Nat.add(One(f, g), N(ws, g)), K.le.mono(One(f, g), N(ws, g), Nat.add(p, N(ws, g)), K.le.right(p, N(ws, g))))
    case Nc.Reads{True{}, False{}, +rs}:
      push.more(One(f, g), p, N(ws, g), N(rs, g), h)
    case Nc.Reads{False{}, True{}, +rs}:
      push.more(One(f, g), p, N(ws, g), N(rs, g), h)
    case Nc.Reads{False{}, False{}, +rs}:
      push.more(One(f, g), p, N(ws, g), N(rs, g), h)

def two.count(h: Sc.Ws() -> Nc.Reads, m: Nc.Reads, +ws: Sc.Ws(), +ph: Nat, +pm: Nat, +g: Nt.Fn, ch: @+us: Sc.Ws() -> Few(h(us), ph, us, g), cm: Few(m, pm, ws, g)) -> Few(Nc.Reads.both(h, m), Nat.add(ph, pm), ws, g):
  %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.both(h, m)), Sc.W(h(Sc.W(m))), Wt.both.waits(h, m)) : Gc.Le(N(_, g), Nat.add(Nat.add(ph, pm), N(ws, g)))
  le.right(ph, pm, N(ws, g), N(Sc.W(h(Sc.W(m))), g), K.le.trans(N(Sc.W(h(Sc.W(m))), g), Nat.add(ph, N(Sc.W(m), g)), Nat.add(ph, Nat.add(pm, N(ws, g))), ch(Sc.W(m)), K.le.mono(ph, N(Sc.W(m), g), Nat.add(pm, N(ws, g)), cm)))

def Rest(o: Fl.Code, m: Fl.Code, +n: Nat, +hs: Nc.Holes(), +ws: Sc.Ws()) -> Nc.Reads:
  Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))

# a name is listed at most as often as it is pushed
def scan.count(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +ws: Sc.Ws(), +g: Nt.Fn) -> Few(Nc.Code.scan(c, n, hs, ws), P(c, g), ws, g):
  match c:
    case Fl.Code.push{+f, +as, +d}:
      push.count(Nc.Code.scan(d, n, hs, ws), f, as, hs, ws, P(d, g), g, scan.count(d, n, hs, ws, g))
    case Fl.Code.op{+o, +d}:
      op.count(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), h => Nc.Code.scan(d, 1n+n, h, ws), ws, P(d, g), g, +h => scan.count(d, 1n+n, h, ws, g))
    case Fl.Code.open{+a, +d}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, P(d, g), g, scan.count(d, 2n+n, hs, ws, g))
    case Fl.Code.split{+z, +a, +d}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, P(d, g), g, scan.count(d, 2n+n, hs, ws, g))
    case Fl.Code.unpair{+a, +d}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 3n+n, hs, ws), ws, P(d, g), g, scan.count(d, 3n+n, hs, ws, g))
    case Fl.Code.pair{+z, +a, +d}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, P(d, g), g, scan.count(d, 2n+n, hs, ws, g))
    case Fl.Code.data{+a, +d}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), ws, P(d, g), g, scan.count(d, n, hs, ws, g))
    case Fl.Code.rfl{+a, +d}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), ws, P(d, g), g, scan.count(d, n, hs, ws, g))
    case Fl.Code.norm{+a, +d}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 1n+n, hs, ws), ws, P(d, g), g, scan.count(d, 1n+n, hs, ws, g))
    case Fl.Code.mat{+a, +z, +h, +m}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, Nat.add(P(h, g), P(m, g)), g,
        two.count(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), ws, P(h, g), P(m, g), g, +us => scan.count(h, n, hs, us, g), scan.count(m, n, hs, ws, g)))
    case Fl.Code.more{+a, +h, +m}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, Nat.add(P(h, g), P(m, g)), g,
        two.count(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), ws, P(h, g), P(m, g), g, +us => scan.count(h, n, hs, us, g), scan.count(m, n, hs, ws, g)))
    case Fl.Code.num{+z, +a, +h, +m}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, Nat.add(P(h, g), P(m, g)), g,
        two.count(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), ws, P(h, g), P(m, g), g, +us => scan.count(h, n, hs, us, g), scan.count(m, n, hs, ws, g)))
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      use.count(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, Nat.add(P(h, g), P(m, g)), g,
        two.count(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), ws, P(h, g), P(m, g), g, +us => scan.count(h, n, hs, us, g), scan.count(m, n, hs, ws, g)))
    case Fl.Code.len{+a, +h, +m}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, Nat.add(P(h, g), P(m, g)), g,
        two.count(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), ws, P(h, g), P(m, g), g, +us => scan.count(h, 1n+n, hs, us, g), scan.count(m, n, hs, ws, g)))
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      use.count(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, Nat.add(P(h, g), P(m, g)), g,
        two.count(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), ws, P(h, g), P(m, g), g, +us => scan.count(h, 1n+n, hs, us, g), scan.count(m, n, hs, ws, g)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      use.count(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, Nat.add(P(h, g), P(m, g)), g,
        two.count(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), ws, P(h, g), P(m, g), g, +us => scan.count(h, 1n+n, hs, us, g), scan.count(m, n, hs, ws, g)))
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), Rest(o, m, n, hs, ws)), ws, Nat.add(P(h, g), Nat.add(P(o, g), P(m, g))), g,
        two.count(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), Rest(o, m, n, hs, ws), ws, P(h, g), Nat.add(P(o, g), P(m, g)), g, +us => scan.count(h, Nat.add(r, n), hs, us, g),
          two.count(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws), ws, P(o, g), P(m, g), g, +us => scan.count(o, n, hs, us, g), scan.count(m, n, hs, ws, g))))
    case Fl.Code.ret{_}:
      K.le.refl(N(ws, g))
    case Fl.Code.eval{_}:
      K.le.refl(N(ws, g))
    case Fl.Code.app{_, _, _}:
      K.le.refl(N(ws, g))
    case Fl.Code.apply{_, _, _}:
      K.le.refl(N(ws, g))
    case Fl.Code.jump{_, _}:
      K.le.refl(N(ws, g))
    case Fl.Code.min{_, _}:
      K.le.refl(N(ws, g))
    case Fl.Code.stuck{}:
      K.le.refl(N(ws, g))

# Codes that list each push of a name
# -----------------------------------

# s lists the name g as often as p, besides those of ws
def Full.of(-s: Sc.Ws() -> Nc.Reads, +p: Nat, +g: Nt.Fn) -> Data:
  Hp.Ex(Sc.Ws(), ws => Gc.Le(Nat.add(p, N(ws, g)), N(Sc.W(s(ws)), g)))

def Full(+c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn) -> Data:
  Full.of(ws => Nc.Code.scan(c, n, hs, ws), P(c, g), g)

def Zero(+c: Fl.Code, +g: Nt.Fn) -> Data:
  {P(c, g) == 0n : Nat}

def used(b: Bool, -s: Sc.Ws() -> Nc.Reads, -p: Nat, -g: Nt.Fn, t: A.T(b), h: Full.of(ws => Nc.Reads.use(b, s(ws), ws), p, g)) -> Full.of(s, p, g):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(Full.of(s, p, g), t)

def unused(b: Bool, -s: Sc.Ws() -> Nc.Reads, +p: Nat, +g: Nt.Fn, t: A.F(b), h: Full.of(ws => Nc.Reads.use(b, s(ws), ws), p, g)) -> {p == 0n : Nat}:
  match b:
    case True{}:
      K.ft({p == 0n : Nat}, t)
    case False{}:
      (+ws, le) = h
      none.of(p, N(ws, g), le)

def left.full(h: Sc.Ws() -> Nc.Reads, m: Sc.Ws() -> Nc.Reads, +ph: Nat, +pm: Nat, +g: Nt.Fn, cm: @+us: Sc.Ws() -> Few(m(us), pm, us, g), f: Full.of(ws => Nc.Reads.both(h, m(ws)), Nat.add(ph, pm), g)) -> Full.of(h, ph, g):
  (+ws, le) = f
  (Sc.W(m(ws)), K.le.trans(Nat.add(ph, N(Sc.W(m(ws)), g)), Nat.add(ph, Nat.add(pm, N(ws, g))), N(Sc.W(h(Sc.W(m(ws)))), g), K.le.mono(ph, N(Sc.W(m(ws)), g), Nat.add(pm, N(ws, g)), cm(ws)),
    le.left(ph, pm, N(ws, g), N(Sc.W(h(Sc.W(m(ws)))), g), (%Wt.both.waits(h, m(ws)) : Gc.Le(Nat.add(Nat.add(ph, pm), N(ws, g)), N(_, g)); le))))

def right.full(h: Sc.Ws() -> Nc.Reads, m: Sc.Ws() -> Nc.Reads, +ph: Nat, +pm: Nat, +g: Nt.Fn, ch: @+us: Sc.Ws() -> Few(h(us), ph, us, g), f: Full.of(ws => Nc.Reads.both(h, m(ws)), Nat.add(ph, pm), g)) -> Full.of(m, pm, g):
  (+ws, le) = f
  (ws, le.cancel(ph, Nat.add(pm, N(ws, g)), N(Sc.W(m(ws)), g), K.le.trans(Nat.add(ph, Nat.add(pm, N(ws, g))), N(Sc.W(h(Sc.W(m(ws)))), g), Nat.add(ph, N(Sc.W(m(ws)), g)),
    le.left(ph, pm, N(ws, g), N(Sc.W(h(Sc.W(m(ws)))), g), (%Wt.both.waits(h, m(ws)) : Gc.Le(Nat.add(Nat.add(ph, pm), N(ws, g)), N(_, g)); le)), ch(Sc.W(m(ws))))))

def Full.kid(y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn) -> Data:
  match y:
    case Ac.Kid{+c, +k}:
      Full(c, Nat.add(k, n), hs, g)

def full.move(+x: Ac.Kid, +y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn, e: {Some{x} == Some{y} : Maybe<&2, Ac.Kid>}, h: Full.kid(x, n, hs, g)) -> Full.kid(y, n, hs, g):
  %K.some.inj(Ac.Kid, x, y, e) : Full.kid(_, n, hs, g)
  h

# a cell, with a hole or without: k are the holes after it
def op.full(+o: Fl.Op, +d: Fl.Code, +n: Nat, +hs: Nc.Holes(), +k: Nc.Holes(), +g: Nt.Fn, e: {Nc.Op.holes(o, n, hs) == Some{k} : Maybe<&2, Nc.Holes()>}, h: Full(Fl.Code.op{o, d}, n, hs, g)) -> Full(d, 1n+n, k, g):
  (+ws, le) = h
  (ws, (%Wt.hide.waits(Nc.Op.is_there(o, hs), Nc.Code.scan(d, 1n+n, k, ws)) : Gc.Le(Nat.add(P(d, g), N(ws, g)), N(_, g));
    %e : Gc.Le(Nat.add(P(d, g), N(ws, g)), N(Sc.W(Nc.Reads.op(Nc.Op.is_there(o, hs), _, h0 => Nc.Code.scan(d, 1n+n, h0, ws), ws)), g)); le))

def there.holes(+o: Fl.Op, +n: Nat, +hs: Nc.Holes(), t: A.T(Nc.Op.is_there(o, hs))) -> {Nc.Op.holes(o, n, hs) == Some{hs} : Maybe<&2, Nc.Holes()>}:
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), True{}, t) : {Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hs) == Some{hs} : Maybe<&2, Nc.Holes()>}
  {==}

def cell.holes(+o: Fl.Op, +n: Nat, +hs: Nc.Holes(), t: A.F(Nc.Op.is_there(o, hs)), c: A.T(Nc.Op.is_cell(o))) -> {Nc.Op.holes(o, n, hs) == Some{Con{n, hs}} : Maybe<&2, Nc.Holes()>}:
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, t) : {Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hs) == Some{Con{n, hs}} : Maybe<&2, Nc.Holes()>}
  %Equal.sym(Bool, Nc.Op.is_cell(o), True{}, c) : {Nc.Op.holes.if(False{}, _, n, hs) == Some{Con{n, hs}} : Maybe<&2, Nc.Holes()>}
  {==}

def no.holes(+o: Fl.Op, +n: Nat, +hs: Nc.Holes(), t: A.F(Nc.Op.is_there(o, hs)), c: A.F(Nc.Op.is_cell(o))) -> {Nc.Op.holes(o, n, hs) == None{} : Maybe<&2, Nc.Holes()>}:
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, t) : {Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hs) == None{} : Maybe<&2, Nc.Holes()>}
  %Equal.sym(Bool, Nc.Op.is_cell(o), False{}, c) : {Nc.Op.holes.if(False{}, _, n, hs) == None{} : Maybe<&2, Nc.Holes()>}
  {==}

def op.none(+o: Fl.Op, +d: Fl.Code, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn, e: {Nc.Op.holes(o, n, hs) == None{} : Maybe<&2, Nc.Holes()>}, h: Full(Fl.Code.op{o, d}, n, hs, g)) -> Zero(d, g):
  (+ws, le) = h
  none.of(P(d, g), N(ws, g), (%e : Gc.Le(Nat.add(P(d, g), N(ws, g)), N(Sc.W(Nc.Reads.op(Nc.Op.is_there(o, hs), _, h0 => Nc.Code.scan(d, 1n+n, h0, ws), ws)), g)); le))

# c goes on with y and used no hole
def kid.full(c: Fl.Code, i: Nat, +y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn, +t: A.T(Ac.Head(c, hs)), e: {Ac.Kid.at(c, i) == Some{y} : Maybe<&2, Ac.Kid>}, h0: Full(c, n, hs, g)) -> Full.kid(y, n, hs, g):
  match c i:
    case Fl.Code.op{+o, +d} 0n:
      full.move(Ac.Kid{d, 1n}, y, n, hs, g, e, op.full(o, d, n, hs, hs, g, there.holes(o, n, hs, t), h0))
    case Fl.Code.op{_, _} 1n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.push{_, _, _} _:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.open{+a, +d} 0n:
      full.move(Ac.Kid{d, 2n}, y, n, hs, g, e, used(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 2n+n, hs, ws), P(d, g), g, t, h0))
    case Fl.Code.open{_, _} 1n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.split{+z, +a, +d} 0n:
      full.move(Ac.Kid{d, 2n}, y, n, hs, g, e, used(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 2n+n, hs, ws), P(d, g), g, t, h0))
    case Fl.Code.split{_, _, _} 1n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.unpair{+a, +d} 0n:
      full.move(Ac.Kid{d, 3n}, y, n, hs, g, e, used(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 3n+n, hs, ws), P(d, g), g, t, h0))
    case Fl.Code.unpair{_, _} 1n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.pair{+z, +a, +d} 0n:
      full.move(Ac.Kid{d, 2n}, y, n, hs, g, e, used(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 2n+n, hs, ws), P(d, g), g, t, h0))
    case Fl.Code.pair{_, _, _} 1n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.data{+a, +d} 0n:
      full.move(Ac.Kid{d, 0n}, y, n, hs, g, e, used(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, n, hs, ws), P(d, g), g, t, h0))
    case Fl.Code.data{_, _} 1n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.rfl{+a, +d} 0n:
      full.move(Ac.Kid{d, 0n}, y, n, hs, g, e, used(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, n, hs, ws), P(d, g), g, t, h0))
    case Fl.Code.rfl{_, _} 1n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.norm{+a, +d} 0n:
      full.move(Ac.Kid{d, 1n}, y, n, hs, g, e, used(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 1n+n, hs, ws), P(d, g), g, t, h0))
    case Fl.Code.norm{_, _} 1n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.mat{+a, +z, +h, +m} 0n:
      full.move(Ac.Kid{h, 0n}, y, n, hs, g, e, left.full(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.mat{+a, +z, +h, +m} 1n:
      full.move(Ac.Kid{m, 0n}, y, n, hs, g, e, right.full(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(h, n, hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.mat{_, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.more{+a, +h, +m} 0n:
      full.move(Ac.Kid{h, 0n}, y, n, hs, g, e, left.full(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.more{+a, +h, +m} 1n:
      full.move(Ac.Kid{m, 0n}, y, n, hs, g, e, right.full(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(h, n, hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.more{_, _, _} 2n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.num{+z, +a, +h, +m} 0n:
      full.move(Ac.Kid{h, 0n}, y, n, hs, g, e, left.full(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.num{+z, +a, +h, +m} 1n:
      full.move(Ac.Kid{m, 0n}, y, n, hs, g, e, right.full(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(h, n, hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.num{_, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.test{+z, +a, +b, +h, +m} 0n:
      full.move(Ac.Kid{h, 0n}, y, n, hs, g, e, left.full(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.test{+z, +a, +b, +h, +m} 1n:
      full.move(Ac.Kid{m, 0n}, y, n, hs, g, e, right.full(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(h, n, hs, us, g), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.test{_, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.len{+a, +h, +m} 0n:
      full.move(Ac.Kid{h, 1n}, y, n, hs, g, e, left.full(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.len{+a, +h, +m} 1n:
      full.move(Ac.Kid{m, 0n}, y, n, hs, g, e, right.full(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(h, 1n+n, hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.len{_, _, _} 2n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.at{+a, +k, +i, +h, +m} 0n:
      full.move(Ac.Kid{h, 1n}, y, n, hs, g, e, left.full(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.at{+a, +k, +i, +h, +m} 1n:
      full.move(Ac.Kid{m, 0n}, y, n, hs, g, e, right.full(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(h, 1n+n, hs, us, g), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.at{_, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 0n:
      full.move(Ac.Kid{h, 1n}, y, n, hs, g, e, left.full(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 1n:
      full.move(Ac.Kid{m, 0n}, y, n, hs, g, e, right.full(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(h, g), P(m, g), g, +us => scan.count(h, 1n+n, hs, us, g), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)))
    case Fl.Code.put{_, _, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m} 0n:
      full.move(Ac.Kid{h, r}, y, n, hs, g, e, left.full(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), u => Rest(o, m, n, hs, u), P(h, g), Nat.add(P(o, g), P(m, g)), g, +us => two.count(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, us), us, P(o, g), P(m, g), g, +vs => scan.count(o, n, hs, vs, g), scan.count(m, n, hs, us, g)), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), Rest(o, m, n, hs, ws)), Nat.add(P(h, g), Nat.add(P(o, g), P(m, g))), g, t, h0)))
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m} 1n:
      full.move(Ac.Kid{o, 0n}, y, n, hs, g, e, left.full(u => Nc.Code.scan(o, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(o, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), right.full(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), u => Rest(o, m, n, hs, u), P(h, g), Nat.add(P(o, g), P(m, g)), g, +us => scan.count(h, Nat.add(r, n), hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), Rest(o, m, n, hs, ws)), Nat.add(P(h, g), Nat.add(P(o, g), P(m, g))), g, t, h0))))
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m} 2n:
      full.move(Ac.Kid{m, 0n}, y, n, hs, g, e, right.full(u => Nc.Code.scan(o, n, hs, u), u => Nc.Code.scan(m, n, hs, u), P(o, g), P(m, g), g, +us => scan.count(o, n, hs, us, g), right.full(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), u => Rest(o, m, n, hs, u), P(h, g), Nat.add(P(o, g), P(m, g)), g, +us => scan.count(h, Nat.add(r, n), hs, us, g), used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), Rest(o, m, n, hs, ws)), Nat.add(P(h, g), Nat.add(P(o, g), P(m, g))), g, t, h0))))
    case Fl.Code.arm{_, _, _, _, _, _} 3n+_:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.ret{_} _:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.eval{_} _:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.app{_, _, _} _:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.apply{_, _, _} _:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.jump{_, _} _:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.min{_, _} _:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)
    case Fl.Code.stuck{} _:
      K.none.some(Ac.Kid, Full.kid(y, n, hs, g), y, e)

def Zero.kid(y: Ac.Kid, +g: Nt.Fn) -> Data:
  match y:
    case Ac.Kid{+c, _}:
      Zero(c, g)

def zero.move(+x: Ac.Kid, +y: Ac.Kid, +g: Nt.Fn, e: {Some{x} == Some{y} : Maybe<&2, Ac.Kid>}, h: Zero.kid(x, g)) -> Zero.kid(y, g):
  %K.some.inj(Ac.Kid, x, y, e) : Zero.kid(_, g)
  h

# a code that pushes no g goes on with codes that push none
def kid.zero(c: Fl.Code, i: Nat, +y: Ac.Kid, +g: Nt.Fn, e: {Ac.Kid.at(c, i) == Some{y} : Maybe<&2, Ac.Kid>}, +z0: Zero(c, g)) -> Zero.kid(y, g):
  match c i:
    case Fl.Code.op{+o, +d} 0n:
      zero.move(Ac.Kid{d, 1n}, y, g, e, z0)
    case Fl.Code.op{_, _} 1n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.push{_, _, _} _:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.open{+a, +d} 0n:
      zero.move(Ac.Kid{d, 2n}, y, g, e, z0)
    case Fl.Code.open{_, _} 1n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.split{+z, +a, +d} 0n:
      zero.move(Ac.Kid{d, 2n}, y, g, e, z0)
    case Fl.Code.split{_, _, _} 1n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.unpair{+a, +d} 0n:
      zero.move(Ac.Kid{d, 3n}, y, g, e, z0)
    case Fl.Code.unpair{_, _} 1n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.pair{+z, +a, +d} 0n:
      zero.move(Ac.Kid{d, 2n}, y, g, e, z0)
    case Fl.Code.pair{_, _, _} 1n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.data{+a, +d} 0n:
      zero.move(Ac.Kid{d, 0n}, y, g, e, z0)
    case Fl.Code.data{_, _} 1n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.rfl{+a, +d} 0n:
      zero.move(Ac.Kid{d, 0n}, y, g, e, z0)
    case Fl.Code.rfl{_, _} 1n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.norm{+a, +d} 0n:
      zero.move(Ac.Kid{d, 1n}, y, g, e, z0)
    case Fl.Code.norm{_, _} 1n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.mat{+a, +z, +h, +m} 0n:
      zero.move(Ac.Kid{h, 0n}, y, g, e, K.p2.fst({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.mat{+a, +z, +h, +m} 1n:
      zero.move(Ac.Kid{m, 0n}, y, g, e, K.p2.snd({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.mat{_, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.more{+a, +h, +m} 0n:
      zero.move(Ac.Kid{h, 0n}, y, g, e, K.p2.fst({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.more{+a, +h, +m} 1n:
      zero.move(Ac.Kid{m, 0n}, y, g, e, K.p2.snd({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.more{_, _, _} 2n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.num{+z, +a, +h, +m} 0n:
      zero.move(Ac.Kid{h, 0n}, y, g, e, K.p2.fst({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.num{+z, +a, +h, +m} 1n:
      zero.move(Ac.Kid{m, 0n}, y, g, e, K.p2.snd({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.num{_, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.test{+z, +a, +b, +h, +m} 0n:
      zero.move(Ac.Kid{h, 0n}, y, g, e, K.p2.fst({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.test{+z, +a, +b, +h, +m} 1n:
      zero.move(Ac.Kid{m, 0n}, y, g, e, K.p2.snd({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.test{_, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.len{+a, +h, +m} 0n:
      zero.move(Ac.Kid{h, 1n}, y, g, e, K.p2.fst({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.len{+a, +h, +m} 1n:
      zero.move(Ac.Kid{m, 0n}, y, g, e, K.p2.snd({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.len{_, _, _} 2n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.at{+a, +k, +i, +h, +m} 0n:
      zero.move(Ac.Kid{h, 1n}, y, g, e, K.p2.fst({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.at{+a, +k, +i, +h, +m} 1n:
      zero.move(Ac.Kid{m, 0n}, y, g, e, K.p2.snd({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.at{_, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 0n:
      zero.move(Ac.Kid{h, 1n}, y, g, e, K.p2.fst({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 1n:
      zero.move(Ac.Kid{m, 0n}, y, g, e, K.p2.snd({P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)))
    case Fl.Code.put{_, _, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m} 0n:
      zero.move(Ac.Kid{h, r}, y, g, e, K.p2.fst({P(h, g) == 0n : Nat}, {Nat.add(P(o, g), P(m, g)) == 0n : Nat}, add.none(P(h, g), Nat.add(P(o, g), P(m, g)), z0)))
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m} 1n:
      zero.move(Ac.Kid{o, 0n}, y, g, e, K.p2.fst({P(o, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(o, g), P(m, g), K.p2.snd({P(h, g) == 0n : Nat}, {Nat.add(P(o, g), P(m, g)) == 0n : Nat}, add.none(P(h, g), Nat.add(P(o, g), P(m, g)), z0)))))
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m} 2n:
      zero.move(Ac.Kid{m, 0n}, y, g, e, K.p2.snd({P(o, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(o, g), P(m, g), K.p2.snd({P(h, g) == 0n : Nat}, {Nat.add(P(o, g), P(m, g)) == 0n : Nat}, add.none(P(h, g), Nat.add(P(o, g), P(m, g)), z0)))))
    case Fl.Code.arm{_, _, _, _, _, _} 3n+_:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.ret{_} _:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.eval{_} _:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.app{_, _, _} _:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.apply{_, _, _} _:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.jump{_, _} _:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.min{_, _} _:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)
    case Fl.Code.stuck{} _:
      K.none.some(Ac.Kid, Zero.kid(y, g), y, e)

# the code c uses a hole: nothing is listed behind it, so it pushes no g
def head.zero(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn, t: A.F(Ac.Head(c, hs)), s: A.T(Re.Stops(c)), h0: Full(c, n, hs, g)) -> Zero(c, g):
  match c:
    case Fl.Code.op{+o, +d}:
      op.none(o, d, n, hs, g, no.holes(o, n, hs, t, K.not.t(Nc.Op.is_cell(o), s)), h0)
    case Fl.Code.push{+f, +as, +d}:
      K.ff(Zero(Fl.Code.push{f, as, d}, g), s)
    case Fl.Code.open{+a, +d}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 2n+n, hs, ws), P(d, g), g, t, h0)
    case Fl.Code.split{+z, +a, +d}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 2n+n, hs, ws), P(d, g), g, t, h0)
    case Fl.Code.unpair{+a, +d}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 3n+n, hs, ws), P(d, g), g, t, h0)
    case Fl.Code.pair{+z, +a, +d}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 2n+n, hs, ws), P(d, g), g, t, h0)
    case Fl.Code.data{+a, +d}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, n, hs, ws), P(d, g), g, t, h0)
    case Fl.Code.rfl{+a, +d}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, n, hs, ws), P(d, g), g, t, h0)
    case Fl.Code.norm{+a, +d}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Code.scan(d, 1n+n, hs, ws), P(d, g), g, t, h0)
    case Fl.Code.mat{+a, +z, +h, +m}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)
    case Fl.Code.more{+a, +h, +m}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)
    case Fl.Code.num{+z, +a, +h, +m}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      unused(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)
    case Fl.Code.len{+a, +h, +m}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      unused(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      unused(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nat.add(P(h, g), P(m, g)), g, t, h0)
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(r, n), hs, u), Rest(o, m, n, hs, ws)), Nat.add(P(h, g), Nat.add(P(o, g), P(m, g))), g, t, h0)
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.jump{_, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

# What a code can do
# --------------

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
      Inl{(On.op.nil(o), ({==}, K.or.t(Bool.not(Nc.Op.is_cell(o)))))}
    case Fl.Code.push{+f, +as, +d}:
      Inr{Inr{(f, (as, (d, {==})))}}
    case Fl.Code.open{+a, +d}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.split{+z, +a, +d}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.unpair{+a, +d}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.pair{+z, +a, +d}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.data{+a, +d}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.rfl{+a, +d}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.norm{+a, +d}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.mat{+a, +z, +h, +m}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.more{+a, +h, +m}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.num{+z, +a, +h, +m}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      Inl{(K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(b, Nil{}), On.atom.nil(a), On.atom.nil(b)), ({==}, {==}))}
    case Fl.Code.len{+a, +h, +m}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      Inl{(K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}), Nc.Atom.is_there(i, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(k, Nil{}), On.atom.nil(a), On.atom.nil(k)), On.atom.nil(i)), ({==}, {==}))}
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      Inl{(K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}) && Nc.Atom.is_there(i, Nil{}), Nc.Atom.is_there(x, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}), Nc.Atom.is_there(i, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(k, Nil{}), On.atom.nil(a), On.atom.nil(k)), On.atom.nil(i)), On.atom.nil(x)), ({==}, {==}))}
    case Fl.Code.arm{+a, +z, +r, +h, +o, +m}:
      Inl{(On.atom.nil(a), ({==}, {==}))}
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
