# What the test on the code says
# ==============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./acts.bend as Ac

def Ws() -> Data:
  List<&2, Nc.Rejoin>

def There(s: Nc.Reads) -> Bool:
  match s:
    case Nc.Reads{t, _, _}:
      t

def Calls(s: Nc.Reads) -> Bool:
  match s:
    case Nc.Reads{_, c, _}:
      c

def W(s: Nc.Reads) -> Ws():
  Nc.Reads.waits(s)

def beside.there(s: Nc.Reads, h: A.T(Nc.Reads.is_beside(s))) -> A.T(There(s)):
  match s:
    case Nc.Reads{+t, +c, _}:
      K.and.l(t, c, h)

def use.there(b: Bool, -s: Nc.Reads, -ws: Ws(), h: A.T(There(Nc.Reads.use(b, s, ws)))) -> K.P2(A.T(b), A.T(There(s))):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      K.ff(K.P2(A.T(False{}), A.T(There(s))), h)

def hide.there(s: Nc.Reads, h: A.T(There(Nc.Reads.hide(True{}, s)))) -> A.T(There(s)):
  match s:
    case Nc.Reads{_, _, _}:
      h

def hide.not(-G: Type, s: Nc.Reads, h: A.T(There(Nc.Reads.hide(False{}, s)))) -> G:
  match s:
    case Nc.Reads{_, _, _}:
      K.ff(G, h)

def op.there(b: Bool, c: Bool, +n: Nat, +hs: Nc.Holes(), more: Nc.Holes() -> Nc.Reads, -ws: Ws(), h: A.T(There(Nc.Reads.op(b, Nc.Op.holes.if(b, c, n, hs), more, ws)))) ->
  K.P2(A.T(b), A.T(There(more(hs)))):
  match b c:
    case True{} True{}:
      ({==}, hide.there(more(hs), h))
    case True{} False{}:
      ({==}, hide.there(more(hs), h))
    case False{} True{}:
      hide.not(K.P2(A.T(False{}), A.T(There(more(hs)))), more(Con{n, hs}), h)
    case False{} False{}:
      K.ff(K.P2(A.T(False{}), A.T(There(more(hs)))), h)

def push.there(s: Nc.Reads, -g: Nt.Fn, +as: List<&2, Fl.Atom>, +hs: Nc.Holes(), -ws: Ws(), h: A.T(There(Nc.Reads.push(g, as, hs, s, ws)))) -> K.P2(A.T(Nc.Atoms.are_there(as, hs)), A.T(There(s))):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      (h, {==})
    case Nc.Reads{True{}, False{}, _}:
      (h, {==})
    case Nc.Reads{False{}, True{}, _}:
      K.ff(K.P2(A.T(Nc.Atoms.are_there(as, hs)), A.T(False{})), h)
    case Nc.Reads{False{}, False{}, _}:
      K.ff(K.P2(A.T(Nc.Atoms.are_there(as, hs)), A.T(False{})), h)

def join.there(+t: Bool, -c: Bool, s: Nc.Reads, h: A.T(There(Nc.Reads.join(t, c, s)))) -> K.P2(A.T(t), A.T(There(s))):
  match s:
    case Nc.Reads{+t2, _, _}:
      +e = h
      (K.and.l(t, t2, e), K.and.r(t, t2, e))

# m, and h on the frames of m
def Both(-h: Ws() -> Nc.Reads, m: Nc.Reads) -> Data:
  K.P2(A.T(There(m)), A.Ex(Ws(), ws => A.T(There(h(ws)))))

def both.go(-h: Ws() -> Nc.Reads, -t: Bool, +ws: Ws(), g: K.P2(A.T(t), A.T(There(h(ws))))) -> K.P2(A.T(t), A.Ex(Ws(), us => A.T(There(h(us))))):
  (a, b) = g
  (a, (ws, b))

def both.there(h: Ws() -> Nc.Reads, m: Nc.Reads, g: A.T(There(Nc.Reads.both(h, m)))) -> Both(h, m):
  match m:
    case Nc.Reads{+t, +c, +ws}:
      both.go(h, t, ws, join.there(t, c, h(ws), g))

def Seen(+c: Fl.Code, +hs: Nc.Holes()) -> Type:
  @+n: Nat -> @+ws: Ws() -> A.T(There(Nc.Code.scan(c, n, hs, ws))) -> Ac.Sees(c, hs)

def one.sees(-b: Bool, +d: Fl.Code, +hs: Nc.Holes(), +n: Nat, +ws: Ws(), g: K.P2(A.T(b), A.T(There(Nc.Code.scan(d, n, hs, ws)))), f: Seen(d, hs)) -> K.P2(A.T(b), Ac.Sees(d, hs)):
  (t, r) = g
  (t, f(n, ws, r))

def both.sees(+h: Fl.Code, +m: Fl.Code, +hs: Nc.Holes(), +i: Nat, +j: Nat, +ws: Ws(), g: Both(r => Nc.Code.scan(h, i, hs, r), Nc.Code.scan(m, j, hs, ws)), fh: Seen(h, hs), fm: Seen(m, hs)) ->
  K.P2(Ac.Sees(h, hs), Ac.Sees(m, hs)):
  (x, y) = g
  (+us, z) = y
  (fh(i, us, z), fm(j, ws, x))

def two.sees(-b: Bool, +h: Fl.Code, +m: Fl.Code, +hs: Nc.Holes(), +i: Nat, +j: Nat, +ws: Ws(), g: K.P2(A.T(b), A.T(There(Nc.Reads.both(r => Nc.Code.scan(h, i, hs, r), Nc.Code.scan(m, j, hs, ws))))),
  fh: Seen(h, hs), fm: Seen(m, hs)) -> K.P2(A.T(b), K.P2(Ac.Sees(h, hs), Ac.Sees(m, hs))):
  (t, r) = g
  (t, both.sees(h, m, hs, i, j, ws, both.there(r0 => Nc.Code.scan(h, i, hs, r0), Nc.Code.scan(m, j, hs, ws), r), fh, fm))

def Arm(+o: Fl.Code, +m: Fl.Code, +hs: Nc.Holes(), +n: Nat, +ws: Ws()) -> Nc.Reads:
  Nc.Reads.both(r => Nc.Code.scan(o, n, hs, r), Nc.Code.scan(m, n, hs, ws))

def arm.go(+h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +hs: Nc.Holes(), +i: Nat, +n: Nat, +ws: Ws(), g: Both(r => Nc.Code.scan(h, i, hs, r), Arm(o, m, hs, n, ws)),
  fh: Seen(h, hs), fo: Seen(o, hs), fm: Seen(m, hs)) -> K.P2(Ac.Sees(h, hs), K.P2(Ac.Sees(o, hs), Ac.Sees(m, hs))):
  (x, y) = g
  (+us, z) = y
  (fh(i, us, z), both.sees(o, m, hs, n, n, ws, both.there(r0 => Nc.Code.scan(o, n, hs, r0), Nc.Code.scan(m, n, hs, ws), x), fo, fm))

def arm.sees(-b: Bool, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +hs: Nc.Holes(), +i: Nat, +n: Nat, +ws: Ws(), g: K.P2(A.T(b), A.T(There(Nc.Reads.both(r => Nc.Code.scan(h, i, hs, r), Arm(o, m, hs, n, ws))))),
  fh: Seen(h, hs), fo: Seen(o, hs), fm: Seen(m, hs)) -> K.P2(A.T(b), K.P2(Ac.Sees(h, hs), K.P2(Ac.Sees(o, hs), Ac.Sees(m, hs)))):
  (t, r) = g
  (t, arm.go(h, o, m, hs, i, n, ws, both.there(r0 => Nc.Code.scan(h, i, hs, r0), Arm(o, m, hs, n, ws), r), fh, fo, fm))

# a code that the test calls free of holes uses none
def scan.sees(c: Fl.Code, +hs: Nc.Holes(), +n: Nat, +ws: Ws(), h: A.T(There(Nc.Code.scan(c, n, hs, ws)))) -> Ac.Sees(c, hs):
  match c:
    case Fl.Code.op{+o, +d}:
      one.sees(Nc.Op.is_there(o, hs), d, hs, 1n+n, ws, op.there(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), n, hs, k => Nc.Code.scan(d, 1n+n, k, ws), ws, h), +i => +us => g => scan.sees(d, hs, i, us, g))
    case Fl.Code.push{+g, +as, +d}:
      one.sees(Nc.Atoms.are_there(as, hs), d, hs, n, ws, push.there(Nc.Code.scan(d, n, hs, ws), g, as, hs, ws, h), +i => +us => g2 => scan.sees(d, hs, i, us, g2))
    case Fl.Code.open{+a, +d}:
      one.sees(Nc.Atom.is_there(a, hs), d, hs, 2n+n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, h), +i0 => +us => g => scan.sees(d, hs, i0, us, g))
    case Fl.Code.split{_, +a, +d}:
      one.sees(Nc.Atom.is_there(a, hs), d, hs, 2n+n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, h), +i0 => +us => g => scan.sees(d, hs, i0, us, g))
    case Fl.Code.unpair{+a, +d}:
      one.sees(Nc.Atom.is_there(a, hs), d, hs, 3n+n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 3n+n, hs, ws), ws, h), +i0 => +us => g => scan.sees(d, hs, i0, us, g))
    case Fl.Code.pair{_, +a, +d}:
      one.sees(Nc.Atom.is_there(a, hs), d, hs, 2n+n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, h), +i0 => +us => g => scan.sees(d, hs, i0, us, g))
    case Fl.Code.data{+a, +d}:
      one.sees(Nc.Atom.is_there(a, hs), d, hs, n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), ws, h), +i0 => +us => g => scan.sees(d, hs, i0, us, g))
    case Fl.Code.rfl{+a, +d}:
      one.sees(Nc.Atom.is_there(a, hs), d, hs, n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), ws, h), +i0 => +us => g => scan.sees(d, hs, i0, us, g))
    case Fl.Code.mat{+a, _, +h1, +m}:
      two.sees(Nc.Atom.is_there(a, hs), h1, m, hs, n, n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Reads.both(r => Nc.Code.scan(h1, n, hs, r), Nc.Code.scan(m, n, hs, ws)), ws, h), +i0 => +us => g => scan.sees(h1, hs, i0, us, g), +i0 => +us => g => scan.sees(m, hs, i0, us, g))
    case Fl.Code.norm{+a, +d}:
      one.sees(Nc.Atom.is_there(a, hs), d, hs, 1n+n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 1n+n, hs, ws), ws, h), +i0 => +us => g => scan.sees(d, hs, i0, us, g))
    case Fl.Code.arm{+a, _, +w, +h1, +o, +m}:
      arm.sees(Nc.Atom.is_there(a, hs), h1, o, m, hs, Nat.add(w, n), n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Reads.both(r => Nc.Code.scan(h1, Nat.add(w, n), hs, r), Arm(o, m, hs, n, ws)), ws, h), +i0 => +us => g => scan.sees(h1, hs, i0, us, g), +i0 => +us => g => scan.sees(o, hs, i0, us, g), +i0 => +us => g => scan.sees(m, hs, i0, us, g))
    case Fl.Code.more{+a, +h1, +m}:
      two.sees(Nc.Atom.is_there(a, hs), h1, m, hs, n, n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Reads.both(r => Nc.Code.scan(h1, n, hs, r), Nc.Code.scan(m, n, hs, ws)), ws, h), +i0 => +us => g => scan.sees(h1, hs, i0, us, g), +i0 => +us => g => scan.sees(m, hs, i0, us, g))
    case Fl.Code.num{_, +a, +h1, +m}:
      two.sees(Nc.Atom.is_there(a, hs), h1, m, hs, n, n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Reads.both(r => Nc.Code.scan(h1, n, hs, r), Nc.Code.scan(m, n, hs, ws)), ws, h), +i0 => +us => g => scan.sees(h1, hs, i0, us, g), +i0 => +us => g => scan.sees(m, hs, i0, us, g))
    case Fl.Code.len{+a, +h1, +m}:
      two.sees(Nc.Atom.is_there(a, hs), h1, m, hs, 1n+n, n, ws, use.there(Nc.Atom.is_there(a, hs), Nc.Reads.both(r => Nc.Code.scan(h1, 1n+n, hs, r), Nc.Code.scan(m, n, hs, ws)), ws, h), +i0 => +us => g => scan.sees(h1, hs, i0, us, g), +i0 => +us => g => scan.sees(m, hs, i0, us, g))
    case Fl.Code.test{_, +a, +b, +h1, +m}:
      two.sees(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), h1, m, hs, n, n, ws, use.there(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Nc.Reads.both(r => Nc.Code.scan(h1, n, hs, r), Nc.Code.scan(m, n, hs, ws)), ws, h), +i0 => +us => g => scan.sees(h1, hs, i0, us, g), +i0 => +us => g => scan.sees(m, hs, i0, us, g))
    case Fl.Code.at{+a, +n0, +i, +h1, +m}:
      two.sees(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n0, hs) && Nc.Atom.is_there(i, hs), h1, m, hs, 1n+n, n, ws, use.there(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n0, hs) && Nc.Atom.is_there(i, hs), Nc.Reads.both(r => Nc.Code.scan(h1, 1n+n, hs, r), Nc.Code.scan(m, n, hs, ws)), ws, h), +i0 => +us => g => scan.sees(h1, hs, i0, us, g), +i0 => +us => g => scan.sees(m, hs, i0, us, g))
    case Fl.Code.put{+a, +n0, +i, +x, +h1, +m}:
      two.sees(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n0, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), h1, m, hs, 1n+n, n, ws, use.there(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n0, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Nc.Reads.both(r => Nc.Code.scan(h1, 1n+n, hs, r), Nc.Code.scan(m, n, hs, ws)), ws, h), +i0 => +us => g => scan.sees(h1, hs, i0, us, g), +i0 => +us => g => scan.sees(m, hs, i0, us, g))
    case Fl.Code.ret{_}:
      h
    case Fl.Code.eval{_}:
      h
    case Fl.Code.app{_, _, _}:
      h
    case Fl.Code.apply{_, _, _}:
      h
    case Fl.Code.jump{_, _}:
      h
    case Fl.Code.min{_, _}:
      h
    case Fl.Code.stuck{}:
      Unit{}
