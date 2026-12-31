# What the walk of a quiet block says of each code in it
# =====================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/forks.bend as Fk

# It finds the same calls beside as Code.scan
# -------------------------------------------

def Bare(w: Fk.Way) -> Nc.Reads:
  match w:
    case Fk.Way{t, c, _}:
      Nc.Reads{t, c, Nil{}}

def Thin(r: Nc.Reads) -> Nc.Reads:
  match r:
    case Nc.Reads{t, c, _}:
      Nc.Reads{t, c, Nil{}}

def Alike(+w: Fk.Way, +r: Nc.Reads) -> Data:
  {Bare(w) == Thin(r) : Nc.Reads}

def R.there(r: Nc.Reads) -> Bool:
  match r:
    case Nc.Reads{t, _, _}:
      t

def R.calls(r: Nc.Reads) -> Bool:
  match r:
    case Nc.Reads{_, c, _}:
      c

def same.there(+t: Bool, +c: Bool, +t2: Bool, +c2: Bool, h: {Nc.Reads{t, c, Nil{}} == Nc.Reads{t2, c2, Nil{}} : Nc.Reads}) -> {t == t2 : Bool}:
  Equal.cong(Nc.Reads, Bool, r => R.there(r), Nc.Reads{t, c, Nil{}}, Nc.Reads{t2, c2, Nil{}}, h)

def same.calls(+t: Bool, +c: Bool, +t2: Bool, +c2: Bool, h: {Nc.Reads{t, c, Nil{}} == Nc.Reads{t2, c2, Nil{}} : Nc.Reads}) -> {c == c2 : Bool}:
  Equal.cong(Nc.Reads, Bool, r => R.calls(r), Nc.Reads{t, c, Nil{}}, Nc.Reads{t2, c2, Nil{}}, h)

def alike.hide(+b: Bool, w: Fk.Way, r: Nc.Reads, h: Alike(w, r)) -> Alike(Fk.Way.hide(b, w), Nc.Reads.hide(b, r)):
  match w r:
    case Fk.Way{+t, +c, +ok} Nc.Reads{+t2, +c2, +ws}:
      Equal.cong(Nc.Reads, Nc.Reads, z => Nc.Reads{b && R.there(z), R.calls(z), Nil{}}, Nc.Reads{t, c, Nil{}}, Nc.Reads{t2, c2, Nil{}}, h)

def alike.use(b: Bool, +w: Fk.Way, +r: Nc.Reads, +ws: List<&2, Nc.Rejoin>, h: Alike(w, r)) -> Alike(Fk.Way.use(b, w), Nc.Reads.use(b, r, ws)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def alike.push(+b: Bool, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +hs: Nc.Holes(), w: Fk.Way, r: Nc.Reads, +ws: List<&2, Nc.Rejoin>, +q: {Nc.Atoms.are_there(as, hs) == b : Bool}, h: Alike(w, r)) ->
  Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), w), Nc.Reads.push(g, as, hs, r, ws)):
  match w r:
    case Fk.Way{True{}, True{}, +ok} Nc.Reads{True{}, True{}, +rs}:
      {==}
    case Fk.Way{True{}, True{}, +ok} Nc.Reads{True{}, False{}, +rs}:
      K.ft(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{True{}, True{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, rs}, ws)), same.calls(True{}, True{}, True{}, False{}, h))
    case Fk.Way{True{}, True{}, +ok} Nc.Reads{False{}, True{}, +rs}:
      K.ft(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{True{}, True{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, rs}, ws)), same.there(True{}, True{}, False{}, True{}, h))
    case Fk.Way{True{}, True{}, +ok} Nc.Reads{False{}, False{}, +rs}:
      K.ft(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{True{}, True{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, rs}, ws)), same.there(True{}, True{}, False{}, False{}, h))
    case Fk.Way{True{}, False{}, +ok} Nc.Reads{True{}, True{}, +rs}:
      K.ff(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{True{}, False{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, rs}, ws)), same.calls(True{}, False{}, True{}, True{}, h))
    case Fk.Way{True{}, False{}, +ok} Nc.Reads{True{}, False{}, +rs}:
      {==}
    case Fk.Way{True{}, False{}, +ok} Nc.Reads{False{}, True{}, +rs}:
      K.ft(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{True{}, False{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, rs}, ws)), same.there(True{}, False{}, False{}, True{}, h))
    case Fk.Way{True{}, False{}, +ok} Nc.Reads{False{}, False{}, +rs}:
      K.ft(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{True{}, False{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, rs}, ws)), same.there(True{}, False{}, False{}, False{}, h))
    case Fk.Way{False{}, True{}, +ok} Nc.Reads{True{}, True{}, +rs}:
      K.ff(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{False{}, True{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, rs}, ws)), same.there(False{}, True{}, True{}, True{}, h))
    case Fk.Way{False{}, True{}, +ok} Nc.Reads{True{}, False{}, +rs}:
      K.ff(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{False{}, True{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, rs}, ws)), same.there(False{}, True{}, True{}, False{}, h))
    case Fk.Way{False{}, True{}, +ok} Nc.Reads{False{}, True{}, +rs}:
      {==}
    case Fk.Way{False{}, True{}, +ok} Nc.Reads{False{}, False{}, +rs}:
      K.ft(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{False{}, True{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, rs}, ws)), same.calls(False{}, True{}, False{}, False{}, h))
    case Fk.Way{False{}, False{}, +ok} Nc.Reads{True{}, True{}, +rs}:
      K.ff(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{False{}, False{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, rs}, ws)), same.there(False{}, False{}, True{}, True{}, h))
    case Fk.Way{False{}, False{}, +ok} Nc.Reads{True{}, False{}, +rs}:
      K.ff(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{False{}, False{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, rs}, ws)), same.there(False{}, False{}, True{}, False{}, h))
    case Fk.Way{False{}, False{}, +ok} Nc.Reads{False{}, True{}, +rs}:
      K.ff(Alike(Fk.Way.push(Nc.Atoms.are_there(as, hs), Fk.Way{False{}, False{}, ok}), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, rs}, ws)), same.calls(False{}, False{}, False{}, True{}, h))
    case Fk.Way{False{}, False{}, +ok} Nc.Reads{False{}, False{}, +rs}:
      {==}

def turned(t1: Bool, c1: Bool, t2: Bool, c2: Bool) -> {Nc.Reads{t1 && t2, Bool.or(c1, c2), Nil{}} == Nc.Reads{t2 && t1, Bool.or(c2, c1), Nil{}} : Nc.Reads}:
  match t1 c1 t2 c2:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def alike.join(w1: Fk.Way, r1: Nc.Reads, +t2: Bool, +c2: Bool, +ok2: Bool, +t4: Bool, +c4: Bool, h1: Alike(w1, r1), h2: {Nc.Reads{t2, c2, Nil{}} == Nc.Reads{t4, c4, Nil{}} : Nc.Reads}) ->
  Alike(Fk.Way.both(w1, Fk.Way{t2, c2, ok2}), Nc.Reads.join(t4, c4, r1)):
  match w1 r1:
    case Fk.Way{+t1, +c1, +ok1} Nc.Reads{+t3, +c3, +ws1}:
      K.trans3(Nc.Reads, Nc.Reads{t1 && t2, Bool.or(c1, c2), Nil{}}, Nc.Reads{t2 && t1, Bool.or(c2, c1), Nil{}}, Nc.Reads{t4 && t1, Bool.or(c4, c1), Nil{}}, Nc.Reads{t4 && t3, Bool.or(c4, c3), Nil{}}, turned(t1, c1, t2, c2),
        Equal.cong(Nc.Reads, Nc.Reads, z => Nc.Reads{R.there(z) && t1, Bool.or(R.calls(z), c1), Nil{}}, Nc.Reads{t2, c2, Nil{}}, Nc.Reads{t4, c4, Nil{}}, h2),
        Equal.cong(Nc.Reads, Nc.Reads, z => Nc.Reads{t4 && R.there(z), Bool.or(c4, R.calls(z)), Nil{}}, Nc.Reads{t1, c1, Nil{}}, Nc.Reads{t3, c3, Nil{}}, h1))

def alike.both(+w1: Fk.Way, w2: Fk.Way, h: List<&2, Nc.Rejoin> -> Nc.Reads, m: Nc.Reads, h1: @+us: List<&2, Nc.Rejoin> -> Alike(w1, h(us)), h2: Alike(w2, m)) -> Alike(Fk.Way.both(w1, w2), Nc.Reads.both(h, m)):
  match w2 m:
    case Fk.Way{+t2, +c2, +ok2} Nc.Reads{+t4, +c4, +ws}:
      alike.join(w1, h(ws), t2, c2, ok2, t4, c4, h1(ws), h2)

def alike.op(m: Maybe<&2, Nc.Holes()>, +b: Bool, f: Nc.Holes() -> Fk.Way, g: Nc.Holes() -> Nc.Reads, +ws: List<&2, Nc.Rejoin>, h: @+hs: Nc.Holes() -> Alike(f(hs), g(hs))) -> Alike(Fk.Way.op(b, m, f), Nc.Reads.op(b, m, g, ws)):
  match m:
    case Some{+k}:
      alike.hide(b, f(k), g(k), h(k))
    case None{}:
      {==}

def alike(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +ws: List<&2, Nc.Rejoin>) -> Alike(Fk.Code.way(c, n, hs), Nc.Code.scan(c, n, hs, ws)):
  match c:
    case Fl.Code.op{+o, +d}:
      alike.op(Nc.Op.holes(o, n, hs), Nc.Op.is_there(o, hs), k => Fk.Code.way(d, 1n+n, k), k => Nc.Code.scan(d, 1n+n, k, ws), ws, +k => alike(d, 1n+n, k, ws))
    case Fl.Code.push{+g, +as, +d}:
      alike.push(Nc.Atoms.are_there(as, hs), g, as, hs, Fk.Code.way(d, n, hs), Nc.Code.scan(d, n, hs, ws), ws, {==}, alike(d, n, hs, ws))
    case Fl.Code.open{+a, +d}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, alike(d, 2n+n, hs, ws))
    case Fl.Code.split{+z, +a, +d}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, alike(d, 2n+n, hs, ws))
    case Fl.Code.unpair{+a, +d}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 3n+n, hs), Nc.Code.scan(d, 3n+n, hs, ws), ws, alike(d, 3n+n, hs, ws))
    case Fl.Code.pair{+z, +a, +d}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, alike(d, 2n+n, hs, ws))
    case Fl.Code.data{+a, +d}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Code.way(d, n, hs), Nc.Code.scan(d, n, hs, ws), ws, alike(d, n, hs, ws))
    case Fl.Code.rfl{+a, +d}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Code.way(d, n, hs), Nc.Code.scan(d, n, hs, ws), ws, alike(d, n, hs, ws))
    case Fl.Code.mat{+a, +z, +h, +m}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, alike.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), +u => alike(h, n, hs, u), alike(m, n, hs, ws)))
    case Fl.Code.norm{+a, +d}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 1n+n, hs), Nc.Code.scan(d, 1n+n, hs, ws), ws, alike(d, 1n+n, hs, ws))
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs))), Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(k, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), ws, alike.both(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs)), u => Nc.Code.scan(h, Nat.add(k, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), +u => alike(h, Nat.add(k, n), hs, u), alike.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs), u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws), +u => alike(o, n, hs, u), alike(m, n, hs, ws))))
    case Fl.Code.more{+a, +h, +m}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, alike.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), +u => alike(h, n, hs, u), alike(m, n, hs, ws)))
    case Fl.Code.num{+z, +a, +h, +m}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, alike.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), +u => alike(h, n, hs, u), alike(m, n, hs, ws)))
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      alike.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, alike.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), +u => alike(h, n, hs, u), alike(m, n, hs, ws)))
    case Fl.Code.len{+a, +h, +m}:
      alike.use(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, alike.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), +u => alike(h, 1n+n, hs, u), alike(m, n, hs, ws)))
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      alike.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, alike.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), +u => alike(h, 1n+n, hs, u), alike(m, n, hs, ws)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      alike.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, alike.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), +u => alike(h, 1n+n, hs, u), alike(m, n, hs, ws)))
    case Fl.Code.ret{+a}:
      {==}
    case Fl.Code.eval{+a}:
      {==}
    case Fl.Code.app{+z, +a, +b}:
      {==}
    case Fl.Code.apply{+z, +a, +b}:
      {==}
    case Fl.Code.jump{+f, +as}:
      {==}
    case Fl.Code.min{+a, +b}:
      {==}
    case Fl.Code.stuck{}:
      {==}

# A code that uses no hole goes on with a quiet code
# --------------------------------------------------

def Ok(+c: Fl.Code, +n: Nat, +hs: Nc.Holes()) -> Data:
  A.T(Fk.Way.is_ok(Fk.Code.way(c, n, hs)))

def ok.hide(-b: Bool, w: Fk.Way, h: A.T(Fk.Way.is_ok(Fk.Way.hide(b, w)))) -> A.T(Fk.Way.is_ok(w)):
  match w:
    case Fk.Way{_, _, _}:
      h

def ok.use(b: Bool, -w: Fk.Way, h: A.T(Fk.Way.is_ok(Fk.Way.use(b, w)))) -> K.P2(A.T(b), A.T(Fk.Way.is_ok(w))):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      K.ff(K.P2(A.T(False{}), A.T(Fk.Way.is_ok(w))), h)

def ok.both(w: Fk.Way, v: Fk.Way, h: A.T(Fk.Way.is_ok(Fk.Way.both(w, v)))) -> K.P2(A.T(Fk.Way.is_ok(w)), A.T(Fk.Way.is_ok(v))):
  match w v:
    case Fk.Way{_, _, +a} Fk.Way{_, _, +b}:
      +g = h
      (K.and.l(a, b, g), K.and.r(a, b, g))

def used(+b: Bool, +w: Fk.Way, h: A.T(Fk.Way.is_ok(Fk.Way.use(b, w)))) -> A.T(Fk.Way.is_ok(w)):
  K.p2.snd(A.T(b), A.T(Fk.Way.is_ok(w)), ok.use(b, w, h))

def head(+b: Bool, +w: Fk.Way, h: A.T(Fk.Way.is_ok(Fk.Way.use(b, w)))) -> A.T(b):
  K.p2.fst(A.T(b), A.T(Fk.Way.is_ok(w)), ok.use(b, w, h))

def left(+w: Fk.Way, +v: Fk.Way, h: A.T(Fk.Way.is_ok(Fk.Way.both(w, v)))) -> A.T(Fk.Way.is_ok(w)):
  K.p2.fst(A.T(Fk.Way.is_ok(w)), A.T(Fk.Way.is_ok(v)), ok.both(w, v, h))

def right(+w: Fk.Way, +v: Fk.Way, h: A.T(Fk.Way.is_ok(Fk.Way.both(w, v)))) -> A.T(Fk.Way.is_ok(v)):
  K.p2.snd(A.T(Fk.Way.is_ok(w)), A.T(Fk.Way.is_ok(v)), ok.both(w, v, h))

# k are the holes after o
def ok.op(+o: Fl.Op, +d: Fl.Code, +n: Nat, +hs: Nc.Holes(), +k: Nc.Holes(), e: {Nc.Op.holes(o, n, hs) == Some{k} : Maybe<&2, Nc.Holes()>}, h: Ok(Fl.Code.op{o, d}, n, hs)) -> Ok(d, 1n+n, k):
  ok.hide(Nc.Op.is_there(o, hs), Fk.Code.way(d, 1n+n, k), (%e : A.T(Fk.Way.is_ok(Fk.Way.op(Nc.Op.is_there(o, hs), _, u => Fk.Code.way(d, 1n+n, u)))); h))

def ok.none(-G: Type, +o: Fl.Op, +d: Fl.Code, +n: Nat, +hs: Nc.Holes(), e: {Nc.Op.holes(o, n, hs) == None{} : Maybe<&2, Nc.Holes()>}, h: Ok(Fl.Code.op{o, d}, n, hs)) -> G:
  K.ff(G, (%e : A.T(Fk.Way.is_ok(Fk.Way.op(Nc.Op.is_there(o, hs), _, u => Fk.Code.way(d, 1n+n, u)))); h))

def Ok.kid(y: Ac.Kid, +n: Nat, +hs: Nc.Holes()) -> Data:
  match y:
    case Ac.Kid{+c, +k}:
      Ok(c, Nat.add(k, n), hs)

def ok.move(+x: Ac.Kid, +y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), e: {Some{x} == Some{y} : Maybe<&2, Ac.Kid>}, h: Ok.kid(x, n, hs)) -> Ok.kid(y, n, hs):
  %K.some.inj(Ac.Kid, x, y, e) : Ok.kid(_, n, hs)
  h

def kid.ok(c: Fl.Code, i: Nat, +y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), t: A.T(Ac.Head(c, hs)), e: {Ac.Kid.at(c, i) == Some{y} : Maybe<&2, Ac.Kid>}, ok: Ok(c, n, hs)) -> Ok.kid(y, n, hs):
  match c i:
    case Fl.Code.op{+o, +d} 0n:
      ok.move(Ac.Kid{d, 1n}, y, n, hs, e, ok.op(o, d, n, hs, hs, Fg.there.holes(o, n, hs, t), ok))
    case Fl.Code.op{_, _} 1n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.push{_, _, _} _:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.open{+a, +d} 0n:
      ok.move(Ac.Kid{d, 2n}, y, n, hs, e, used(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), ok))
    case Fl.Code.open{_, _} 1n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.split{+z, +a, +d} 0n:
      ok.move(Ac.Kid{d, 2n}, y, n, hs, e, used(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), ok))
    case Fl.Code.split{_, _, _} 1n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.unpair{+a, +d} 0n:
      ok.move(Ac.Kid{d, 3n}, y, n, hs, e, used(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 3n+n, hs), ok))
    case Fl.Code.unpair{_, _} 1n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.pair{+z, +a, +d} 0n:
      ok.move(Ac.Kid{d, 2n}, y, n, hs, e, used(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), ok))
    case Fl.Code.pair{_, _, _} 1n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.data{+a, +d} 0n:
      ok.move(Ac.Kid{d, 0n}, y, n, hs, e, used(Nc.Atom.is_there(a, hs), Fk.Code.way(d, n, hs), ok))
    case Fl.Code.data{_, _} 1n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.rfl{+a, +d} 0n:
      ok.move(Ac.Kid{d, 0n}, y, n, hs, e, used(Nc.Atom.is_there(a, hs), Fk.Code.way(d, n, hs), ok))
    case Fl.Code.rfl{_, _} 1n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.mat{+a, +z, +h, +m} 0n:
      ok.move(Ac.Kid{h, 0n}, y, n, hs, e, left(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.mat{+a, +z, +h, +m} 1n:
      ok.move(Ac.Kid{m, 0n}, y, n, hs, e, right(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.mat{_, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.norm{+a, +d} 0n:
      ok.move(Ac.Kid{d, 1n}, y, n, hs, e, used(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 1n+n, hs), ok))
    case Fl.Code.norm{_, _} 1n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m} 0n:
      ok.move(Ac.Kid{h, k}, y, n, hs, e, left(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs)), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs))), ok)))
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m} 1n:
      ok.move(Ac.Kid{o, 0n}, y, n, hs, e, left(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs), right(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs)), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs))), ok))))
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m} 2n:
      ok.move(Ac.Kid{m, 0n}, y, n, hs, e, right(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs), right(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs)), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs))), ok))))
    case Fl.Code.arm{_, _, _, _, _, _} 3n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.more{+a, +h, +m} 0n:
      ok.move(Ac.Kid{h, 0n}, y, n, hs, e, left(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.more{+a, +h, +m} 1n:
      ok.move(Ac.Kid{m, 0n}, y, n, hs, e, right(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.more{_, _, _} 2n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.num{+z, +a, +h, +m} 0n:
      ok.move(Ac.Kid{h, 0n}, y, n, hs, e, left(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.num{+z, +a, +h, +m} 1n:
      ok.move(Ac.Kid{m, 0n}, y, n, hs, e, right(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.num{_, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.test{+z, +a, +b, +h, +m} 0n:
      ok.move(Ac.Kid{h, 0n}, y, n, hs, e, left(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.test{+z, +a, +b, +h, +m} 1n:
      ok.move(Ac.Kid{m, 0n}, y, n, hs, e, right(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.test{_, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.len{+a, +h, +m} 0n:
      ok.move(Ac.Kid{h, 1n}, y, n, hs, e, left(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.len{+a, +h, +m} 1n:
      ok.move(Ac.Kid{m, 0n}, y, n, hs, e, right(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.len{_, _, _} 2n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.at{+a, +k, +i, +h, +m} 0n:
      ok.move(Ac.Kid{h, 1n}, y, n, hs, e, left(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.at{+a, +k, +i, +h, +m} 1n:
      ok.move(Ac.Kid{m, 0n}, y, n, hs, e, right(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.at{_, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 0n:
      ok.move(Ac.Kid{h, 1n}, y, n, hs, e, left(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 1n:
      ok.move(Ac.Kid{m, 0n}, y, n, hs, e, right(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs), used(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok)))
    case Fl.Code.put{_, _, _, _, _, _} 2n+_:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.ret{_} _:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.eval{_} _:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.app{_, _, _} _:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.apply{_, _, _} _:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.jump{_, _} _:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.min{_, _} _:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)
    case Fl.Code.stuck{} _:
      K.none.some(Ac.Kid, Ok.kid(y, n, hs), y, e)

# What a quiet code is: it uses no hole, or leaves the block, or puts a hole in a cell, or pushes a frame
# -------------------------------------------------------------------------------------------------------

def Cell(+c: Fl.Code, +hs: Nc.Holes()) -> Data:
  Hp.Ex(Fl.Op, o => Hp.Ex(Fl.Code, d => K.P2({c == Fl.Code.op{o, d} : Fl.Code}, K.P2(A.F(Nc.Op.is_there(o, hs)), A.T(Nc.Op.is_cell(o))))))

def Push(+c: Fl.Code) -> Data:
  Hp.Ex(Nt.Fn, g => Hp.Ex(List<&2, Fl.Atom>, as => Hp.Ex(Fl.Code, d => {c == Fl.Code.push{g, as, d} : Fl.Code})))

def Sort(+c: Fl.Code, +hs: Nc.Holes()) -> Data:
  Gc.Alt(K.P2(A.T(Ac.Head(c, hs)), A.F(Ex.Leaver(c))), Gc.Alt(A.T(Ex.Leaver(c)), Gc.Alt(Cell(c, hs), Push(c))))

def op.sort(t: Bool, z: Bool, +o: Fl.Op, +d: Fl.Code, +n: Nat, +hs: Nc.Holes(), +p: {Nc.Op.is_there(o, hs) == t : Bool}, +q: {Nc.Op.is_cell(o) == z : Bool}, h: Ok(Fl.Code.op{o, d}, n, hs)) -> Sort(Fl.Code.op{o, d}, hs):
  match t z:
    case True{} _:
      Inl{(p, {==})}
    case False{} True{}:
      Inr{Inr{Inl{(o, (d, ({==}, (p, q))))}}}
    case False{} False{}:
      ok.none(Sort(Fl.Code.op{o, d}, hs), o, d, n, hs, Fg.no.holes(o, n, hs, p, q), h)

def sort(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), ok: Ok(c, n, hs)) -> Sort(c, hs):
  match c:
    case Fl.Code.op{+o, +d}:
      op.sort(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), o, d, n, hs, {==}, {==}, ok)
    case Fl.Code.push{+g, +as, +d}:
      Inr{Inr{Inr{(g, (as, (d, {==})))}}}
    case Fl.Code.open{+a, +d}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), ok), {==})}
    case Fl.Code.split{+z, +a, +d}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), ok), {==})}
    case Fl.Code.unpair{+a, +d}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 3n+n, hs), ok), {==})}
    case Fl.Code.pair{+z, +a, +d}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 2n+n, hs), ok), {==})}
    case Fl.Code.data{+a, +d}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Code.way(d, n, hs), ok), {==})}
    case Fl.Code.rfl{+a, +d}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Code.way(d, n, hs), ok), {==})}
    case Fl.Code.mat{+a, +z, +h, +m}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok), {==})}
    case Fl.Code.norm{+a, +d}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Code.way(d, 1n+n, hs), ok), {==})}
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, Nat.add(k, n), hs), Fk.Way.both(Fk.Code.way(o, n, hs), Fk.Code.way(m, n, hs))), ok), {==})}
    case Fl.Code.more{+a, +h, +m}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok), {==})}
    case Fl.Code.num{+z, +a, +h, +m}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok), {==})}
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      Inl{(head(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Fk.Way.both(Fk.Code.way(h, n, hs), Fk.Code.way(m, n, hs)), ok), {==})}
    case Fl.Code.len{+a, +h, +m}:
      Inl{(head(Nc.Atom.is_there(a, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok), {==})}
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      Inl{(head(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok), {==})}
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      Inl{(head(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Fk.Way.both(Fk.Code.way(h, 1n+n, hs), Fk.Code.way(m, n, hs)), ok), {==})}
    case Fl.Code.ret{+a}:
      Inr{Inl{{==}}}
    case Fl.Code.eval{+a}:
      Inr{Inl{{==}}}
    case Fl.Code.app{+z, +a, +b}:
      Inr{Inl{{==}}}
    case Fl.Code.apply{+z, +a, +b}:
      Inr{Inl{{==}}}
    case Fl.Code.jump{+f, +as}:
      Inr{Inl{{==}}}
    case Fl.Code.min{+a, +b}:
      Inr{Inl{{==}}}
    case Fl.Code.stuck{}:
      Inr{Inl{{==}}}
