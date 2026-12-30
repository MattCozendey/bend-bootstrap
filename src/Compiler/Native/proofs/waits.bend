# The frames that wait for a B
# ============================
#
# Two facts for the one who writes the code of a block. When the machine comes to a B in the block of f, then
# Block.waits lists its frame g with the same holes (lists). And when it comes to a push before a B, with no other B and
# no use of a hole on the way, then Frame.beside finds this B (finds).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/vals.bend as Vs
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./acts.bend as Ac
import ./scan.bend as Sc
import ./walk.bend as Wa
import ./reach.bend as Re

def Nth(ws: Sc.Ws(), i: Nat) -> Maybe<&2, Nc.Rejoin>:
  match ws i:
    case Con{x, _} 0n:
      Some{x}
    case Con{_, rest} 1n+p:
      Nth(rest, p)
    case Nil{} _:
      None{}

def Listed(+r: Nc.Rejoin, +ws: Sc.Ws()) -> Data:
  A.Ex(Nat, i => {Nth(ws, i) == Some{r} : Maybe<&2, Nc.Rejoin>})

# What the frames found before change
# -----------------------------------

def hide.waits(b: Bool, s: Nc.Reads) -> {Sc.W(Nc.Reads.hide(b, s)) == Sc.W(s) : Sc.Ws()}:
  match s:
    case Nc.Reads{_, _, _}:
      {==}

def join.waits(-t: Bool, -c: Bool, s: Nc.Reads) -> {Sc.W(Nc.Reads.join(t, c, s)) == Sc.W(s) : Sc.Ws()}:
  match s:
    case Nc.Reads{_, _, _}:
      {==}

def both.waits(h: Sc.Ws() -> Nc.Reads, m: Nc.Reads) -> {Sc.W(Nc.Reads.both(h, m)) == Sc.W(h(Sc.W(m))) : Sc.Ws()}:
  match m:
    case Nc.Reads{t, c, +ws}:
      join.waits(t, c, h(ws))

def both.listed(-h: Sc.Ws() -> Nc.Reads, -m: Nc.Reads, -r: Nc.Rejoin, e: {Sc.W(Nc.Reads.both(h, m)) == Sc.W(h(Sc.W(m))) : Sc.Ws()}, g: Listed(r, Sc.W(h(Sc.W(m))))) -> Listed(r, Sc.W(Nc.Reads.both(h, m))):
  %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.both(h, m)), Sc.W(h(Sc.W(m))), e) : Listed(r, _)
  g

def use.keeps(b: Bool, -s: Nc.Reads, -ws: Sc.Ws(), -r: Nc.Rejoin, l: Listed(r, ws), g: Listed(r, Sc.W(s))) -> Listed(r, Sc.W(Nc.Reads.use(b, s, ws))):
  match b:
    case True{}:
      g
    case False{}:
      l

def op.keeps(+b: Bool, hs: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Nc.Reads, -ws: Sc.Ws(), -r: Nc.Rejoin, l: Listed(r, ws), g: @+k: Nc.Holes() -> Listed(r, Sc.W(more(k)))) -> Listed(r, Sc.W(Nc.Reads.op(b, hs, more, ws))):
  match hs:
    case Some{+k}:
      %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.hide(b, more(k))), Sc.W(more(k)), hide.waits(b, more(k))) : Listed(r, _)
      g(k)
    case None{}:
      l

def con.keeps(-x: Nc.Rejoin, -ws: Sc.Ws(), -r: Nc.Rejoin, l: Listed(r, ws)) -> Listed(r, Con{x, ws}):
  (+i, e) = l
  (1n+i, e)

def push.keeps(s: Nc.Reads, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), -ws: Sc.Ws(), -r: Nc.Rejoin, l: Listed(r, ws), h: Listed(r, Sc.W(s))) -> Listed(r, Sc.W(Nc.Reads.push(g, as, hs, s, ws))):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      con.keeps(Nc.Rejoin{g, Nc.Holes.frame(as, hs)}, ws, r, l)
    case Nc.Reads{True{}, False{}, _}:
      h
    case Nc.Reads{False{}, True{}, _}:
      h
    case Nc.Reads{False{}, False{}, _}:
      h

# a frame found before stays in the list
def scan.keeps(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +ws: Sc.Ws(), +r: Nc.Rejoin, +l: Listed(r, ws)) -> Listed(r, Sc.W(Nc.Code.scan(c, n, hs, ws))):
  match c:
    case Fl.Code.op{+o, +d}:
      op.keeps(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), k => Nc.Code.scan(d, 1n+n, k, ws), ws, r, l, +k => scan.keeps(d, 1n+n, k, ws, r, l))
    case Fl.Code.push{+g, +as, +d}:
      push.keeps(Nc.Code.scan(d, n, hs, ws), g, as, hs, ws, r, l, scan.keeps(d, n, hs, ws, r, l))
    case Fl.Code.open{+a, +d}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, r, l, scan.keeps(d, 2n+n, hs, ws, r, l))
    case Fl.Code.split{_, +a, +d}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, r, l, scan.keeps(d, 2n+n, hs, ws, r, l))
    case Fl.Code.unpair{+a, +d}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 3n+n, hs, ws), ws, r, l, scan.keeps(d, 3n+n, hs, ws, r, l))
    case Fl.Code.pair{_, +a, +d}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, r, l, scan.keeps(d, 2n+n, hs, ws, r, l))
    case Fl.Code.data{+a, +d}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), ws, r, l, scan.keeps(d, n, hs, ws, r, l))
    case Fl.Code.rfl{+a, +d}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), ws, r, l, scan.keeps(d, n, hs, ws, r, l))
    case Fl.Code.mat{+a, _, +h, +m}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, l, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, scan.keeps(m, n, hs, ws, r, l))))
    case Fl.Code.norm{+a, +d}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 1n+n, hs, ws), ws, r, l, scan.keeps(d, 1n+n, hs, ws, r, l))
    case Fl.Code.arm{+a, _, +w, +h, +o, +m}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), ws, r, l, both.listed(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), r, both.waits(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), scan.keeps(h, Nat.add(w, n), hs, Sc.W(Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), r, both.listed(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(o, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, scan.keeps(m, n, hs, ws, r, l))))))
    case Fl.Code.more{+a, +h, +m}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, l, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, scan.keeps(m, n, hs, ws, r, l))))
    case Fl.Code.num{_, +a, +h, +m}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, l, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, scan.keeps(m, n, hs, ws, r, l))))
    case Fl.Code.test{_, +a, +b, +h, +m}:
      use.keeps(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, l, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, scan.keeps(m, n, hs, ws, r, l))))
    case Fl.Code.len{+a, +h, +m}:
      use.keeps(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, l, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, 1n+n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, scan.keeps(m, n, hs, ws, r, l))))
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      use.keeps(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, l, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, 1n+n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, scan.keeps(m, n, hs, ws, r, l))))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      use.keeps(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, l, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, 1n+n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, scan.keeps(m, n, hs, ws, r, l))))
    case Fl.Code.ret{_}:
      l
    case Fl.Code.eval{_}:
      l
    case Fl.Code.app{_, _, _}:
      l
    case Fl.Code.apply{_, _, _}:
      l
    case Fl.Code.jump{_, _}:
      l
    case Fl.Code.min{_, _}:
      l
    case Fl.Code.stuck{}:
      l

# whether a code is a B does not depend on the frames found before
def Flags(+s: Nc.Reads, +t: Nc.Reads) -> Data:
  K.P2({Sc.There(s) == Sc.There(t) : Bool}, {Sc.Calls(s) == Sc.Calls(t) : Bool})

def use.flags(b: Bool, -s: Nc.Reads, -t: Nc.Reads, -ws: Sc.Ws(), -us: Sc.Ws(), g: Flags(s, t)) -> Flags(Nc.Reads.use(b, s, ws), Nc.Reads.use(b, t, us)):
  match b:
    case True{}:
      g
    case False{}:
      ({==}, {==})

def hide.flags(+b: Bool, s: Nc.Reads, t: Nc.Reads, g: Flags(s, t)) -> Flags(Nc.Reads.hide(b, s), Nc.Reads.hide(b, t)):
  match s t:
    case Nc.Reads{+x, _, _} Nc.Reads{+y, _, _}:
      (p, q) = g
      (Equal.cong(Bool, Bool, z => b && z, x, y, p), q)

def op.flags(+b: Bool, hs: Maybe<&2, Nc.Holes()>, m1: Nc.Holes() -> Nc.Reads, m2: Nc.Holes() -> Nc.Reads, -ws: Sc.Ws(), -us: Sc.Ws(), g: @+k: Nc.Holes() -> Flags(m1(k), m2(k))) -> Flags(Nc.Reads.op(b, hs, m1, ws), Nc.Reads.op(b, hs, m2, us)):
  match hs:
    case Some{+k}:
      hide.flags(b, m1(k), m2(k), g(k))
    case None{}:
      ({==}, {==})

def push.flags(s: Nc.Reads, t: Nc.Reads, -g: Nt.Fn, +as: List<&2, Fl.Atom>, +hs: Nc.Holes(), -ws: Sc.Ws(), -us: Sc.Ws(), h: Flags(s, t)) -> Flags(Nc.Reads.push(g, as, hs, s, ws), Nc.Reads.push(g, as, hs, t, us)):
  match s t:
    case Nc.Reads{True{}, True{}, +r1} Nc.Reads{True{}, True{}, +r2}:
      ({==}, {==})
    case Nc.Reads{True{}, True{}, +r1} Nc.Reads{True{}, False{}, +r2}:
      (p, q) = h
      K.ft(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, r2}, us)), q)
    case Nc.Reads{True{}, True{}, +r1} Nc.Reads{False{}, True{}, +r2}:
      (p, q) = h
      K.ft(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, r2}, us)), p)
    case Nc.Reads{True{}, True{}, +r1} Nc.Reads{False{}, False{}, +r2}:
      (p, q) = h
      K.ft(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, r2}, us)), p)
    case Nc.Reads{True{}, False{}, +r1} Nc.Reads{True{}, True{}, +r2}:
      (p, q) = h
      K.ff(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, r2}, us)), q)
    case Nc.Reads{True{}, False{}, +r1} Nc.Reads{True{}, False{}, +r2}:
      ({==}, {==})
    case Nc.Reads{True{}, False{}, +r1} Nc.Reads{False{}, True{}, +r2}:
      (p, q) = h
      K.ft(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, r2}, us)), p)
    case Nc.Reads{True{}, False{}, +r1} Nc.Reads{False{}, False{}, +r2}:
      (p, q) = h
      K.ft(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, r2}, us)), p)
    case Nc.Reads{False{}, True{}, +r1} Nc.Reads{True{}, True{}, +r2}:
      (p, q) = h
      K.ff(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, r2}, us)), p)
    case Nc.Reads{False{}, True{}, +r1} Nc.Reads{True{}, False{}, +r2}:
      (p, q) = h
      K.ff(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, r2}, us)), p)
    case Nc.Reads{False{}, True{}, +r1} Nc.Reads{False{}, True{}, +r2}:
      ({==}, {==})
    case Nc.Reads{False{}, True{}, +r1} Nc.Reads{False{}, False{}, +r2}:
      (p, q) = h
      K.ft(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, r2}, us)), q)
    case Nc.Reads{False{}, False{}, +r1} Nc.Reads{True{}, True{}, +r2}:
      (p, q) = h
      K.ff(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, r2}, us)), p)
    case Nc.Reads{False{}, False{}, +r1} Nc.Reads{True{}, False{}, +r2}:
      (p, q) = h
      K.ff(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, r2}, us)), p)
    case Nc.Reads{False{}, False{}, +r1} Nc.Reads{False{}, True{}, +r2}:
      (p, q) = h
      K.ff(Flags(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, r1}, ws), Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, r2}, us)), q)
    case Nc.Reads{False{}, False{}, +r1} Nc.Reads{False{}, False{}, +r2}:
      ({==}, {==})

def join.flags(+a: Bool, +b: Bool, +c: Bool, +d: Bool, s: Nc.Reads, t: Nc.Reads, p: {a == b : Bool}, q: {c == d : Bool}, g: Flags(s, t)) -> Flags(Nc.Reads.join(a, c, s), Nc.Reads.join(b, d, t)):
  match s t:
    case Nc.Reads{+x, +y, _} Nc.Reads{+z, +w, _}:
      (e, f) = g
      (K.cong2(Bool, Bool, Bool, i => j => i && j, a, b, x, z, p, e), K.cong2(Bool, Bool, Bool, i => j => Bool.or(i, j), c, d, y, w, q, f))

def both.flags(h: Sc.Ws() -> Nc.Reads, h2: Sc.Ws() -> Nc.Reads, m: Nc.Reads, m2: Nc.Reads, g: Flags(m, m2), f: @+u: Sc.Ws() -> @+v: Sc.Ws() -> Flags(h(u), h2(v))) -> Flags(Nc.Reads.both(h, m), Nc.Reads.both(h2, m2)):
  match m m2:
    case Nc.Reads{+a, +c, +ws} Nc.Reads{+b, +d, +us}:
      (p, q) = g
      join.flags(a, b, c, d, h(ws), h2(us), p, q, f(ws, us))

def scan.flags(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +ws: Sc.Ws(), +us: Sc.Ws()) -> Flags(Nc.Code.scan(c, n, hs, ws), Nc.Code.scan(c, n, hs, us)):
  match c:
    case Fl.Code.op{+o, +d}:
      op.flags(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), k => Nc.Code.scan(d, 1n+n, k, ws), k => Nc.Code.scan(d, 1n+n, k, us), ws, us, +k => scan.flags(d, 1n+n, k, ws, us))
    case Fl.Code.push{+g, +as, +d}:
      push.flags(Nc.Code.scan(d, n, hs, ws), Nc.Code.scan(d, n, hs, us), g, as, hs, ws, us, scan.flags(d, n, hs, ws, us))
    case Fl.Code.open{+a, +d}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), Nc.Code.scan(d, 2n+n, hs, us), ws, us, scan.flags(d, 2n+n, hs, ws, us))
    case Fl.Code.split{_, +a, +d}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), Nc.Code.scan(d, 2n+n, hs, us), ws, us, scan.flags(d, 2n+n, hs, ws, us))
    case Fl.Code.unpair{+a, +d}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 3n+n, hs, ws), Nc.Code.scan(d, 3n+n, hs, us), ws, us, scan.flags(d, 3n+n, hs, ws, us))
    case Fl.Code.pair{_, +a, +d}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), Nc.Code.scan(d, 2n+n, hs, us), ws, us, scan.flags(d, 2n+n, hs, ws, us))
    case Fl.Code.data{+a, +d}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), Nc.Code.scan(d, n, hs, us), ws, us, scan.flags(d, n, hs, ws, us))
    case Fl.Code.rfl{+a, +d}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), Nc.Code.scan(d, n, hs, us), ws, us, scan.flags(d, n, hs, ws, us))
    case Fl.Code.mat{+a, _, +h, +m}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, us)), ws, us, both.flags(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), Nc.Code.scan(m, n, hs, us), scan.flags(m, n, hs, ws, us), +u => +v => scan.flags(h, n, hs, u, v)))
    case Fl.Code.norm{+a, +d}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 1n+n, hs, ws), Nc.Code.scan(d, 1n+n, hs, us), ws, us, scan.flags(d, 1n+n, hs, ws, us))
    case Fl.Code.arm{+a, _, +w, +h, +o, +m}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, us))), ws, us, both.flags(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, us)), both.flags(u => Nc.Code.scan(o, n, hs, u), u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws), Nc.Code.scan(m, n, hs, us), scan.flags(m, n, hs, ws, us), +u => +v => scan.flags(o, n, hs, u, v)), +u => +v => scan.flags(h, Nat.add(w, n), hs, u, v)))
    case Fl.Code.more{+a, +h, +m}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, us)), ws, us, both.flags(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), Nc.Code.scan(m, n, hs, us), scan.flags(m, n, hs, ws, us), +u => +v => scan.flags(h, n, hs, u, v)))
    case Fl.Code.num{_, +a, +h, +m}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, us)), ws, us, both.flags(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), Nc.Code.scan(m, n, hs, us), scan.flags(m, n, hs, ws, us), +u => +v => scan.flags(h, n, hs, u, v)))
    case Fl.Code.test{_, +a, +b, +h, +m}:
      use.flags(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, us)), ws, us, both.flags(u => Nc.Code.scan(h, n, hs, u), u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), Nc.Code.scan(m, n, hs, us), scan.flags(m, n, hs, ws, us), +u => +v => scan.flags(h, n, hs, u, v)))
    case Fl.Code.len{+a, +h, +m}:
      use.flags(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, us)), ws, us, both.flags(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), Nc.Code.scan(m, n, hs, us), scan.flags(m, n, hs, ws, us), +u => +v => scan.flags(h, 1n+n, hs, u, v)))
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      use.flags(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, us)), ws, us, both.flags(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), Nc.Code.scan(m, n, hs, us), scan.flags(m, n, hs, ws, us), +u => +v => scan.flags(h, 1n+n, hs, u, v)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      use.flags(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, us)), ws, us, both.flags(u => Nc.Code.scan(h, 1n+n, hs, u), u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), Nc.Code.scan(m, n, hs, us), scan.flags(m, n, hs, ws, us), +u => +v => scan.flags(h, 1n+n, hs, u, v)))
    case Fl.Code.ret{_}:
      ({==}, {==})
    case Fl.Code.eval{_}:
      ({==}, {==})
    case Fl.Code.app{_, _, _}:
      ({==}, {==})
    case Fl.Code.apply{_, _, _}:
      ({==}, {==})
    case Fl.Code.jump{_, _}:
      ({==}, {==})
    case Fl.Code.min{_, _}:
      ({==}, {==})
    case Fl.Code.stuck{}:
      ({==}, {==})

def beside.flags(s: Nc.Reads, t: Nc.Reads, g: Flags(s, t)) -> {Nc.Reads.is_beside(s) == Nc.Reads.is_beside(t) : Bool}:
  match s t:
    case Nc.Reads{+a, +b, _} Nc.Reads{+c, +d, _}:
      (p, q) = g
      K.cong2(Bool, Bool, Bool, i => j => i && j, a, c, b, d, p, q)

# One instruction
# ---------------

# the frame r is listed for the code of x, whatever was found before
def There(+r: Nc.Rejoin, +hs: Nc.Holes(), +n: Nat, x: Ac.Kid) -> Type:
  match x:
    case Ac.Kid{+c, +k}:
      @+ws: Sc.Ws() -> Listed(r, Sc.W(Nc.Code.scan(c, Nat.add(k, n), hs, ws)))

def kid.move(+x: Ac.Kid, +y: Ac.Kid, +r: Nc.Rejoin, +hs: Nc.Holes(), +n: Nat, e: {Some{x} == Some{y} : Maybe<&2, Ac.Kid>}, ih: There(r, hs, n, y)) -> There(r, hs, n, x):
  %Equal.sym(Ac.Kid, x, y, K.some.inj(Ac.Kid, x, y, e)) : There(r, hs, n, _)
  ih

def use.on(-b: Bool, -s: Nc.Reads, -ws: Sc.Ws(), -r: Nc.Rejoin, t: A.T(b), g: Listed(r, Sc.W(s))) -> Listed(r, Sc.W(Nc.Reads.use(b, s, ws))):
  %Equal.sym(Bool, b, True{}, t) : Listed(r, Sc.W(Nc.Reads.use(_, s, ws)))
  g

def op.on(+o: Fl.Op, +n: Nat, +hs: Nc.Holes(), more: Nc.Holes() -> Nc.Reads, -ws: Sc.Ws(), -r: Nc.Rejoin, t: A.T(Nc.Op.is_there(o, hs)), g: Listed(r, Sc.W(more(hs)))) -> Listed(r, Sc.W(Nc.Reads.op(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), more, ws))):
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), True{}, t) : Listed(r, Sc.W(Nc.Reads.op(_, Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hs), more, ws)))
  %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.hide(True{}, more(hs))), Sc.W(more(hs)), hide.waits(True{}, more(hs))) : Listed(r, _)
  g

# c goes on with y: what is listed for y is listed for c
def kid.lists(c: Fl.Code, i: Nat, +y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), +ws: Sc.Ws(), +r: Nc.Rejoin, +t: A.T(Ac.Head(c, hs)), e: {Ac.Kid.at(c, i) == Some{y} : Maybe<&2, Ac.Kid>}, ih: There(r, hs, n, y)) ->
  Listed(r, Sc.W(Nc.Code.scan(c, n, hs, ws))):
  match c i:
    case Fl.Code.op{+o, +d} 0n:
      op.on(o, n, hs, k => Nc.Code.scan(d, 1n+n, k, ws), ws, r, t, kid.move(Ac.Kid{d, 1n}, y, r, hs, n, e, ih)(ws))
    case Fl.Code.op{+o, +d} 1n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.op{o, d}, n, hs, ws))), y, e)
    case Fl.Code.push{+f, +as, +d} _:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.push{f, as, d}, n, hs, ws))), y, e)
    case Fl.Code.open{+a, +d} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, r, t, kid.move(Ac.Kid{d, 2n}, y, r, hs, n, e, ih)(ws))
    case Fl.Code.open{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.open{a, d}, n, hs, ws))), y, e)
    case Fl.Code.split{+z, +a, +d} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, r, t, kid.move(Ac.Kid{d, 2n}, y, r, hs, n, e, ih)(ws))
    case Fl.Code.split{+z, +a, +d} 1n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.split{z, a, d}, n, hs, ws))), y, e)
    case Fl.Code.unpair{+a, +d} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 3n+n, hs, ws), ws, r, t, kid.move(Ac.Kid{d, 3n}, y, r, hs, n, e, ih)(ws))
    case Fl.Code.unpair{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.unpair{a, d}, n, hs, ws))), y, e)
    case Fl.Code.pair{+z, +a, +d} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, r, t, kid.move(Ac.Kid{d, 2n}, y, r, hs, n, e, ih)(ws))
    case Fl.Code.pair{+z, +a, +d} 1n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.pair{z, a, d}, n, hs, ws))), y, e)
    case Fl.Code.data{+a, +d} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), ws, r, t, kid.move(Ac.Kid{d, 0n}, y, r, hs, n, e, ih)(ws))
    case Fl.Code.data{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.data{a, d}, n, hs, ws))), y, e)
    case Fl.Code.rfl{+a, +d} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, ws), ws, r, t, kid.move(Ac.Kid{d, 0n}, y, r, hs, n, e, ih)(ws))
    case Fl.Code.rfl{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.rfl{a, d}, n, hs, ws))), y, e)
    case Fl.Code.mat{+a, +k, +h, +m} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), kid.move(Ac.Kid{h, 0n}, y, r, hs, n, e, ih)(Sc.W(Nc.Code.scan(m, n, hs, ws)))))
    case Fl.Code.mat{+a, +k, +h, +m} 1n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, kid.move(Ac.Kid{m, 0n}, y, r, hs, n, e, ih)(ws))))
    case Fl.Code.mat{+a, +k, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.mat{a, k, h, m}, n, hs, ws))), y, e)
    case Fl.Code.norm{+a, +d} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 1n+n, hs, ws), ws, r, t, kid.move(Ac.Kid{d, 1n}, y, r, hs, n, e, ih)(ws))
    case Fl.Code.norm{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.norm{a, d}, n, hs, ws))), y, e)
    case Fl.Code.arm{+a, +k, +w, +h, +o, +m} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), ws, r, t, both.listed(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), r, both.waits(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), kid.move(Ac.Kid{h, w}, y, r, hs, n, e, ih)(Sc.W(Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))))))
    case Fl.Code.arm{+a, +k, +w, +h, +o, +m} 1n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), ws, r, t, both.listed(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), r, both.waits(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), scan.keeps(h, Nat.add(w, n), hs, Sc.W(Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), r, both.listed(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), kid.move(Ac.Kid{o, 0n}, y, r, hs, n, e, ih)(Sc.W(Nc.Code.scan(m, n, hs, ws)))))))
    case Fl.Code.arm{+a, +k, +w, +h, +o, +m} 2n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), ws, r, t, both.listed(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), r, both.waits(u => Nc.Code.scan(h, Nat.add(w, n), hs, u), Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), scan.keeps(h, Nat.add(w, n), hs, Sc.W(Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))), r, both.listed(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(o, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, kid.move(Ac.Kid{m, 0n}, y, r, hs, n, e, ih)(ws))))))
    case Fl.Code.arm{+a, +k, +w, +h, +o, +m} 3n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.arm{a, k, w, h, o, m}, n, hs, ws))), y, e)
    case Fl.Code.more{+a, +h, +m} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), kid.move(Ac.Kid{h, 0n}, y, r, hs, n, e, ih)(Sc.W(Nc.Code.scan(m, n, hs, ws)))))
    case Fl.Code.more{+a, +h, +m} 1n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, kid.move(Ac.Kid{m, 0n}, y, r, hs, n, e, ih)(ws))))
    case Fl.Code.more{+a, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.more{a, h, m}, n, hs, ws))), y, e)
    case Fl.Code.num{+z, +a, +h, +m} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), kid.move(Ac.Kid{h, 0n}, y, r, hs, n, e, ih)(Sc.W(Nc.Code.scan(m, n, hs, ws)))))
    case Fl.Code.num{+z, +a, +h, +m} 1n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, kid.move(Ac.Kid{m, 0n}, y, r, hs, n, e, ih)(ws))))
    case Fl.Code.num{+z, +a, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.num{z, a, h, m}, n, hs, ws))), y, e)
    case Fl.Code.test{+z, +a, +b, +h, +m} 0n:
      use.on(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), kid.move(Ac.Kid{h, 0n}, y, r, hs, n, e, ih)(Sc.W(Nc.Code.scan(m, n, hs, ws)))))
    case Fl.Code.test{+z, +a, +b, +h, +m} 1n:
      use.on(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Nc.Reads.both(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, kid.move(Ac.Kid{m, 0n}, y, r, hs, n, e, ih)(ws))))
    case Fl.Code.test{+z, +a, +b, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.test{z, a, b, h, m}, n, hs, ws))), y, e)
    case Fl.Code.len{+a, +h, +m} 0n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), kid.move(Ac.Kid{h, 1n}, y, r, hs, n, e, ih)(Sc.W(Nc.Code.scan(m, n, hs, ws)))))
    case Fl.Code.len{+a, +h, +m} 1n:
      use.on(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, 1n+n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, kid.move(Ac.Kid{m, 0n}, y, r, hs, n, e, ih)(ws))))
    case Fl.Code.len{+a, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.len{a, h, m}, n, hs, ws))), y, e)
    case Fl.Code.at{+a, +k, +i, +h, +m} 0n:
      use.on(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), kid.move(Ac.Kid{h, 1n}, y, r, hs, n, e, ih)(Sc.W(Nc.Code.scan(m, n, hs, ws)))))
    case Fl.Code.at{+a, +k, +i, +h, +m} 1n:
      use.on(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, 1n+n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, kid.move(Ac.Kid{m, 0n}, y, r, hs, n, e, ih)(ws))))
    case Fl.Code.at{+a, +k, +i, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.at{a, k, i, h, m}, n, hs, ws))), y, e)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 0n:
      use.on(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), kid.move(Ac.Kid{h, 1n}, y, r, hs, n, e, ih)(Sc.W(Nc.Code.scan(m, n, hs, ws)))))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 1n:
      use.on(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Nc.Reads.both(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), ws, r, t, both.listed(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws), r, both.waits(u => Nc.Code.scan(h, 1n+n, hs, u), Nc.Code.scan(m, n, hs, ws)), scan.keeps(h, 1n+n, hs, Sc.W(Nc.Code.scan(m, n, hs, ws)), r, kid.move(Ac.Kid{m, 0n}, y, r, hs, n, e, ih)(ws))))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.put{a, k, i, x, h, m}, n, hs, ws))), y, e)
    case Fl.Code.ret{+a} _:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.ret{a}, n, hs, ws))), y, e)
    case Fl.Code.eval{+a} _:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.eval{a}, n, hs, ws))), y, e)
    case Fl.Code.app{+z, +a, +b} _:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.app{z, a, b}, n, hs, ws))), y, e)
    case Fl.Code.apply{+z, +a, +b} _:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.apply{z, a, b}, n, hs, ws))), y, e)
    case Fl.Code.jump{+f, +as} _:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.jump{f, as}, n, hs, ws))), y, e)
    case Fl.Code.min{+a, +b} _:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.min{a, b}, n, hs, ws))), y, e)
    case Fl.Code.stuck{} _:
      K.none.some(Ac.Kid, Listed(r, Sc.W(Nc.Code.scan(Fl.Code.stuck{}, n, hs, ws))), y, e)

def nexts.kid(c: Fl.Code) -> Ac.Nexts(c, Ac.Want.kid{c}):
  match c:
    case Fl.Code.op{_, _}:
      (0n, {==})
    case Fl.Code.push{_, _, _}:
      Unit{}
    case Fl.Code.open{_, _}:
      (0n, {==})
    case Fl.Code.split{_, _, _}:
      (0n, {==})
    case Fl.Code.unpair{_, _}:
      (0n, {==})
    case Fl.Code.pair{_, _, _}:
      (0n, {==})
    case Fl.Code.data{_, _}:
      (0n, {==})
    case Fl.Code.rfl{_, _}:
      (0n, {==})
    case Fl.Code.mat{_, _, _, _}:
      ((0n, {==}), (1n, {==}))
    case Fl.Code.norm{_, _}:
      (0n, {==})
    case Fl.Code.arm{_, _, _, _, _, _}:
      ((0n, {==}), ((1n, {==}), (2n, {==})))
    case Fl.Code.more{_, _, _}:
      ((0n, {==}), (1n, {==}))
    case Fl.Code.num{_, _, _, _}:
      ((0n, {==}), (1n, {==}))
    case Fl.Code.test{_, _, _, _, _}:
      ((0n, {==}), (1n, {==}))
    case Fl.Code.len{_, _, _}:
      ((0n, {==}), (1n, {==}))
    case Fl.Code.at{_, _, _, _, _}:
      ((0n, {==}), (1n, {==}))
    case Fl.Code.put{_, _, _, _, _, _}:
      ((0n, {==}), (1n, {==}))
    case Fl.Code.ret{_}:
      Unit{}
    case Fl.Code.eval{_}:
      Unit{}
    case Fl.Code.app{_, _, _}:
      Unit{}
    case Fl.Code.apply{_, _, _}:
      Unit{}
    case Fl.Code.jump{_, _}:
      Unit{}
    case Fl.Code.min{_, _}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

# The walk to B
# -------------

# the frame of b, as the list has it
def Of(b: Nc.Beside) -> Nc.Rejoin:
  match b:
    case Nc.Beside{_, _, _, Fl.Frame{g, _}, gs, _}:
      Nc.Rejoin{g, gs}

def Lists(+b: Nc.Beside, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes()) -> Type:
  @+ws: Sc.Ws() -> Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws)))

def Later(+m: Nat, +bs: List<&2, Fl.Block>, +b: Nc.Beside) -> Type:
  @+c: Fl.Code -> @+hs: Nc.Holes() -> @+e: Fl.Val -> @+js: Ac.Fs() -> {Nc.Beside.find(m, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()} -> Lists(b, c, e, hs)

def goes.to(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, +t: A.T(Ac.Head(c, hs)), +s: Fl.Step, q: {Fl.State.step(bs, Fl.State{c, e, js}) == s : Fl.Step},
  h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}) -> {Nc.Beside.find(m, bs, s, hs) == Some{b} : Wa.MB()}:
  Wa.found.on(Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(m, bs, s, hs), b,
    (%q : {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Nc.Beside.find(m, bs, _, hs) : Wa.MB()}; Wa.goes(c, m, bs, hs, t, e, js)), h)

def kid.of(+c: Fl.Code, +c2: Fl.Code, +k: Nat, +n: Nat, +hs: Nc.Holes(), +ws: Sc.Ws(), +r: Nc.Rejoin, +t: A.T(Ac.Head(c, hs)), g: Ac.Good(Ac.Want.kid{c}, c2, k), ih: @+us: Sc.Ws() -> Listed(r, Sc.W(Nc.Code.scan(c2, Nat.add(k, n), hs, us)))) ->
  Listed(r, Sc.W(Nc.Code.scan(c, n, hs, ws))):
  (+i, e) = g
  kid.lists(c, i, Ac.Kid{c2, k}, n, hs, ws, r, t, e, ih)

def more.lists(+c2: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +hs: Nc.Holes(), +r: Nc.Rejoin, +us: Sc.Ws(), h: Listed(r, Sc.W(Nc.Code.scan(c2, Fl.Val.length(Fl.Val.append(e, vs)), hs, us)))) ->
  Listed(r, Sc.W(Nc.Code.scan(c2, Nat.add(Fl.Val.length(vs), Fl.Val.length(e)), hs, us))):
  %Equal.trans(Nat, Fl.Val.length(Fl.Val.append(e, vs)), Nat.add(Fl.Val.length(e), Fl.Val.length(vs)), Nat.add(Fl.Val.length(vs), Fl.Val.length(e)), Vs.length.append(e, vs), K.add.comm(Fl.Val.length(e), Fl.Val.length(vs))) :
    Listed(r, Sc.W(Nc.Code.scan(c2, _, hs, us)))
  h

def act.lists(o: Ac.Act, +m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, +t: A.T(Ac.Head(c, hs)), g: Ac.Act.ok(o, c0 => k0 => Ac.Good(Ac.Want.kid{c}, c0, k0)),
  q: {Fl.State.step(bs, Fl.State{c, e, js}) == Ac.Act.step(o, e, js) : Fl.Step}, h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, b), +ws: Sc.Ws()) ->
  Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))):
  match o:
    case Ac.Act.stay{+d}:
      kid.of(c, d, 0n, Fl.Val.length(e), hs, ws, Of(b), t, g, ih(d, hs, e, js, goes.to(m, bs, c, hs, e, js, b, t, Wa.St(d, e, js), q, h)))
    case Ac.Act.bind{+d, +vs}:
      kid.of(c, d, Fl.Val.length(vs), Fl.Val.length(e), hs, ws, Of(b), t, g,
        +us => more.lists(d, e, vs, hs, Of(b), us, ih(d, hs, Fl.Val.append(e, vs), js, goes.to(m, bs, c, hs, e, js, b, t, Wa.St(d, Fl.Val.append(e, vs), js), q, h), us)))
    case Ac.Act.stuck{}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), b, {==}, Wa.find.stuck(m, bs, hs), goes.to(m, bs, c, hs, e, js, b, t, Fl.Step.stuck{}, q, h))
    case Ac.Act.wrong{}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(m, bs, hs), goes.to(m, bs, c, hs, e, js, b, t, Fl.Step.wrong{}, q, h))

def inner.lists(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, +t: A.T(Ac.Head(c, hs)), i: Ac.Instr(bs, c, hs, e, c0 => k0 => Ac.Good(Ac.Want.kid{c}, c0, k0)),
  h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, b), +ws: Sc.Ws()) -> Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))):
  (o, r) = i
  (g, f) = r
  act.lists(o, m, bs, c, hs, e, js, b, t, g, f(e, A.same.refl(hs, e), js), h, ih, ws)

def plain.lists(z: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, +t: {Ac.Head(c, hs) == z : Bool}, n: A.T(Re.Stops(c)),
  h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, b), +ws: Sc.Ws()) -> Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))):
  match z:
    case True{}:
      inner.lists(m, bs, c, hs, e, js, b, t, Ac.inner(bs, hs, e, Ac.Want.kid{c}, c, t, nexts.kid(c)), h, ih, ws)
    case False{}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), b, {==}, Re.stops(c, m, bs, hs, e, js, t, n), h)

# a cell with a hole
def hole.scan(+o: Fl.Op, +n: Nat, +hs: Nc.Holes(), more: Nc.Holes() -> Nc.Reads, -ws: Sc.Ws(), -r: Nc.Rejoin, p: A.F(Nc.Op.is_there(o, hs)), c: A.T(Nc.Op.is_cell(o)), g: Listed(r, Sc.W(more(Con{n, hs})))) ->
  Listed(r, Sc.W(Nc.Reads.op(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), more, ws))):
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, p) : Listed(r, Sc.W(Nc.Reads.op(_, Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hs), more, ws)))
  %Equal.sym(Bool, Nc.Op.is_cell(o), True{}, c) : Listed(r, Sc.W(Nc.Reads.op(False{}, Nc.Op.holes.if(False{}, _, n, hs), more, ws)))
  %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.hide(False{}, more(Con{n, hs}))), Sc.W(more(Con{n, hs})), hide.waits(False{}, more(Con{n, hs}))) : Listed(r, _)
  g

def one.more(+d: Fl.Code, +e: Fl.Val, +v: Fl.Val, +ks: Nc.Holes(), +r: Nc.Rejoin, +ws: Sc.Ws(), h: Listed(r, Sc.W(Nc.Code.scan(d, Fl.Val.length(Fl.Val.append(e, A.One(v))), ks, ws)))) -> Listed(r, Sc.W(Nc.Code.scan(d, 1n+Fl.Val.length(e), ks, ws))):
  %Equal.trans(Nat, Fl.Val.length(Fl.Val.append(e, A.One(v))), Nat.add(Fl.Val.length(e), 1n), 1n+Fl.Val.length(e), Vs.length.append(e, A.One(v)), K.add.comm(Fl.Val.length(e), 1n)) : Listed(r, Sc.W(Nc.Code.scan(d, _, ks, ws)))
  h

def cell.lists(fe: Bool, me: A.MV(), +m: Nat, +bs: List<&2, Fl.Block>, +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  h: {Nc.Beside.find(m, bs, Re.Cell(fe, me, d, e, js), Con{Fl.Val.length(e), hs}) == Some{b} : Wa.MB()}, ih: Later(m, bs, b), +ws: Sc.Ws()) -> Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.op{o, d}, Fl.Val.length(e), hs, ws))):
  match fe me:
    case True{} Some{+v}:
      hole.scan(o, Fl.Val.length(e), hs, k => Nc.Code.scan(d, 1n+Fl.Val.length(e), k, ws), ws, Of(b), p, c,
        one.more(d, e, v, Con{Fl.Val.length(e), hs}, Of(b), ws, ih(d, Con{Fl.Val.length(e), hs}, Fl.Val.append(e, A.One(v)), js, h, ws)))
    case True{} None{}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.op{o, d}, Fl.Val.length(e), hs, ws))), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), b, {==}, Wa.find.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} Some{_}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.op{o, d}, Fl.Val.length(e), hs, ws))), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), b, {==}, Wa.find.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} None{}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.op{o, d}, Fl.Val.length(e), hs, ws))), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), b, {==}, Wa.find.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)

def op.lists(z: Bool, cell: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, +q: {Nc.Op.is_there(o, hs) == z : Bool}, +c: {Nc.Op.is_cell(o) == cell : Bool},
  h: {Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, b), +ws: Sc.Ws()) -> Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.op{o, d}, Fl.Val.length(e), hs, ws))):
  match z cell:
    case True{} True{}:
      inner.lists(m, bs, Fl.Code.op{o, d}, hs, e, js, b, q, Ac.inner(bs, hs, e, Ac.Want.kid{Fl.Code.op{o, d}}, Fl.Code.op{o, d}, q, nexts.kid(Fl.Code.op{o, d})), h, ih, ws)
    case True{} False{}:
      inner.lists(m, bs, Fl.Code.op{o, d}, hs, e, js, b, q, Ac.inner(bs, hs, e, Ac.Want.kid{Fl.Code.op{o, d}}, Fl.Code.op{o, d}, q, nexts.kid(Fl.Code.op{o, d})), h, ih, ws)
    case False{} True{}:
      cell.lists(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), m, bs, o, d, hs, e, js, b, q, c,
        Wa.found.on(Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Nc.Beside.find(m, bs, Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), Con{Fl.Val.length(e), hs}), b,
          Re.cell.find(m, bs, o, d, e, hs, js, Fl.Val.length(e), Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), {==}, q, c, Re.cell.step(bs, o, d, e, js, Fl.Op.is_fine(o, e), Fl.Op.run(o, e), {==}, {==})), h), ih, ws)
    case False{} False{}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.op{o, d}, Fl.Val.length(e), hs, ws))), Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), b, {==},
        Re.stops(Fl.Code.op{o, d}, m, bs, hs, e, js, q, (%Equal.sym(Bool, Nc.Op.is_cell(o), False{}, c) : A.T(Bool.not(_)); {==})), h)

# a push of a B is the first frame of the list
def push.first(s: Nc.Reads, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +hs: Nc.Holes(), +ws: Sc.Ws(), p: A.T(Nc.Reads.is_beside(s))) -> Listed(Nc.Rejoin{g, Nc.Holes.frame(as, hs)}, Sc.W(Nc.Reads.push(g, as, hs, s, ws))):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      (0n, {==})
    case Nc.Reads{True{}, False{}, +us}:
      K.ff(Listed(Nc.Rejoin{g, Nc.Holes.frame(as, hs)}, us), p)
    case Nc.Reads{False{}, True{}, +us}:
      K.ff(Listed(Nc.Rejoin{g, Nc.Holes.frame(as, hs)}, us), p)
    case Nc.Reads{False{}, False{}, +us}:
      K.ff(Listed(Nc.Rejoin{g, Nc.Holes.frame(as, hs)}, us), p)

# the frames after another push stay in the list
def push.skip(s: Nc.Reads, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), -ws: Sc.Ws(), -r: Nc.Rejoin, p: A.F(Nc.Reads.is_beside(s)), h: Listed(r, Sc.W(s))) -> Listed(r, Sc.W(Nc.Reads.push(g, as, hs, s, ws))):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      K.ft(Listed(r, Con{Nc.Rejoin{g, Nc.Holes.frame(as, hs)}, ws}), p)
    case Nc.Reads{True{}, False{}, _}:
      h
    case Nc.Reads{False{}, True{}, _}:
      h
    case Nc.Reads{False{}, False{}, _}:
      h

# whether d is a B, asked with any list of frames
def b.any(+d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +ws: Sc.Ws(), +z: Bool, p: {Re.Is.b(d, e, hs) == z : Bool}) -> {Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hs, ws)) == z : Bool}:
  Equal.trans(Bool, Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hs, ws)), Re.Is.b(d, e, hs), z,
    beside.flags(Nc.Code.scan(d, Fl.Val.length(e), hs, ws), Nc.Code.scan(d, Fl.Val.length(e), hs, Nil{}), scan.flags(d, Fl.Val.length(e), hs, ws, Nil{})), p)

def push.lists(ok: Bool, v: A.MV(), +m: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, +p: {Re.Is.b(d, e, hs) == ok : Bool},
  h: {Re.Pushed(ok, v, m, bs, g, as, d, e, hs, js) == Some{b} : Wa.MB()}, ih: Later(m, bs, b), +ws: Sc.Ws()) -> Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.push{g, as, d}, Fl.Val.length(e), hs, ws))):
  match ok v:
    case True{} Some{+vs}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, e, hs, Fl.Frame{g, vs}, Nc.Holes.frame(as, hs), js}, b, h) : Listed(Of(_), Sc.W(Nc.Code.scan(Fl.Code.push{g, as, d}, Fl.Val.length(e), hs, ws)))
      push.first(Nc.Code.scan(d, Fl.Val.length(e), hs, ws), g, as, hs, ws, b.any(d, e, hs, ws, True{}, p))
    case False{} Some{+vs}:
      push.skip(Nc.Code.scan(d, Fl.Val.length(e), hs, ws), g, as, hs, ws, Of(b), b.any(d, e, hs, ws, False{}, p), ih(d, hs, e, Con{Fl.Frame{g, vs}, js}, h, ws))
    case True{} None{}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.push{g, as, d}, Fl.Val.length(e), hs, ws))), Re.Pushed(True{}, None{}, m, bs, g, as, d, e, hs, js), Re.Pushed(True{}, None{}, m, bs, g, as, d, e, hs, js), b, {==}, Re.pushed.none(True{}, m, bs, g, as, d, e, hs, js), h)
    case False{} None{}:
      Wa.not.found(Listed(Of(b), Sc.W(Nc.Code.scan(Fl.Code.push{g, as, d}, Fl.Val.length(e), hs, ws))), Re.Pushed(False{}, None{}, m, bs, g, as, d, e, hs, js), Re.Pushed(False{}, None{}, m, bs, g, as, d, e, hs, js), b, {==}, Re.pushed.none(False{}, m, bs, g, as, d, e, hs, js), h)

def code.lists(c: Fl.Code, +m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, b), +ws: Sc.Ws()) ->
  Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))):
  match c:
    case Fl.Code.op{+o, +d}:
      op.lists(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), m, bs, o, d, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.push{+g, +as, +d}:
      push.lists(Re.Is.b(d, e, hs), Fl.Atom.vals(e, as), m, bs, g, as, d, hs, e, js, b, {==}, h, ih, ws)
    case Fl.Code.open{+x0, +x1}:
      plain.lists(Ac.Head(Fl.Code.open{x0, x1}, hs), m, bs, Fl.Code.open{x0, x1}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.split{+x0, +x1, +x2}:
      plain.lists(Ac.Head(Fl.Code.split{x0, x1, x2}, hs), m, bs, Fl.Code.split{x0, x1, x2}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.unpair{+x0, +x1}:
      plain.lists(Ac.Head(Fl.Code.unpair{x0, x1}, hs), m, bs, Fl.Code.unpair{x0, x1}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.pair{+x0, +x1, +x2}:
      plain.lists(Ac.Head(Fl.Code.pair{x0, x1, x2}, hs), m, bs, Fl.Code.pair{x0, x1, x2}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.data{+x0, +x1}:
      plain.lists(Ac.Head(Fl.Code.data{x0, x1}, hs), m, bs, Fl.Code.data{x0, x1}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.rfl{+x0, +x1}:
      plain.lists(Ac.Head(Fl.Code.rfl{x0, x1}, hs), m, bs, Fl.Code.rfl{x0, x1}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      plain.lists(Ac.Head(Fl.Code.mat{x0, x1, x2, x3}, hs), m, bs, Fl.Code.mat{x0, x1, x2, x3}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.norm{+x0, +x1}:
      plain.lists(Ac.Head(Fl.Code.norm{x0, x1}, hs), m, bs, Fl.Code.norm{x0, x1}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      plain.lists(Ac.Head(Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs), m, bs, Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.more{+x0, +x1, +x2}:
      plain.lists(Ac.Head(Fl.Code.more{x0, x1, x2}, hs), m, bs, Fl.Code.more{x0, x1, x2}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      plain.lists(Ac.Head(Fl.Code.num{x0, x1, x2, x3}, hs), m, bs, Fl.Code.num{x0, x1, x2, x3}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      plain.lists(Ac.Head(Fl.Code.test{x0, x1, x2, x3, x4}, hs), m, bs, Fl.Code.test{x0, x1, x2, x3, x4}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.len{+x0, +x1, +x2}:
      plain.lists(Ac.Head(Fl.Code.len{x0, x1, x2}, hs), m, bs, Fl.Code.len{x0, x1, x2}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      plain.lists(Ac.Head(Fl.Code.at{x0, x1, x2, x3, x4}, hs), m, bs, Fl.Code.at{x0, x1, x2, x3, x4}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      plain.lists(Ac.Head(Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs), m, bs, Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.ret{+x0}:
      plain.lists(Ac.Head(Fl.Code.ret{x0}, hs), m, bs, Fl.Code.ret{x0}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.eval{+x0}:
      plain.lists(Ac.Head(Fl.Code.eval{x0}, hs), m, bs, Fl.Code.eval{x0}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.app{+x0, +x1, +x2}:
      plain.lists(Ac.Head(Fl.Code.app{x0, x1, x2}, hs), m, bs, Fl.Code.app{x0, x1, x2}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.apply{+x0, +x1, +x2}:
      plain.lists(Ac.Head(Fl.Code.apply{x0, x1, x2}, hs), m, bs, Fl.Code.apply{x0, x1, x2}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.jump{+x0, +x1}:
      plain.lists(Ac.Head(Fl.Code.jump{x0, x1}, hs), m, bs, Fl.Code.jump{x0, x1}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.min{+x0, +x1}:
      plain.lists(Ac.Head(Fl.Code.min{x0, x1}, hs), m, bs, Fl.Code.min{x0, x1}, hs, e, js, b, {==}, {==}, h, ih, ws)
    case Fl.Code.stuck{}:
      plain.lists(Ac.Head(Fl.Code.stuck{}, hs), m, bs, Fl.Code.stuck{}, hs, e, js, b, {==}, {==}, h, ih, ws)

def find.lists(k: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, h: {Nc.Beside.find(k, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}, +ws: Sc.Ws()) ->
  Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))):
  match k:
    case 0n:
      K.none.some(Nc.Beside, Listed(Of(b), Sc.W(Nc.Code.scan(c, Fl.Val.length(e), hs, ws))), b, h)
    case 1n+(+m):
      code.lists(c, m, bs, hs, e, js, b, h, +c2 => +hs2 => +e2 => +js2 => h2 => +us => find.lists(m, bs, c2, hs2, e2, js2, b, h2, us), ws)

# The block of f
# --------------

def wrong.lists(-G: Type, +k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, h: {Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs) == Some{b} : Wa.MB()}) -> G:
  Wa.not.found(G, Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(k, bs, hs), h)

def start.lists(ok: Bool, +k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +n: Nat, +c: Fl.Code, +e: Fl.Val, q: {Nat.is_eq(n, Fl.Val.length(e)) == ok : Bool},
  h: {Nc.Beside.find(k, bs, Fl.Step.start(ok, c, e, Nil{}), hs) == Some{b} : Wa.MB()}) -> Listed(Of(b), Sc.W(Nc.Code.scan(c, n, hs, Nil{}))):
  match ok:
    case True{}:
      %Equal.sym(Nat, n, Fl.Val.length(e), K.eq.nat(n, Fl.Val.length(e), q)) : Listed(Of(b), Sc.W(Nc.Code.scan(c, _, hs, Nil{})))
      find.lists(k, bs, c, hs, e, Nil{}, b, h, Nil{})
    case False{}:
      wrong.lists(Listed(Of(b), Sc.W(Nc.Code.scan(c, n, hs, Nil{}))), k, bs, hs, b, h)

def block.lists(a: Fl.Block, +k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +e: Fl.Val, h: {Nc.Beside.find(k, bs, Fl.Step.enter(Some{a}, Fl.Way.frame{}, e, Nil{}), hs) == Some{b} : Wa.MB()}) -> Listed(Of(b), Nc.Block.waits(a, hs)):
  match a:
    case Fl.Block{_, Fl.Way.frame{}, +n, +c}:
      start.lists(Nat.is_eq(n, Fl.Val.length(e)), k, bs, hs, b, n, c, e, {==}, h)
    case Fl.Block{_, Fl.Way.run{}, _, _}:
      wrong.lists(Listed(Of(b), Nil{}), k, bs, hs, b, h)
    case Fl.Block{_, Fl.Way.exp{}, _, _}:
      wrong.lists(Listed(Of(b), Nil{}), k, bs, hs, b, h)
    case Fl.Block{_, Fl.Way.fun{_}, _, _}:
      wrong.lists(Listed(Of(b), Nil{}), k, bs, hs, b, h)

# when the machine comes to b in the block a of f, Block.waits lists its frame with the same holes
def lists(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +b: Nc.Beside, q: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>},
  found: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, x) == Some{b} : Wa.MB()}) -> Listed(Of(b), Nc.Block.waits(a, hs)):
  block.lists(a, k, bs, hs, b, Fl.Val.con{x, vs}, (%q : {Nc.Beside.find(k, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{x, vs}, Nil{}), hs) == Some{b} : Wa.MB()}; found))

# A place that the machine comes to
# ---------------------------------

# a state of the block, and the holes of its values
type Spot is Data:
  Spot{s: Fl.State, hs: Nc.Holes()}

def Spot.on(b: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Maybe<&2, Spot>) -> Maybe<&2, Spot>:
  match b hs:
    case None{} Some{h}:
      more(h)
    case _ _:
      None{}

# where the machine is j steps after s. None: it came to a B before, needed a hole, or left the block
def Spot.at(j: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Nc.Holes()) -> Maybe<&2, Spot>:
  match j s:
    case 0n Fl.Step.next{t}:
      Some{Spot{t, hs}}
    case 1n+m Fl.Step.next{Fl.State{+c, +e, +js}}:
      Spot.on(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), h => Spot.at(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), h))
    case _ _:
      None{}

def on.find(b: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -m1: Nc.Holes() -> Maybe<&2, Spot>, -m2: Nc.Holes() -> Wa.MB(), +p: Spot, -z: Wa.MB(), h: {Spot.on(b, hs, m1) == Some{p} : Maybe<&2, Spot>},
  g: @+k: Nc.Holes() -> {m1(k) == Some{p} : Maybe<&2, Spot>} -> {m2(k) == z : Wa.MB()}) -> {Nc.Beside.or(b, hs, m2) == z : Wa.MB()}:
  match b hs:
    case None{} Some{+k}:
      g(k, h)
    case None{} None{}:
      K.none.some(Spot, {None{} == z : Wa.MB()}, p, h)
    case Some{+x} Some{_}:
      K.none.some(Spot, {Some{x} == z : Wa.MB()}, p, h)
    case Some{+x} None{}:
      K.none.some(Spot, {Some{x} == z : Wa.MB()}, p, h)

def Spot.find(+i: Nat, +bs: List<&2, Fl.Block>, p: Spot) -> Wa.MB():
  match p:
    case Spot{t, +ks}:
      Nc.Beside.find(i, bs, Fl.Step.next{t}, ks)

def spot.find(j: Nat, +i: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Nc.Holes(), +t: Fl.State, +ks: Nc.Holes(), h: {Spot.at(j, bs, s, hs) == Some{Spot{t, ks}} : Maybe<&2, Spot>}) ->
  {Nc.Beside.find(Nat.add(j, i), bs, s, hs) == Nc.Beside.find(i, bs, Fl.Step.next{t}, ks) : Wa.MB()}:
  match j s:
    case 0n Fl.Step.next{+r}:
      Equal.cong(Spot, Wa.MB(), p => Spot.find(i, bs, p), Spot{r, hs}, Spot{t, ks}, K.some.inj(Spot, Spot{r, hs}, Spot{t, ks}, h))
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      on.find(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), k => Spot.at(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), k), k => Nc.Beside.find(Nat.add(m, i), bs, Fl.State.step(bs, Fl.State{c, e, js}), k), Spot{t, ks},
        Nc.Beside.find(i, bs, Fl.Step.next{t}, ks), h, +k => g => spot.find(m, i, bs, Fl.State.step(bs, Fl.State{c, e, js}), k, t, ks, g))
    case 0n Fl.Step.done{+v}:
      K.none.some(Spot, {Nc.Beside.find(Nat.add(0n, i), bs, Fl.Step.done{v}, hs) == Nc.Beside.find(i, bs, Fl.Step.next{t}, ks) : Wa.MB()}, Spot{t, ks}, h)
    case 0n Fl.Step.stuck{}:
      K.none.some(Spot, {Nc.Beside.find(Nat.add(0n, i), bs, Fl.Step.stuck{}, hs) == Nc.Beside.find(i, bs, Fl.Step.next{t}, ks) : Wa.MB()}, Spot{t, ks}, h)
    case 0n Fl.Step.wrong{}:
      K.none.some(Spot, {Nc.Beside.find(Nat.add(0n, i), bs, Fl.Step.wrong{}, hs) == Nc.Beside.find(i, bs, Fl.Step.next{t}, ks) : Wa.MB()}, Spot{t, ks}, h)
    case 1n+(+m) Fl.Step.done{+v}:
      K.none.some(Spot, {Nc.Beside.find(Nat.add(1n+m, i), bs, Fl.Step.done{v}, hs) == Nc.Beside.find(i, bs, Fl.Step.next{t}, ks) : Wa.MB()}, Spot{t, ks}, h)
    case 1n+(+m) Fl.Step.stuck{}:
      K.none.some(Spot, {Nc.Beside.find(Nat.add(1n+m, i), bs, Fl.Step.stuck{}, hs) == Nc.Beside.find(i, bs, Fl.Step.next{t}, ks) : Wa.MB()}, Spot{t, ks}, h)
    case 1n+(+m) Fl.Step.wrong{}:
      K.none.some(Spot, {Nc.Beside.find(Nat.add(1n+m, i), bs, Fl.Step.wrong{}, hs) == Nc.Beside.find(i, bs, Fl.Step.next{t}, ks) : Wa.MB()}, Spot{t, ks}, h)

# the machine comes to the push of g before the code d of a B, after j steps with no other B and no use of a hole:
# then Frame.beside finds this B, with each number of steps above j
def finds(+j: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +ks: Nc.Holes(), +ws: Fl.Val,
  at: {Spot.at(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, Nil{}}), hs) == Some{Spot{Fl.State{Fl.Code.push{g, as, d}, e, js}, ks}} : Maybe<&2, Spot>}, p: {Re.Is.b(d, e, ks) == True{} : Bool}, q: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}) ->
  {Nc.Frame.beside(Nat.add(j, 1n+i), bs, hs, Fl.Frame{f, vs}, x) == Some{Nc.Beside{d, e, ks, Fl.Frame{g, ws}, Nc.Holes.frame(as, ks), js}} : Wa.MB()}:
  Equal.trans(Wa.MB(), Nc.Frame.beside(Nat.add(j, 1n+i), bs, hs, Fl.Frame{f, vs}, x), Nc.Beside.find(1n+i, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), ks), Some{Nc.Beside{d, e, ks, Fl.Frame{g, ws}, Nc.Holes.frame(as, ks), js}},
    spot.find(j, 1n+i, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, Nil{}}), hs, Fl.State{Fl.Code.push{g, as, d}, e, js}, ks, at), Re.pushed(i, bs, g, as, d, e, ks, js, True{}, Some{ws}, p, q))
