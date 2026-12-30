# A call beside with more holes, or with fewer
# ============================================
#
# A set of holes is under two others when each of its levels is in one of them. When the call that starts after k
# steps is found with both, then also with the set under them (cover), and with fewer holes it is found, too (fewer).
# And the call is the state after k steps, whatever the holes are (at).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./acts.bend as Ac
import ./scan.bend as Sc
import ./walk.bend as Wa

def Under(hc: Nc.Holes(), +ha: Nc.Holes(), +hb: Nc.Holes()) -> Bool:
  match hc:
    case Nil{}:
      True{}
    case Con{+j, rest}:
      Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j)) && Under(rest, ha, hb)

def or.false(a: Bool, -b: Bool, p: A.F(a), q: A.F(b)) -> A.F(Bool.or(a, b)):
  match a:
    case True{}:
      K.ft(A.F(True{}), p)
    case False{}:
      q

def same.has(b: Bool, +i: Nat, +j: Nat, -c: Bool, +ha: Nc.Holes(), +hb: Nc.Holes(), e: {Nat.is_eq(j, i) == b : Bool}, +t: A.T(Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j))), fa: A.F(Nc.Holes.has(ha, i)), fb: A.F(Nc.Holes.has(hb, i)), q: A.F(c)) ->
  A.F(Bool.or(b, c)):
  match b:
    case True{}:
      K.ft(A.F(True{}), Equal.trans(Bool, True{}, Bool.or(Nc.Holes.has(ha, i), Nc.Holes.has(hb, i)), False{},
        Equal.sym(Bool, Bool.or(Nc.Holes.has(ha, i), Nc.Holes.has(hb, i)), True{}, (%K.eq.nat(j, i, e) : A.T(Bool.or(Nc.Holes.has(ha, _), Nc.Holes.has(hb, _))); t)), or.false(Nc.Holes.has(ha, i), Nc.Holes.has(hb, i), fa, fb)))
    case False{}:
      q

# a level that is in none of the two is not in the set under them
def under.at(hc: Nc.Holes(), +ha: Nc.Holes(), +hb: Nc.Holes(), +i: Nat, +u: A.T(Under(hc, ha, hb)), +fa: A.F(Nc.Holes.has(ha, i)), +fb: A.F(Nc.Holes.has(hb, i))) -> A.F(Nc.Holes.has(hc, i)):
  match hc:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      same.has(Nat.is_eq(j, i), i, j, Nc.Holes.has(rest, i), ha, hb, {==}, K.and.l(Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j)), Under(rest, ha, hb), u), fa, fb,
        under.at(rest, ha, hb, i, K.and.r(Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j)), Under(rest, ha, hb), u), fa, fb))

def or.wide(a: Bool, b: Bool, c: Bool, h: A.T(Bool.or(a, b))) -> A.T(Bool.or(Bool.or(c, a), b)):
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      h

def or.wide2(a: Bool, b: Bool, c: Bool, h: A.T(Bool.or(a, b))) -> A.T(Bool.or(a, Bool.or(c, b))):
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      h

def under.wide(hc: Nc.Holes(), +ha: Nc.Holes(), +hb: Nc.Holes(), +n: Nat, +u: A.T(Under(hc, ha, hb))) -> A.T(Under(hc, Con{n, ha}, hb)):
  match hc:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(Bool.or(Nc.Holes.has(Con{n, ha}, j), Nc.Holes.has(hb, j)), Under(rest, Con{n, ha}, hb),
        or.wide(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j), Nat.is_eq(n, j), K.and.l(Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j)), Under(rest, ha, hb), u)),
        under.wide(rest, ha, hb, n, K.and.r(Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j)), Under(rest, ha, hb), u)))

def under.wide2(hc: Nc.Holes(), +ha: Nc.Holes(), +hb: Nc.Holes(), +n: Nat, +u: A.T(Under(hc, ha, hb))) -> A.T(Under(hc, ha, Con{n, hb})):
  match hc:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(Con{n, hb}, j)), Under(rest, ha, Con{n, hb}),
        or.wide2(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j), Nat.is_eq(n, j), K.and.l(Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j)), Under(rest, ha, hb), u)),
        under.wide2(rest, ha, hb, n, K.and.r(Bool.or(Nc.Holes.has(ha, j), Nc.Holes.has(hb, j)), Under(rest, ha, hb), u)))

def has.first(+n: Nat, +hs: Nc.Holes()) -> A.T(Nc.Holes.has(Con{n, hs}, n)):
  %Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) : A.T(Bool.or(_, Nc.Holes.has(hs, n)))
  {==}

def or.i(a: Bool, -b: Bool, h: A.T(a)) -> A.T(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(A.T(Bool.or(False{}, b)), h)

def or.j(a: Bool, -b: Bool, h: A.T(b)) -> A.T(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# What a code uses
# ----------------

def not.f(a: Bool, h: A.F(a)) -> A.T(Bool.not(a)):
  match a:
    case True{}:
      K.ft(A.T(False{}), h)
    case False{}:
      {==}

def atom.cover(a: Fl.Atom, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Under(hc, ha, hb)), ta: A.T(Nc.Atom.is_there(a, ha)), tb: A.T(Nc.Atom.is_there(a, hb))) -> A.T(Nc.Atom.is_there(a, hc)):
  match a:
    case Fl.Atom.loc{+i}:
      not.f(Nc.Holes.has(hc, i), under.at(hc, ha, hb, i, u, K.not.t(Nc.Holes.has(ha, i), ta), K.not.t(Nc.Holes.has(hb, i), tb)))
    case Fl.Atom.imm{_}:
      {==}

def atoms.cover(as: List<&2, Fl.Atom>, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Under(hc, ha, hb)), +ta: A.T(Nc.Atoms.are_there(as, ha)), +tb: A.T(Nc.Atoms.are_there(as, hb))) -> A.T(Nc.Atoms.are_there(as, hc)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.and.i(Nc.Atom.is_there(a, hc), Nc.Atoms.are_there(rest, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atoms.are_there(rest, ha), ta), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atoms.are_there(rest, hb), tb)),
        atoms.cover(rest, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atoms.are_there(rest, ha), ta), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atoms.are_there(rest, hb), tb)))

def op.cover(o: Fl.Op, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Under(hc, ha, hb)), +ta: A.T(Nc.Op.is_there(o, ha)), +tb: A.T(Nc.Op.is_there(o, hb))) -> A.T(Nc.Op.is_there(o, hc)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(b, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), ta), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), tb)), atom.cover(b, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), ta), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), tb)))
    case Fl.Op.con{+a, +b}:
      K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(b, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), ta), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), tb)), atom.cover(b, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), ta), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), tb)))
    case Fl.Op.ctor{_, +as}:
      atoms.cover(as, ha, hb, hc, u, ta, tb)
    case Fl.Op.fun{_, +as}:
      atoms.cover(as, ha, hb, hc, u, ta, tb)
    case Fl.Op.exp{_, +as}:
      atoms.cover(as, ha, hb, hc, u, ta, tb)
    case Fl.Op.prim{_, +a, +b}:
      K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(b, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), ta), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), tb)), atom.cover(b, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), ta), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), tb)))
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      K.and.i(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(b, hc) && Nc.Atom.is_there(x, hc), Nc.Atom.is_there(y, hc), K.and.i(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(b, hc), Nc.Atom.is_there(x, hc), K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(b, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Atom.is_there(x, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha) && Nc.Atom.is_there(x, ha), Nc.Atom.is_there(y, ha), ta))), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb), Nc.Atom.is_there(x, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb) && Nc.Atom.is_there(x, hb), Nc.Atom.is_there(y, hb), tb)))), atom.cover(b, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Atom.is_there(x, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha) && Nc.Atom.is_there(x, ha), Nc.Atom.is_there(y, ha), ta))), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb), Nc.Atom.is_there(x, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb) && Nc.Atom.is_there(x, hb), Nc.Atom.is_there(y, hb), tb))))), atom.cover(x, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Atom.is_there(x, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha) && Nc.Atom.is_there(x, ha), Nc.Atom.is_there(y, ha), ta)), K.and.r(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb), Nc.Atom.is_there(x, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb) && Nc.Atom.is_there(x, hb), Nc.Atom.is_there(y, hb), tb)))), atom.cover(y, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha) && Nc.Atom.is_there(x, ha), Nc.Atom.is_there(y, ha), ta), K.and.r(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb) && Nc.Atom.is_there(x, hb), Nc.Atom.is_there(y, hb), tb)))
    case Fl.Op.whole{+a}:
      atom.cover(a, ha, hb, hc, u, ta, tb)

# What the walk over a code says
# ------------------------------

def Calls(s: Nc.Reads) -> Bool:
  match s:
    case Nc.Reads{_, c, _}:
      c

# s uses no hole, and makes a call when t does
def Sure(+s: Nc.Reads, +t: Nc.Reads) -> Data:
  K.P2(A.T(Sc.There(s)), {Calls(s) == Calls(t) : Bool})

def use.sure(-a: Bool, -c: Bool, -s: Nc.Reads, -t: Nc.Reads, -ws: Sc.Ws(), -us: Sc.Ws(), ta: A.T(a), tc: A.T(c), h: Sure(s, t)) -> Sure(Nc.Reads.use(c, s, ws), Nc.Reads.use(a, t, us)):
  %Equal.sym(Bool, a, True{}, ta) : Sure(Nc.Reads.use(c, s, ws), Nc.Reads.use(_, t, us))
  %Equal.sym(Bool, c, True{}, tc) : Sure(Nc.Reads.use(_, s, ws), t)
  h

def hide.calls(b: Bool, s: Nc.Reads) -> {Calls(Nc.Reads.hide(b, s)) == Calls(s) : Bool}:
  match s:
    case Nc.Reads{_, _, _}:
      {==}

def hide.sure(s: Nc.Reads, t: Nc.Reads, h: Sure(s, t)) -> Sure(Nc.Reads.hide(True{}, s), Nc.Reads.hide(True{}, t)):
  match s t:
    case Nc.Reads{_, _, _} Nc.Reads{_, _, _}:
      h

def op.sure(+o: Fl.Op, +n: Nat, +ha: Nc.Holes(), +hc: Nc.Holes(), ma: Nc.Holes() -> Nc.Reads, mc: Nc.Holes() -> Nc.Reads, -ws: Sc.Ws(), -us: Sc.Ws(), ta: A.T(Nc.Op.is_there(o, ha)), tc: A.T(Nc.Op.is_there(o, hc)), h: Sure(mc(hc), ma(ha))) ->
  Sure(Nc.Reads.op(Nc.Op.is_there(o, hc), Nc.Op.holes(o, n, hc), mc, ws), Nc.Reads.op(Nc.Op.is_there(o, ha), Nc.Op.holes(o, n, ha), ma, us)):
  %Equal.sym(Bool, Nc.Op.is_there(o, ha), True{}, ta) : Sure(Nc.Reads.op(Nc.Op.is_there(o, hc), Nc.Op.holes(o, n, hc), mc, ws), Nc.Reads.op(_, Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, ha), ma, us))
  %Equal.sym(Bool, Nc.Op.is_there(o, hc), True{}, tc) : Sure(Nc.Reads.op(_, Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hc), mc, ws), Nc.Reads.hide(True{}, ma(ha)))
  hide.sure(mc(hc), ma(ha), h)

def push.calls(s: Nc.Reads, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), -ws: Sc.Ws()) -> A.T(Calls(Nc.Reads.push(g, as, hs, s, ws))):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      {==}
    case Nc.Reads{True{}, False{}, _}:
      {==}
    case Nc.Reads{False{}, True{}, _}:
      {==}
    case Nc.Reads{False{}, False{}, _}:
      {==}

def push.on(s: Nc.Reads, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), -ws: Sc.Ws(), t: A.T(Nc.Atoms.are_there(as, hs)), h: A.T(Sc.There(s))) -> A.T(Sc.There(Nc.Reads.push(g, as, hs, s, ws))):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      t
    case Nc.Reads{True{}, False{}, _}:
      t
    case Nc.Reads{False{}, True{}, +us}:
      K.ff(A.T(Sc.There(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, True{}, us}, ws))), h)
    case Nc.Reads{False{}, False{}, +us}:
      K.ff(A.T(Sc.There(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, us}, ws))), h)

def push.sure(+s: Nc.Reads, +t: Nc.Reads, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -ha: Nc.Holes(), -hc: Nc.Holes(), -ws: Sc.Ws(), -us: Sc.Ws(), tc: A.T(Nc.Atoms.are_there(as, hc)), h: Sure(s, t)) ->
  Sure(Nc.Reads.push(g, as, hc, s, ws), Nc.Reads.push(g, as, ha, t, us)):
  (x, _) = h
  (push.on(s, g, as, hc, ws, tc, x), Equal.trans(Bool, Calls(Nc.Reads.push(g, as, hc, s, ws)), True{}, Calls(Nc.Reads.push(g, as, ha, t, us)), push.calls(s, g, as, hc, ws),
    Equal.sym(Bool, Calls(Nc.Reads.push(g, as, ha, t, us)), True{}, push.calls(t, g, as, ha, us))))

def W(s: Nc.Reads) -> Sc.Ws():
  Nc.Reads.waits(s)

def both.split(h: Sc.Ws() -> Nc.Reads, m: Nc.Reads, g: A.T(Sc.There(Nc.Reads.both(h, m)))) -> K.P2(A.T(Sc.There(m)), A.T(Sc.There(h(W(m))))):
  match m:
    case Nc.Reads{+t, +c, +ws}:
      Sc.join.there(t, c, h(ws), g)

def join.sure(+a: Bool, +b: Bool, +c: Bool, +d: Bool, s: Nc.Reads, t: Nc.Reads, p: A.T(a), q: {c == d : Bool}, g: Sure(s, t)) -> Sure(Nc.Reads.join(a, c, s), Nc.Reads.join(b, d, t)):
  match s t:
    case Nc.Reads{+x, +y, _} Nc.Reads{_, +w, _}:
      (e, f) = g
      (K.and.i(a, x, p, e), K.cong2(Bool, Bool, Bool, i => j => Bool.or(i, j), c, d, y, w, q, f))

def both.sure(h: Sc.Ws() -> Nc.Reads, h2: Sc.Ws() -> Nc.Reads, m: Nc.Reads, m2: Nc.Reads, g: Sure(m, m2), f: Sure(h(W(m)), h2(W(m2)))) -> Sure(Nc.Reads.both(h, m), Nc.Reads.both(h2, m2)):
  match m m2:
    case Nc.Reads{+a, +c, +ws} Nc.Reads{+b, +d, +us}:
      (p, q) = g
      join.sure(a, b, c, d, h(ws), h2(us), p, q, f)

# a code with one next code, with two and with three
def Good(+c: Fl.Code, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes()) -> Type:
  @+n: Nat -> @+wa: Sc.Ws() -> @+wb: Sc.Ws() -> @+wc: Sc.Ws() -> A.T(Sc.There(Nc.Code.scan(c, n, ha, wa))) -> A.T(Sc.There(Nc.Code.scan(c, n, hb, wb))) -> Sure(Nc.Code.scan(c, n, hc, wc), Nc.Code.scan(c, n, ha, wa))

def two.cover(+h: Fl.Code, +m: Fl.Code, +i: Nat, +n: Nat, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +wa: Sc.Ws(), +wb: Sc.Ws(), +wc: Sc.Ws(), fh: Good(h, ha, hb, hc), fm: Good(m, ha, hb, hc),
  +a: A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, i, ha, r), Nc.Code.scan(m, n, ha, wa)))), +b: A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, i, hb, r), Nc.Code.scan(m, n, hb, wb))))) ->
  Sure(Nc.Reads.both(r => Nc.Code.scan(h, i, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(h, i, ha, r), Nc.Code.scan(m, n, ha, wa))):
  both.sure(r => Nc.Code.scan(h, i, hc, r), r => Nc.Code.scan(h, i, ha, r), Nc.Code.scan(m, n, hc, wc), Nc.Code.scan(m, n, ha, wa),
    fm(n, wa, wb, wc, K.p2.fst(A.T(Sc.There(Nc.Code.scan(m, n, ha, wa))), A.T(Sc.There(Nc.Code.scan(h, i, ha, W(Nc.Code.scan(m, n, ha, wa))))), both.split(r => Nc.Code.scan(h, i, ha, r), Nc.Code.scan(m, n, ha, wa), a)),
      K.p2.fst(A.T(Sc.There(Nc.Code.scan(m, n, hb, wb))), A.T(Sc.There(Nc.Code.scan(h, i, hb, W(Nc.Code.scan(m, n, hb, wb))))), both.split(r => Nc.Code.scan(h, i, hb, r), Nc.Code.scan(m, n, hb, wb), b))),
    fh(i, W(Nc.Code.scan(m, n, ha, wa)), W(Nc.Code.scan(m, n, hb, wb)), W(Nc.Code.scan(m, n, hc, wc)), K.p2.snd(A.T(Sc.There(Nc.Code.scan(m, n, ha, wa))), A.T(Sc.There(Nc.Code.scan(h, i, ha, W(Nc.Code.scan(m, n, ha, wa))))), both.split(r => Nc.Code.scan(h, i, ha, r), Nc.Code.scan(m, n, ha, wa), a)),
      K.p2.snd(A.T(Sc.There(Nc.Code.scan(m, n, hb, wb))), A.T(Sc.There(Nc.Code.scan(h, i, hb, W(Nc.Code.scan(m, n, hb, wb))))), both.split(r => Nc.Code.scan(h, i, hb, r), Nc.Code.scan(m, n, hb, wb), b))))

def arm.cover(+h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +i: Nat, +n: Nat, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +wa: Sc.Ws(), +wb: Sc.Ws(), +wc: Sc.Ws(), fh: Good(h, ha, hb, hc), fo: Good(o, ha, hb, hc), fm: Good(m, ha, hb, hc),
  +a: A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, i, ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))))), +b: A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, i, hb, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb)))))) ->
  Sure(Nc.Reads.both(r => Nc.Code.scan(h, i, hc, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hc, r), Nc.Code.scan(m, n, hc, wc))), Nc.Reads.both(r => Nc.Code.scan(h, i, ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa)))):
  both.sure(r => Nc.Code.scan(h, i, hc, r), r => Nc.Code.scan(h, i, ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa)),
    two.cover(o, m, n, n, ha, hb, hc, wa, wb, wc, fo, fm, K.p2.fst(A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), A.T(Sc.There(Nc.Code.scan(h, i, ha, W(Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa)))))), both.split(r => Nc.Code.scan(h, i, ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa)), a)),
      K.p2.fst(A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), A.T(Sc.There(Nc.Code.scan(h, i, hb, W(Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb)))))), both.split(r => Nc.Code.scan(h, i, hb, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb)), b))),
    fh(i, W(Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))), W(Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb))), W(Nc.Reads.both(r => Nc.Code.scan(o, n, hc, r), Nc.Code.scan(m, n, hc, wc))), K.p2.snd(A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), A.T(Sc.There(Nc.Code.scan(h, i, ha, W(Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa)))))), both.split(r => Nc.Code.scan(h, i, ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa)), a)),
      K.p2.snd(A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), A.T(Sc.There(Nc.Code.scan(h, i, hb, W(Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb)))))), both.split(r => Nc.Code.scan(h, i, hb, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb)), b))))

# a code that uses no hole of ha and none of hb uses none of hc
def scan.cover(c: Fl.Code, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Under(hc, ha, hb)), +n: Nat, +wa: Sc.Ws(), +wb: Sc.Ws(), +wc: Sc.Ws(), +pa: A.T(Sc.There(Nc.Code.scan(c, n, ha, wa))), +pb: A.T(Sc.There(Nc.Code.scan(c, n, hb, wb)))) ->
  Sure(Nc.Code.scan(c, n, hc, wc), Nc.Code.scan(c, n, ha, wa)):
  match c:
    case Fl.Code.op{+o, +d}:
      op.sure(o, n, ha, hc, h => Nc.Code.scan(d, 1n+n, h, wa), h => Nc.Code.scan(d, 1n+n, h, wc), wc, wa, K.p2.fst(A.T(Nc.Op.is_there(o, ha)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, ha, wa))), Sc.op.there(Nc.Op.is_there(o, ha), Nc.Op.is_cell(o), n, ha, h => Nc.Code.scan(d, 1n+n, h, wa), wa, pa)),
        op.cover(o, ha, hb, hc, u, K.p2.fst(A.T(Nc.Op.is_there(o, ha)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, ha, wa))), Sc.op.there(Nc.Op.is_there(o, ha), Nc.Op.is_cell(o), n, ha, h => Nc.Code.scan(d, 1n+n, h, wa), wa, pa)), K.p2.fst(A.T(Nc.Op.is_there(o, hb)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, hb, wb))), Sc.op.there(Nc.Op.is_there(o, hb), Nc.Op.is_cell(o), n, hb, h => Nc.Code.scan(d, 1n+n, h, wb), wb, pb))),
        scan.cover(d, ha, hb, hc, u, 1n+n, wa, wb, wc, K.p2.snd(A.T(Nc.Op.is_there(o, ha)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, ha, wa))), Sc.op.there(Nc.Op.is_there(o, ha), Nc.Op.is_cell(o), n, ha, h => Nc.Code.scan(d, 1n+n, h, wa), wa, pa)), K.p2.snd(A.T(Nc.Op.is_there(o, hb)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, hb, wb))), Sc.op.there(Nc.Op.is_there(o, hb), Nc.Op.is_cell(o), n, hb, h => Nc.Code.scan(d, 1n+n, h, wb), wb, pb))))
    case Fl.Code.push{+g, +as, +d}:
      push.sure(Nc.Code.scan(d, n, hc, wc), Nc.Code.scan(d, n, ha, wa), g, as, ha, hc, wc, wa, atoms.cover(as, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atoms.are_there(as, ha)), A.T(Sc.There(Nc.Code.scan(d, n, ha, wa))), Sc.push.there(Nc.Code.scan(d, n, ha, wa), g, as, ha, wa, pa)), K.p2.fst(A.T(Nc.Atoms.are_there(as, hb)), A.T(Sc.There(Nc.Code.scan(d, n, hb, wb))), Sc.push.there(Nc.Code.scan(d, n, hb, wb), g, as, hb, wb, pb))),
        scan.cover(d, ha, hb, hc, u, n, wa, wb, wc, K.p2.snd(A.T(Nc.Atoms.are_there(as, ha)), A.T(Sc.There(Nc.Code.scan(d, n, ha, wa))), Sc.push.there(Nc.Code.scan(d, n, ha, wa), g, as, ha, wa, pa)), K.p2.snd(A.T(Nc.Atoms.are_there(as, hb)), A.T(Sc.There(Nc.Code.scan(d, n, hb, wb))), Sc.push.there(Nc.Code.scan(d, n, hb, wb), g, as, hb, wb, pb))))
    case Fl.Code.open{+a, +d}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Code.scan(d, 2n+n, hc, wc), Nc.Code.scan(d, 2n+n, ha, wa), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 2n+n, hb, wb), wb, pb))),
        scan.cover(d, ha, hb, hc, u, 2n+n, wa, wb, wc, K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 2n+n, hb, wb), wb, pb))))
    case Fl.Code.split{_, +a, +d}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Code.scan(d, 2n+n, hc, wc), Nc.Code.scan(d, 2n+n, ha, wa), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 2n+n, hb, wb), wb, pb))),
        scan.cover(d, ha, hb, hc, u, 2n+n, wa, wb, wc, K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 2n+n, hb, wb), wb, pb))))
    case Fl.Code.unpair{+a, +d}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Code.scan(d, 3n+n, hc, wc), Nc.Code.scan(d, 3n+n, ha, wa), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 3n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 3n+n, ha, wa), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 3n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 3n+n, ha, wa), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 3n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 3n+n, hb, wb), wb, pb))),
        scan.cover(d, ha, hb, hc, u, 3n+n, wa, wb, wc, K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 3n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 3n+n, ha, wa), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 3n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 3n+n, hb, wb), wb, pb))))
    case Fl.Code.pair{_, +a, +d}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Code.scan(d, 2n+n, hc, wc), Nc.Code.scan(d, 2n+n, ha, wa), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 2n+n, hb, wb), wb, pb))),
        scan.cover(d, ha, hb, hc, u, 2n+n, wa, wb, wc, K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 2n+n, ha, wa), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 2n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 2n+n, hb, wb), wb, pb))))
    case Fl.Code.data{+a, +d}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Code.scan(d, n, hc, wc), Nc.Code.scan(d, n, ha, wa), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, n, ha, wa), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, n, ha, wa), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, n, hb, wb), wb, pb))),
        scan.cover(d, ha, hb, hc, u, n, wa, wb, wc, K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, n, ha, wa), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, n, hb, wb), wb, pb))))
    case Fl.Code.rfl{+a, +d}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Code.scan(d, n, hc, wc), Nc.Code.scan(d, n, ha, wa), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, n, ha, wa), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, n, ha, wa), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, n, hb, wb), wb, pb))),
        scan.cover(d, ha, hb, hc, u, n, wa, wb, wc, K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, n, ha, wa), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, n, hb, wb), wb, pb))))
    case Fl.Code.mat{+a, _, +h, +m}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Reads.both(r => Nc.Code.scan(h, n, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))),
        two.cover(h, m, n, n, ha, hb, hc, wa, wb, wc, +n2 => +xa => +xb => +xc => p => q => scan.cover(h, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(m, ha, hb, hc, u, n2, xa, xb, xc, p, q), K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))
    case Fl.Code.norm{+a, +d}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Code.scan(d, 1n+n, hc, wc), Nc.Code.scan(d, 1n+n, ha, wa), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 1n+n, ha, wa), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 1n+n, ha, wa), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 1n+n, hb, wb), wb, pb))),
        scan.cover(d, ha, hb, hc, u, 1n+n, wa, wb, wc, K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, ha, wa))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Code.scan(d, 1n+n, ha, wa), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Code.scan(d, 1n+n, hb, wb))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Code.scan(d, 1n+n, hb, wb), wb, pb))))
    case Fl.Code.arm{+a, _, +w, +h, +o, +m}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), hc, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hc, r), Nc.Code.scan(m, n, hc, wc))), Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), hb, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb))))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), hb, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb))), wb, pb))),
        arm.cover(h, o, m, Nat.add(w, n), n, ha, hb, hc, wa, wb, wc, +n2 => +xa => +xb => +xc => p => q => scan.cover(h, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(o, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(m, ha, hb, hc, u, n2, xa, xb, xc, p, q), K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), ha, r), Nc.Reads.both(r => Nc.Code.scan(o, n, ha, r), Nc.Code.scan(m, n, ha, wa))), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), hb, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb))))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, Nat.add(w, n), hb, r), Nc.Reads.both(r => Nc.Code.scan(o, n, hb, r), Nc.Code.scan(m, n, hb, wb))), wb, pb))))
    case Fl.Code.more{+a, +h, +m}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Reads.both(r => Nc.Code.scan(h, n, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))),
        two.cover(h, m, n, n, ha, hb, hc, wa, wb, wc, +n2 => +xa => +xb => +xc => p => q => scan.cover(h, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(m, ha, hb, hc, u, n2, xa, xb, xc, p, q), K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))
    case Fl.Code.num{_, +a, +h, +m}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Reads.both(r => Nc.Code.scan(h, n, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))),
        two.cover(h, m, n, n, ha, hb, hc, wa, wb, wc, +n2 => +xa => +xb => +xc => p => q => scan.cover(h, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(m, ha, hb, hc, u, n2, xa, xb, xc, p, q), K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))
    case Fl.Code.test{_, +a, +b, +h, +m}:
      use.sure(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(b, hc), Nc.Reads.both(r => Nc.Code.scan(h, n, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(b, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa))), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb)))), atom.cover(b, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa))), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))),
        two.cover(h, m, n, n, ha, hb, hc, wa, wb, wc, +n2 => +xa => +xb => +xc => p => q => scan.cover(h, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(m, ha, hb, hc, u, n2, xa, xb, xc, p, q), K.p2.snd(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Reads.both(r => Nc.Code.scan(h, n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb), Nc.Reads.both(r => Nc.Code.scan(h, n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))
    case Fl.Code.len{+a, +h, +m}:
      use.sure(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hc), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), atom.cover(a, ha, hb, hc, u, K.p2.fst(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.fst(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))),
        two.cover(h, m, 1n+n, n, ha, hb, hc, wa, wb, wc, +n2 => +xa => +xb => +xc => p => q => scan.cover(h, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(m, ha, hb, hc, u, n2, xa, xb, xc, p, q), K.p2.snd(A.T(Nc.Atom.is_there(a, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      use.sure(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc) && Nc.Atom.is_there(i, hc), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.and.i(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc), Nc.Atom.is_there(i, hc), K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(k, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(k, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)))), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(k, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))), atom.cover(k, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(k, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)))), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(k, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb)))))), atom.cover(i, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa))), K.and.r(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))),
        two.cover(h, m, 1n+n, n, ha, hb, hc, wa, wb, wc, +n2 => +xa => +xb => +xc => p => q => scan.cover(h, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(m, ha, hb, hc, u, n2, xa, xb, xc, p, q), K.p2.snd(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      use.sure(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha), Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc) && Nc.Atom.is_there(i, hc) && Nc.Atom.is_there(x, hc), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hc, r), Nc.Code.scan(m, n, hc, wc)), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wc, wa, K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.and.i(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc) && Nc.Atom.is_there(i, hc), Nc.Atom.is_there(x, hc), K.and.i(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc), Nc.Atom.is_there(i, hc), K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(k, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(k, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(x, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa))))), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(k, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(x, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb)))))), atom.cover(k, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(k, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(x, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa))))), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(k, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(x, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))))), atom.cover(i, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(x, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)))), K.and.r(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(x, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb)))))), atom.cover(x, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(x, ha), K.p2.fst(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa))), K.and.r(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(x, hb), K.p2.fst(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))),
        two.cover(h, m, 1n+n, n, ha, hb, hc, wa, wb, wc, +n2 => +xa => +xb => +xc => p => q => scan.cover(h, ha, hb, hc, u, n2, xa, xb, xc, p, q), +n2 => +xa => +xb => +xc => p => q => scan.cover(m, ha, hb, hc, u, n2, xa, xb, xc, p, q), K.p2.snd(A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)))), Sc.use.there(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, ha, r), Nc.Code.scan(m, n, ha, wa)), wa, pa)), K.p2.snd(A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb)), A.T(Sc.There(Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)))), Sc.use.there(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb), Nc.Reads.both(r => Nc.Code.scan(h, 1n+n, hb, r), Nc.Code.scan(m, n, hb, wb)), wb, pb))))
    case Fl.Code.ret{+a}:
      (atom.cover(a, ha, hb, hc, u, pa, pb), {==})
    case Fl.Code.eval{+a}:
      (atom.cover(a, ha, hb, hc, u, pa, pb), {==})
    case Fl.Code.app{_, +f, +x}:
      (K.and.i(Nc.Atom.is_there(f, hc), Nc.Atom.is_there(x, hc), atom.cover(f, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(f, ha), Nc.Atom.is_there(x, ha), pa), K.and.l(Nc.Atom.is_there(f, hb), Nc.Atom.is_there(x, hb), pb)), atom.cover(x, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(f, ha), Nc.Atom.is_there(x, ha), pa), K.and.r(Nc.Atom.is_there(f, hb), Nc.Atom.is_there(x, hb), pb))), {==})
    case Fl.Code.apply{_, +f, +x}:
      (K.and.i(Nc.Atom.is_there(f, hc), Nc.Atom.is_there(x, hc), atom.cover(f, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(f, ha), Nc.Atom.is_there(x, ha), pa), K.and.l(Nc.Atom.is_there(f, hb), Nc.Atom.is_there(x, hb), pb)), atom.cover(x, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(f, ha), Nc.Atom.is_there(x, ha), pa), K.and.r(Nc.Atom.is_there(f, hb), Nc.Atom.is_there(x, hb), pb))), {==})
    case Fl.Code.min{+a, +b}:
      (K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(b, hc), atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), pa), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), pb)), atom.cover(b, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), pa), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), pb))), {==})
    case Fl.Code.jump{_, +as}:
      (atoms.cover(as, ha, hb, hc, u, pa, pb), {==})
    case Fl.Code.stuck{}:
      ({==}, {==})

def beside.flags(s: Nc.Reads, t: Nc.Reads, h: Sure(s, t), g: A.T(Nc.Reads.is_beside(t))) -> A.T(Nc.Reads.is_beside(s)):
  match s t:
    case Nc.Reads{+x, +c, _} Nc.Reads{+y, +d, _}:
      (p, q) = h
      K.and.i(x, c, p, Equal.trans(Bool, c, d, True{}, q, K.and.r(y, d, g)))

def beside.cover(+d: Fl.Code, +n: Nat, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Under(hc, ha, hb)), +a: A.T(Nc.Reads.is_beside(Nc.Code.scan(d, n, ha, Nil{}))), +b: A.T(Nc.Reads.is_beside(Nc.Code.scan(d, n, hb, Nil{})))) ->
  A.T(Nc.Reads.is_beside(Nc.Code.scan(d, n, hc, Nil{}))):
  beside.flags(Nc.Code.scan(d, n, hc, Nil{}), Nc.Code.scan(d, n, ha, Nil{}),
    scan.cover(d, ha, hb, hc, u, n, Nil{}, Nil{}, Nil{}, Sc.beside.there(Nc.Code.scan(d, n, ha, Nil{}), a), Sc.beside.there(Nc.Code.scan(d, n, hb, Nil{}), b)), a)
