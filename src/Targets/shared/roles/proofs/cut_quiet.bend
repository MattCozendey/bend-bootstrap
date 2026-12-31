# A code in which no frame waits
# ==============================
#
# No frame of the code waits for a B when it has the holes h0. Then none waits when it has more holes hs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/scan.bend as Sc
import ../../../../Compiler/Native/proofs/cover.bend as Cv
import ../../../../Compiler/Native/proofs/waits.bend as Ws

# hs has all holes of h0
def In(+h0: Nc.Holes(), +hs: Nc.Holes()) -> Data:
  A.T(Cv.Under(h0, hs, hs))

def in.wide(+h0: Nc.Holes(), +hs: Nc.Holes(), +n: Nat, u: In(h0, hs)) -> In(h0, Con{n, hs}):
  Cv.under.wide2(h0, Con{n, hs}, hs, n, Cv.under.wide(h0, hs, hs, n, u))

# no frame waits in s
def Z(+s: Nc.Reads) -> Data:
  {Sc.W(s) == Nil{} : Sc.Ws()}

def nil.not(-G: Type, -r: Nc.Rejoin, l: Ws.Listed(r, Nil{})) -> G:
  (_, e) = l
  K.none.some(Nc.Rejoin, G, r, e)

def nil.before(ws: Sc.Ws(), +c: Fl.Code, +n: Nat, +hs: Nc.Holes(), z: Z(Nc.Code.scan(c, n, hs, ws))) -> {ws == Nil{} : Sc.Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+r, +us}:
      nil.not({Con{r, us} == Nil{} : Sc.Ws()}, r, (%z : Ws.Listed(r, _); Ws.scan.keeps(c, n, hs, Con{r, us}, r, (0n, {==}))))

def use.z(b: Bool, -s: Nc.Reads, z: Z(s)) -> Z(Nc.Reads.use(b, s, Nil{})):
  match b:
    case True{}:
      z
    case False{}:
      {==}

def use.back(b: Bool, -s: Nc.Reads, t: A.T(b), z: Z(Nc.Reads.use(b, s, Nil{}))) -> Z(s):
  match b:
    case True{}:
      z
    case False{}:
      K.ff(Z(s), t)

def hide.z(+b: Bool, +s: Nc.Reads, z: Z(s)) -> Z(Nc.Reads.hide(b, s)):
  %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.hide(b, s)), Sc.W(s), Ws.hide.waits(b, s)) : {_ == Nil{} : Sc.Ws()}
  z

def hide.back(+b: Bool, +s: Nc.Reads, z: Z(Nc.Reads.hide(b, s))) -> Z(s):
  %Ws.hide.waits(b, s) : {_ == Nil{} : Sc.Ws()}
  z

def op.z(b: Bool, c: Bool, +n: Nat, +hs: Nc.Holes(), more: Nc.Holes() -> Nc.Reads, z: Z(more(hs)), y: Z(more(Con{n, hs}))) -> Z(Nc.Reads.op(b, Nc.Op.holes.if(b, c, n, hs), more, Nil{})):
  match b c:
    case True{} True{}:
      hide.z(True{}, more(hs), z)
    case True{} False{}:
      hide.z(True{}, more(hs), z)
    case False{} True{}:
      hide.z(False{}, more(Con{n, hs}), y)
    case False{} False{}:
      {==}

def op.back(b: Bool, c: Bool, +n: Nat, +hs: Nc.Holes(), more: Nc.Holes() -> Nc.Reads, t: A.T(b), z: Z(Nc.Reads.op(b, Nc.Op.holes.if(b, c, n, hs), more, Nil{}))) -> Z(more(hs)):
  match b c:
    case True{} True{}:
      hide.back(True{}, more(hs), z)
    case True{} False{}:
      hide.back(True{}, more(hs), z)
    case False{} True{}:
      K.ff(Z(more(hs)), t)
    case False{} False{}:
      K.ff(Z(more(hs)), t)

def con.nil(-G: Type, -x: Nc.Rejoin, -ws: Sc.Ws(), e: {Con{x, ws} == Nil{} : Sc.Ws()}) -> G:
  nil.not(G, x, (%e : Ws.Listed(x, _); (0n, {==})))

# the push of g is not one before a B, and no frame waits after it
def push.back(s: Nc.Reads, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), z: Z(Nc.Reads.push(g, as, hs, s, Nil{}))) -> K.P2(A.F(Nc.Reads.is_beside(s)), Z(s)):
  match s:
    case Nc.Reads{True{}, True{}, +ws}:
      con.nil(K.P2(A.F(True{}), {ws == Nil{} : Sc.Ws()}), Nc.Rejoin{g, Nc.Holes.frame(as, hs)}, Nil{}, z)
    case Nc.Reads{True{}, False{}, _}:
      ({==}, z)
    case Nc.Reads{False{}, True{}, _}:
      ({==}, z)
    case Nc.Reads{False{}, False{}, _}:
      ({==}, z)

def push.z(s: Nc.Reads, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), f: A.F(Nc.Reads.is_beside(s)), z: Z(s)) -> Z(Nc.Reads.push(g, as, hs, s, Nil{})):
  match s:
    case Nc.Reads{True{}, True{}, +ws}:
      K.ft(Z(Nc.Reads.push(g, as, hs, Nc.Reads{True{}, True{}, ws}, Nil{})), f)
    case Nc.Reads{True{}, False{}, _}:
      z
    case Nc.Reads{False{}, True{}, _}:
      z
    case Nc.Reads{False{}, False{}, _}:
      z

def not.up(b: Bool, -c: Bool, h: A.T(b) -> A.T(c), f: A.F(c)) -> A.F(b):
  match b:
    case True{}:
      K.ft(A.F(True{}), Equal.trans(Bool, True{}, c, False{}, Equal.sym(Bool, c, True{}, h({==})), f))
    case False{}:
      {==}

# no B with the holes h0, then none with hs
def beside.less(+d: Fl.Code, +n: Nat, +h0: Nc.Holes(), +hs: Nc.Holes(), +u: In(h0, hs), f: A.F(Nc.Reads.is_beside(Nc.Code.scan(d, n, h0, Nil{})))) -> A.F(Nc.Reads.is_beside(Nc.Code.scan(d, n, hs, Nil{}))):
  not.up(Nc.Reads.is_beside(Nc.Code.scan(d, n, hs, Nil{})), Nc.Reads.is_beside(Nc.Code.scan(d, n, h0, Nil{})), +g => Cv.beside.cover(d, n, hs, hs, h0, u, g, g), f)

def both.z(h: Sc.Ws() -> Nc.Reads, +m: Nc.Reads, +z: Z(m), y: Z(h(Nil{}))) -> Z(Nc.Reads.both(h, m)):
  %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.both(h, m)), Sc.W(h(Sc.W(m))), Ws.both.waits(h, m)) : {_ == Nil{} : Sc.Ws()}
  %Equal.sym(Sc.Ws(), Sc.W(m), Nil{}, z) : {Sc.W(h(_)) == Nil{} : Sc.Ws()}
  y

# the code h before the frames of m
def Two(+h: Fl.Code, +i: Nat, +hs: Nc.Holes(), +m: Nc.Reads) -> Nc.Reads:
  Nc.Reads.both(r => Nc.Code.scan(h, i, hs, r), m)

def Quiet(+s: Nc.Reads) -> Data:
  K.P2(A.T(Sc.There(s)), Z(s))

def two.nil(-G: Data, +h: Fl.Code, +i: Nat, +hs: Nc.Holes(), +m: Nc.Reads, +z: Z(m), +t: K.P2(A.T(Sc.There(m)), A.T(Sc.There(Nc.Code.scan(h, i, hs, Sc.W(m))))), +y: Z(Nc.Code.scan(h, i, hs, Sc.W(m)))) ->
  K.P2(Quiet(m), Quiet(Nc.Code.scan(h, i, hs, Nil{}))):
  ((K.p2.fst(A.T(Sc.There(m)), A.T(Sc.There(Nc.Code.scan(h, i, hs, Sc.W(m)))), t), z),
    ((%z : A.T(Sc.There(Nc.Code.scan(h, i, hs, _))); K.p2.snd(A.T(Sc.There(m)), A.T(Sc.There(Nc.Code.scan(h, i, hs, Sc.W(m)))), t)), (%z : Z(Nc.Code.scan(h, i, hs, _)); y)))

def two.back(+h: Fl.Code, +i: Nat, +hs: Nc.Holes(), +m: Nc.Reads, +t: A.T(Sc.There(Two(h, i, hs, m))), +z: Z(Two(h, i, hs, m))) -> K.P2(Quiet(m), Quiet(Nc.Code.scan(h, i, hs, Nil{}))):
  +y = {(%Ws.both.waits(r => Nc.Code.scan(h, i, hs, r), m) : {_ == Nil{} : Sc.Ws()}; z) : Z(Nc.Code.scan(h, i, hs, Sc.W(m)))}
  two.nil(Unit, h, i, hs, m, nil.before(Sc.W(m), h, i, hs, y), Cv.both.split(r => Nc.Code.scan(h, i, hs, r), m, t), y)

# what the code c has with h0 it has with hs
def Less(+c: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes()) -> Type:
  @+n: Nat -> Quiet(Nc.Code.scan(c, n, h0, Nil{})) -> Z(Nc.Code.scan(c, n, hs, Nil{}))

def two.z(+h: Fl.Code, +i: Nat, +h0: Nc.Holes(), +hs: Nc.Holes(), +m0: Nc.Reads, +m: Nc.Reads, fh: Less(h, h0, hs), fm: Quiet(m0) -> Z(m), +q: Quiet(Two(h, i, h0, m0))) -> Z(Two(h, i, hs, m)):
  +b = two.back(h, i, h0, m0, K.p2.fst(A.T(Sc.There(Two(h, i, h0, m0))), Z(Two(h, i, h0, m0)), q), K.p2.snd(A.T(Sc.There(Two(h, i, h0, m0))), Z(Two(h, i, h0, m0)), q))
  both.z(r => Nc.Code.scan(h, i, hs, r), m, fm(K.p2.fst(Quiet(m0), Quiet(Nc.Code.scan(h, i, h0, Nil{})), b)), fh(i, K.p2.snd(Quiet(m0), Quiet(Nc.Code.scan(h, i, h0, Nil{})), b)))

def use.quiet(+b: Bool, +s: Nc.Reads, +q: Quiet(Nc.Reads.use(b, s, Nil{}))) -> Quiet(s):
  +t = Sc.use.there(b, s, Nil{}, K.p2.fst(A.T(Sc.There(Nc.Reads.use(b, s, Nil{}))), Z(Nc.Reads.use(b, s, Nil{})), q))
  (K.p2.snd(A.T(b), A.T(Sc.There(s)), t), use.back(b, s, K.p2.fst(A.T(b), A.T(Sc.There(s)), t), K.p2.snd(A.T(Sc.There(Nc.Reads.use(b, s, Nil{}))), Z(Nc.Reads.use(b, s, Nil{})), q)))

def op.quiet(+b: Bool, +c: Bool, +n: Nat, +hs: Nc.Holes(), +d: Fl.Code, +q: Quiet(Nc.Reads.op(b, Nc.Op.holes.if(b, c, n, hs), h => Nc.Code.scan(d, 1n+n, h, Nil{}), Nil{}))) -> Quiet(Nc.Code.scan(d, 1n+n, hs, Nil{})):
  (x, y) = q
  +t = Sc.op.there(b, c, n, hs, h => Nc.Code.scan(d, 1n+n, h, Nil{}), Nil{}, x)
  (K.p2.snd(A.T(b), A.T(Sc.There(Nc.Code.scan(d, 1n+n, hs, Nil{}))), t), op.back(b, c, n, hs, h => Nc.Code.scan(d, 1n+n, h, Nil{}), K.p2.fst(A.T(b), A.T(Sc.There(Nc.Code.scan(d, 1n+n, hs, Nil{}))), t), y))

def push.quiet(+g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +n: Nat, +h0: Nc.Holes(), +hs: Nc.Holes(), +u: In(h0, hs), ih: Less(d, h0, hs), +q: Quiet(Nc.Reads.push(g, as, h0, Nc.Code.scan(d, n, h0, Nil{}), Nil{}))) ->
  Z(Nc.Reads.push(g, as, hs, Nc.Code.scan(d, n, hs, Nil{}), Nil{})):
  (x, y) = q
  +b = push.back(Nc.Code.scan(d, n, h0, Nil{}), g, as, h0, y)
  +t = Sc.push.there(Nc.Code.scan(d, n, h0, Nil{}), g, as, h0, Nil{}, x)
  push.z(Nc.Code.scan(d, n, hs, Nil{}), g, as, hs, beside.less(d, n, h0, hs, u, K.p2.fst(A.F(Nc.Reads.is_beside(Nc.Code.scan(d, n, h0, Nil{}))), Z(Nc.Code.scan(d, n, h0, Nil{})), b)),
    ih(n, (K.p2.snd(A.T(Nc.Atoms.are_there(as, h0)), A.T(Sc.There(Nc.Code.scan(d, n, h0, Nil{}))), t), K.p2.snd(A.F(Nc.Reads.is_beside(Nc.Code.scan(d, n, h0, Nil{}))), Z(Nc.Code.scan(d, n, h0, Nil{})), b))))

def quiet(c: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +u: In(h0, hs), +n: Nat, +q: Quiet(Nc.Code.scan(c, n, h0, Nil{}))) -> Z(Nc.Code.scan(c, n, hs, Nil{})):
  match c:
    case Fl.Code.op{+o, +d}:
      +r = op.quiet(Nc.Op.is_there(o, h0), Nc.Op.is_cell(o), n, h0, d, q)
      op.z(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), n, hs, h => Nc.Code.scan(d, 1n+n, h, Nil{}), quiet(d, h0, hs, u, 1n+n, r), quiet(d, h0, Con{n, hs}, in.wide(h0, hs, n, u), 1n+n, r))
    case Fl.Code.push{+g, +as, +d}:
      push.quiet(g, as, d, n, h0, hs, u, +i => p => quiet(d, h0, hs, u, i, p), q)
    case Fl.Code.open{+a, +d}:
      use.z(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, Nil{}), quiet(d, h0, hs, u, 2n+n, use.quiet(Nc.Atom.is_there(a, h0), Nc.Code.scan(d, 2n+n, h0, Nil{}), q)))
    case Fl.Code.split{_, +a, +d}:
      use.z(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, Nil{}), quiet(d, h0, hs, u, 2n+n, use.quiet(Nc.Atom.is_there(a, h0), Nc.Code.scan(d, 2n+n, h0, Nil{}), q)))
    case Fl.Code.unpair{+a, +d}:
      use.z(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 3n+n, hs, Nil{}), quiet(d, h0, hs, u, 3n+n, use.quiet(Nc.Atom.is_there(a, h0), Nc.Code.scan(d, 3n+n, h0, Nil{}), q)))
    case Fl.Code.pair{_, +a, +d}:
      use.z(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, Nil{}), quiet(d, h0, hs, u, 2n+n, use.quiet(Nc.Atom.is_there(a, h0), Nc.Code.scan(d, 2n+n, h0, Nil{}), q)))
    case Fl.Code.data{+a, +d}:
      use.z(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, Nil{}), quiet(d, h0, hs, u, n, use.quiet(Nc.Atom.is_there(a, h0), Nc.Code.scan(d, n, h0, Nil{}), q)))
    case Fl.Code.rfl{+a, +d}:
      use.z(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, n, hs, Nil{}), quiet(d, h0, hs, u, n, use.quiet(Nc.Atom.is_there(a, h0), Nc.Code.scan(d, n, h0, Nil{}), q)))
    case Fl.Code.norm{+a, +d}:
      use.z(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 1n+n, hs, Nil{}), quiet(d, h0, hs, u, 1n+n, use.quiet(Nc.Atom.is_there(a, h0), Nc.Code.scan(d, 1n+n, h0, Nil{}), q)))
    case Fl.Code.mat{+a, _, +h, +m}:
      use.z(Nc.Atom.is_there(a, hs), Two(h, n, hs, Nc.Code.scan(m, n, hs, Nil{})), two.z(h, n, h0, hs, Nc.Code.scan(m, n, h0, Nil{}), Nc.Code.scan(m, n, hs, Nil{}), +j => p => quiet(h, h0, hs, u, j, p), p => quiet(m, h0, hs, u, n, p), use.quiet(Nc.Atom.is_there(a, h0), Two(h, n, h0, Nc.Code.scan(m, n, h0, Nil{})), q)))
    case Fl.Code.more{+a, +h, +m}:
      use.z(Nc.Atom.is_there(a, hs), Two(h, n, hs, Nc.Code.scan(m, n, hs, Nil{})), two.z(h, n, h0, hs, Nc.Code.scan(m, n, h0, Nil{}), Nc.Code.scan(m, n, hs, Nil{}), +j => p => quiet(h, h0, hs, u, j, p), p => quiet(m, h0, hs, u, n, p), use.quiet(Nc.Atom.is_there(a, h0), Two(h, n, h0, Nc.Code.scan(m, n, h0, Nil{})), q)))
    case Fl.Code.num{_, +a, +h, +m}:
      use.z(Nc.Atom.is_there(a, hs), Two(h, n, hs, Nc.Code.scan(m, n, hs, Nil{})), two.z(h, n, h0, hs, Nc.Code.scan(m, n, h0, Nil{}), Nc.Code.scan(m, n, hs, Nil{}), +j => p => quiet(h, h0, hs, u, j, p), p => quiet(m, h0, hs, u, n, p), use.quiet(Nc.Atom.is_there(a, h0), Two(h, n, h0, Nc.Code.scan(m, n, h0, Nil{})), q)))
    case Fl.Code.test{_, +a, +b, +h, +m}:
      use.z(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Two(h, n, hs, Nc.Code.scan(m, n, hs, Nil{})), two.z(h, n, h0, hs, Nc.Code.scan(m, n, h0, Nil{}), Nc.Code.scan(m, n, hs, Nil{}), +j => p => quiet(h, h0, hs, u, j, p), p => quiet(m, h0, hs, u, n, p), use.quiet(Nc.Atom.is_there(a, h0) && Nc.Atom.is_there(b, h0), Two(h, n, h0, Nc.Code.scan(m, n, h0, Nil{})), q)))
    case Fl.Code.len{+a, +h, +m}:
      use.z(Nc.Atom.is_there(a, hs), Two(h, 1n+n, hs, Nc.Code.scan(m, n, hs, Nil{})), two.z(h, 1n+n, h0, hs, Nc.Code.scan(m, n, h0, Nil{}), Nc.Code.scan(m, n, hs, Nil{}), +j => p => quiet(h, h0, hs, u, j, p), p => quiet(m, h0, hs, u, n, p), use.quiet(Nc.Atom.is_there(a, h0), Two(h, 1n+n, h0, Nc.Code.scan(m, n, h0, Nil{})), q)))
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      use.z(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Two(h, 1n+n, hs, Nc.Code.scan(m, n, hs, Nil{})), two.z(h, 1n+n, h0, hs, Nc.Code.scan(m, n, h0, Nil{}), Nc.Code.scan(m, n, hs, Nil{}), +j => p => quiet(h, h0, hs, u, j, p), p => quiet(m, h0, hs, u, n, p), use.quiet(Nc.Atom.is_there(a, h0) && Nc.Atom.is_there(k, h0) && Nc.Atom.is_there(i, h0), Two(h, 1n+n, h0, Nc.Code.scan(m, n, h0, Nil{})), q)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      use.z(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Two(h, 1n+n, hs, Nc.Code.scan(m, n, hs, Nil{})), two.z(h, 1n+n, h0, hs, Nc.Code.scan(m, n, h0, Nil{}), Nc.Code.scan(m, n, hs, Nil{}), +j => p => quiet(h, h0, hs, u, j, p), p => quiet(m, h0, hs, u, n, p), use.quiet(Nc.Atom.is_there(a, h0) && Nc.Atom.is_there(k, h0) && Nc.Atom.is_there(i, h0) && Nc.Atom.is_there(x, h0), Two(h, 1n+n, h0, Nc.Code.scan(m, n, h0, Nil{})), q)))
    case Fl.Code.arm{+a, _, +w, +h, +o, +m}:
      use.z(Nc.Atom.is_there(a, hs), Two(h, Nat.add(w, n), hs, Two(o, n, hs, Nc.Code.scan(m, n, hs, Nil{}))), two.z(h, Nat.add(w, n), h0, hs, Two(o, n, h0, Nc.Code.scan(m, n, h0, Nil{})), Two(o, n, hs, Nc.Code.scan(m, n, hs, Nil{})), +j => p => quiet(h, h0, hs, u, j, p),
        p => two.z(o, n, h0, hs, Nc.Code.scan(m, n, h0, Nil{}), Nc.Code.scan(m, n, hs, Nil{}), +j => r => quiet(o, h0, hs, u, j, r), r => quiet(m, h0, hs, u, n, r), p), use.quiet(Nc.Atom.is_there(a, h0), Two(h, Nat.add(w, n), h0, Two(o, n, h0, Nc.Code.scan(m, n, h0, Nil{}))), q)))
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
