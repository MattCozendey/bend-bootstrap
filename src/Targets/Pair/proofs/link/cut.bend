# The blocks that a side does not have
# ====================================
#
# Cut.go puts the children first, and each block once. o says how old a node is: a child is older than its parent, so the parents that wait in the list of jobs are none of the blocks that come before them.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./supply.bend as Su
import ./traces.bend as Tc
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./edits.bend as Ed
import ./view.bend as Vw
import ./take.bend as Tk
import ./release_run.bend as Rn
import ./evict.bend as Ec
import ./blocks.bend as Bl

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The jobs
# --------

def seen(v: L.View, k: U32) -> Bool:
  L.Dict.has(~U32, L.View.has(v), k)

# xs: the nodes that were done before
def Wait.at(+v: L.View, +o: I.Ranks(), +xs: L.Us(), +ks: L.Us(), +n: U32, +k: U32) -> Data:
  K.P2(So(Tt.so(I.has(ks, k), seen(v, k) || I.has(xs, k))), So(Tt.so(I.has(xs, k), I.g.less(o, k, n))))

def Job(j: L.Job, +l: L.Link, +v: L.View, +o: I.Ranks(), +xs: L.Us()) -> Data:
  match j:
    case L.Job.visit{n}:
      So(I.l.node(l, n))
    case L.Job.emit{+n, +x}:
      K.P2({I.shape(l, n) == Some{x} : Maybe<&2, L.Shape>}, K.P2(So(Bool.not(seen(v, n))), Ev.Every(k => Wait.at(v, o, xs, L.Shape.kids(x), n, k))))

def Job.node(j: L.Job) -> U32:
  match j:
    case L.Job.visit{n}:
      n
    case L.Job.emit{n, _}:
      n

def Jobs(js: List<&2, L.Job>, +l: L.Link, +v: L.View, +o: I.Ranks(), +xs: L.Us()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, r}:
      K.P2(Job(j, l, v, o, xs), Jobs(r, l, v, o, Con{Job.node(j), xs}))

# Another list of what was done
# -----------------------------

# all that was seen or is in xs is seen or in ys. What is in ys is in xs, or is older than n, which is in xs. All that is seen now was seen or is in xs
def Over.at(+v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32, +k: U32) -> Data:
  K.P2(So(Tt.so((seen(v, k) || I.has(xs, k)), (seen(w, k) || I.has(ys, k)))), K.P2(So(Tt.so(I.has(ys, k), (I.has(xs, k) || (I.g.less(o, k, n) && I.has(xs, n))))), So(Tt.so(seen(w, k), (seen(v, k) || I.has(xs, k))))))

def Over(+v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32) -> Data:
  Ev.Every(k => Over.at(v, w, o, xs, ys, n, k))

def over.a.of(-v: L.View, -w: L.View, -o: I.Ranks(), -xs: L.Us(), -ys: L.Us(), -n: U32, -k: U32, h: Over.at(v, w, o, xs, ys, n, k)) -> So(Tt.so((seen(v, k) || I.has(xs, k)), (seen(w, k) || I.has(ys, k)))):
  match h:
    case Tuple{a, _}:
      a

def over.a(-v: L.View, -w: L.View, -o: I.Ranks(), -xs: L.Us(), -ys: L.Us(), -n: U32, +k: U32, h: Over(v, w, o, xs, ys, n)) -> So(Tt.so((seen(v, k) || I.has(xs, k)), (seen(w, k) || I.has(ys, k)))):
  over.a.of(v, w, o, xs, ys, n, k, Ev.out(j => Over.at(v, w, o, xs, ys, n, j), h, k))

def over.b.of(-v: L.View, -w: L.View, -o: I.Ranks(), -xs: L.Us(), -ys: L.Us(), -n: U32, -k: U32, h: Over.at(v, w, o, xs, ys, n, k)) -> So(Tt.so(I.has(ys, k), (I.has(xs, k) || (I.g.less(o, k, n) && I.has(xs, n))))):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def over.b(-v: L.View, -w: L.View, -o: I.Ranks(), -xs: L.Us(), -ys: L.Us(), -n: U32, +k: U32, h: Over(v, w, o, xs, ys, n)) -> So(Tt.so(I.has(ys, k), (I.has(xs, k) || (I.g.less(o, k, n) && I.has(xs, n))))):
  over.b.of(v, w, o, xs, ys, n, k, Ev.out(j => Over.at(v, w, o, xs, ys, n, j), h, k))

def over.c.of(-v: L.View, -w: L.View, -o: I.Ranks(), -xs: L.Us(), -ys: L.Us(), -n: U32, -k: U32, h: Over.at(v, w, o, xs, ys, n, k)) -> So(Tt.so(seen(w, k), (seen(v, k) || I.has(xs, k)))):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

def over.c(-v: L.View, -w: L.View, -o: I.Ranks(), -xs: L.Us(), -ys: L.Us(), -n: U32, +k: U32, h: Over(v, w, o, xs, ys, n)) -> So(Tt.so(seen(w, k), (seen(v, k) || I.has(xs, k)))):
  over.c.of(v, w, o, xs, ys, n, k, Ev.out(j => Over.at(v, w, o, xs, ys, n, j), h, k))

type Shift is Data:
  Shift{v: L.View, w: L.View, o: I.Ranks(), xs: L.Us(), ys: L.Us(), n: U32, j: U32, ks: L.Us(), e: U32}

def cons.know(q: Shift) -> Data:
  match q:
    case Shift{+v, +w, +o, +xs, +ys, +n, _, _, _}:
      Over(v, w, o, xs, ys, n)

def cons.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{+v, +w, +o, +xs, +ys, +n, +j, _, _}:
      Over.at(v, w, o, Con{j, xs}, Con{j, ys}, n, k)

def cons.each(+q: Shift, +h: cons.know(q), +k: U32) -> cons.goal(q, k):
  match q:
    case Shift{+v, +w, +o, +xs, +ys, +n, +j, _, _}:
      Tuple{Tt.by(5n, [Tt.F.so{Tt.F.or{Tt.F.v{0n}, Tt.F.v{2n}}, Tt.F.or{Tt.F.v{3n}, Tt.F.v{4n}}}], Tt.F.so{Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.or{Tt.F.v{3n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{4n}}}}, [seen(v, k), U32.is_eq(j, k), I.has(xs, k), seen(w, k), I.has(ys, k)], Tuple{over.a(v, w, o, xs, ys, n, k, h), Unit{}}, Unit{}, {==}),
        Tuple{Tt.by(6n, [Tt.F.so{Tt.F.v{1n}, Tt.F.or{Tt.F.v{2n}, Tt.F.and{Tt.F.v{3n}, Tt.F.v{5n}}}}], Tt.F.so{Tt.F.or{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.or{Tt.F.or{Tt.F.v{0n}, Tt.F.v{2n}}, Tt.F.and{Tt.F.v{3n}, Tt.F.or{Tt.F.v{4n}, Tt.F.v{5n}}}}}, [U32.is_eq(j, k), I.has(ys, k), I.has(xs, k), I.g.less(o, k, n), U32.is_eq(j, n), I.has(xs, n)], Tuple{over.b(v, w, o, xs, ys, n, k, h), Unit{}}, Unit{}, {==}),
          Tt.by(4n, [Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{3n}}}], Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.or{Tt.F.v{2n}, Tt.F.v{3n}}}}, [seen(w, k), seen(v, k), U32.is_eq(j, k), I.has(xs, k)], Tuple{over.c(v, w, o, xs, ys, n, k, h), Unit{}}, Unit{}, {==})}}

def over.cons(+v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32, +j: U32, +h: Over(v, w, o, xs, ys, n)) -> Over(v, w, o, Con{j, xs}, Con{j, ys}, n):
  Ev.in(~Shift, ~cons.know, ~cons.goal, ~cons.each, Shift{v, w, o, xs, ys, n, j, Nil{}, 0}, h)

# The jobs with it
# ----------------

def chain.at(+a: Nat, +b: Nat, +c: Nat, x: Bool, y: Bool, ex: {Nat.is_lt(a, b) == x : Bool}, ey: {Nat.is_lt(b, c) == y : Bool}) -> So(Tt.so(x && y, Nat.is_lt(a, c))):
  match x y:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      K.lt.le.lt(a, b, c, ex, K.lt.weak(b, c, ey))

def older(+o: I.Ranks(), +a: U32, +b: U32, +c: U32) -> So(Tt.so((I.g.less(o, a, b) && I.g.less(o, b, c)), I.g.less(o, a, c))):
  chain.at(I.rank(o, a), I.rank(o, b), I.rank(o, c), I.g.less(o, a, b), I.g.less(o, b, c), {==}, {==})

def not.self(n: Nat) -> So(Bool.not(Nat.is_lt(n, n))):
  match n:
    case 0n:
      {==}
    case 1n+m:
      not.self(m)

def wait.know(q: Shift) -> Data:
  match q:
    case Shift{+v, +w, +o, +xs, +ys, +n, _, +ks, +e}:
      K.P2(Over(v, w, o, xs, ys, n), Ev.Every(k => Wait.at(v, o, xs, ks, e, k)))

def wait.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{_, +w, +o, _, +ys, _, _, +ks, +e}:
      Wait.at(w, o, ys, ks, e, k)

def wait.a(-v: L.View, -o: I.Ranks(), -xs: L.Us(), -ks: L.Us(), -n: U32, +k: U32, h: Ev.Every(j => Wait.at(v, o, xs, ks, n, j))) -> So(Tt.so(I.has(ks, k), (seen(v, k) || I.has(xs, k)))):
  K.p2.fst(So(Tt.so(I.has(ks, k), (seen(v, k) || I.has(xs, k)))), So(Tt.so(I.has(xs, k), I.g.less(o, k, n))), Ev.out(j => Wait.at(v, o, xs, ks, n, j), h, k))

def wait.b(-v: L.View, -o: I.Ranks(), -xs: L.Us(), -ks: L.Us(), -n: U32, +k: U32, h: Ev.Every(j => Wait.at(v, o, xs, ks, n, j))) -> So(Tt.so(I.has(xs, k), I.g.less(o, k, n))):
  K.p2.snd(So(Tt.so(I.has(ks, k), (seen(v, k) || I.has(xs, k)))), So(Tt.so(I.has(xs, k), I.g.less(o, k, n))), Ev.out(j => Wait.at(v, o, xs, ks, n, j), h, k))

def wait.each(+q: Shift, +hs: wait.know(q), +k: U32) -> wait.goal(q, k):
  match q hs:
    case Shift{+v, +w, +o, +xs, +ys, +n, _, +ks, +e} Tuple{+h, +g}:
      Tuple{Tt.by(5n, [Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{3n}, Tt.F.v{4n}}}, Tt.F.so{Tt.F.or{Tt.F.v{3n}, Tt.F.v{4n}}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}], Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}, [I.has(ks, k), seen(w, k), I.has(ys, k), seen(v, k), I.has(xs, k)], Tuple{wait.a(v, o, xs, ks, e, k, g), Tuple{over.a(v, w, o, xs, ys, n, k, h), Unit{}}}, Unit{}, {==}),
        Tt.by(6n, [Tt.F.so{Tt.F.v{2n}, Tt.F.v{1n}}, Tt.F.so{Tt.F.v{3n}, Tt.F.v{4n}}, Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{2n}, Tt.F.and{Tt.F.v{5n}, Tt.F.v{3n}}}}, Tt.F.so{Tt.F.and{Tt.F.v{5n}, Tt.F.v{4n}}, Tt.F.v{1n}}], Tt.F.so{Tt.F.v{0n}, Tt.F.v{1n}}, [I.has(ys, k), I.g.less(o, k, e), I.has(xs, k), I.has(xs, n), I.g.less(o, n, e), I.g.less(o, k, n)], Tuple{wait.b(v, o, xs, ks, e, k, g), Tuple{wait.b(v, o, xs, ks, e, n, g), Tuple{over.b(v, w, o, xs, ys, n, k, h), Tuple{older(o, k, n, e), Unit{}}}}}, Unit{}, {==})}

def job.over(j: L.Job, -l: L.Link, +v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32, +h: Over(v, w, o, xs, ys, n), g: Job(j, l, v, o, xs)) -> Job(j, l, w, o, ys):
  match j g:
    case L.Job.visit{_} a:
      a
    case L.Job.emit{+e, +x} Tuple{a, Tuple{+b, +c}}:
      Tuple{a, Tuple{Tt.by(4n, [Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.not{Tt.F.v{1n}}, Tt.F.so{Tt.F.v{2n}, Tt.F.v{3n}}, Tt.F.not{Tt.F.v{3n}}], Tt.F.not{Tt.F.v{0n}}, [seen(w, e), seen(v, e), I.has(xs, e), I.g.less(o, e, e)], Tuple{over.c(v, w, o, xs, ys, n, e, h), Tuple{b, Tuple{wait.b(v, o, xs, L.Shape.kids(x), e, e, c), Tuple{not.self(I.rank(o, e)), Unit{}}}}}, Unit{}, {==}),
        Ev.in(~Shift, ~wait.know, ~wait.goal, ~wait.each, Shift{v, w, o, xs, ys, n, 0, L.Shape.kids(x), e}, Tuple{h, c})}}

def jobs.over(js: List<&2, L.Job>, -l: L.Link, +v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32, +h: Over(v, w, o, xs, ys, n), g: Jobs(js, l, v, o, xs)) -> Jobs(js, l, w, o, ys):
  match js g:
    case Nil{} _:
      Unit{}
    case Con{+j, r} Tuple{a, b}:
      Tuple{job.over(j, l, v, w, o, xs, ys, n, h, a), jobs.over(r, l, v, w, o, Con{Job.node(j), xs}, Con{Job.node(j), ys}, n, over.cons(v, w, o, xs, ys, n, Job.node(j), h), b)}

# One job
# -------

def eq.seen(b: Bool, +v: L.View, +n: U32, +k: U32, e: {U32.is_eq(n, k) == b : Bool}, h: So(seen(v, n))) -> So(Tt.so(b, seen(v, k))):
  match b:
    case True{}:
      %Q.eq.of(n, k, e) : So(seen(v, _))
      h
    case False{}:
      {==}

def skip.know(q: Shift) -> Data:
  match q:
    case Shift{+v, _, _, _, _, +n, _, _, _}:
      So(seen(v, n))

def skip.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{+v, _, +o, _, _, +n, _, _, _}:
      Over.at(v, v, o, [n], Nil{}, n, k)

def skip.each(+q: Shift, +h: skip.know(q), +k: U32) -> skip.goal(q, k):
  match q:
    case Shift{+v, _, +o, _, _, +n, _, _, _}:
      Tuple{Tt.by(2n, [Tt.F.so{Tt.F.v{1n}, Tt.F.v{0n}}], Tt.F.so{Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.not{Tt.F.t{}}}}, Tt.F.or{Tt.F.v{0n}, Tt.F.not{Tt.F.t{}}}}, [seen(v, k), U32.is_eq(n, k)], Tuple{eq.seen(U32.is_eq(n, k), v, n, k, {==}, h), Unit{}}, Unit{}, {==}),
        Tuple{Tt.by(3n, [], Tt.F.so{Tt.F.not{Tt.F.t{}}, Tt.F.or{Tt.F.or{Tt.F.v{0n}, Tt.F.not{Tt.F.t{}}}, Tt.F.and{Tt.F.v{1n}, Tt.F.or{Tt.F.v{2n}, Tt.F.not{Tt.F.t{}}}}}}, [U32.is_eq(n, k), I.g.less(o, k, n), U32.is_eq(n, n)], Unit{}, Unit{}, {==}), Tt.by(2n, [], Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.not{Tt.F.t{}}}}}, [seen(v, k), U32.is_eq(n, k)], Unit{}, Unit{}, {==})}}

# w: v with the node n
def put.know(q: Shift) -> Data:
  match q:
    case Shift{+v, +w, _, _, _, +n, _, _, _}:
      Ev.Every(k => So(Tt.same(seen(w, k), (U32.is_eq(n, k) || seen(v, k)))))

def put.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{+v, +w, +o, _, _, +n, _, _, _}:
      Over.at(v, w, o, [n], Nil{}, n, k)

def put.each(+q: Shift, +h: put.know(q), +k: U32) -> put.goal(q, k):
  match q:
    case Shift{+v, +w, +o, _, _, +n, _, _, _}:
      Tuple{Tt.by(3n, [Tt.F.same{Tt.F.v{2n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{0n}}}], Tt.F.so{Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.not{Tt.F.t{}}}}, Tt.F.or{Tt.F.v{2n}, Tt.F.not{Tt.F.t{}}}}, [seen(v, k), U32.is_eq(n, k), seen(w, k)], Tuple{Ev.out(j => So(Tt.same(seen(w, j), (U32.is_eq(n, j) || seen(v, j)))), h, k), Unit{}}, Unit{}, {==}),
        Tuple{Tt.by(3n, [], Tt.F.so{Tt.F.not{Tt.F.t{}}, Tt.F.or{Tt.F.or{Tt.F.v{0n}, Tt.F.not{Tt.F.t{}}}, Tt.F.and{Tt.F.v{1n}, Tt.F.or{Tt.F.v{2n}, Tt.F.not{Tt.F.t{}}}}}}, [U32.is_eq(n, k), I.g.less(o, k, n), U32.is_eq(n, n)], Unit{}, Unit{}, {==}), Tt.by(3n, [Tt.F.same{Tt.F.v{0n}, Tt.F.or{Tt.F.v{2n}, Tt.F.v{1n}}}], Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.or{Tt.F.v{2n}, Tt.F.not{Tt.F.t{}}}}}, [seen(w, k), seen(v, k), U32.is_eq(n, k)], Tuple{Ev.out(j => So(Tt.same(seen(w, j), (U32.is_eq(n, j) || seen(v, j)))), h, k), Unit{}}, Unit{}, {==})}}

# the children come first. zs: the children in the other order
def open.know(q: Shift) -> Data:
  match q:
    case Shift{_, _, +o, _, +zs, +n, _, _, _}:
      Ev.Every(k => So(Tt.so(I.has(zs, k), I.g.less(o, k, n))))

def open.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{+v, _, +o, _, +zs, +n, _, _, _}:
      Over.at(v, v, o, [n], Con{n, zs}, n, k)

def open.each(+q: Shift, +h: open.know(q), +k: U32) -> open.goal(q, k):
  match q:
    case Shift{+v, _, +o, _, +zs, +n, _, _, _}:
      Tuple{Tt.by(3n, [], Tt.F.so{Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.not{Tt.F.t{}}}}, Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}}, [seen(v, k), U32.is_eq(n, k), I.has(zs, k)], Unit{}, Unit{}, {==}),
        Tuple{Tt.by(4n, [Tt.F.so{Tt.F.v{1n}, Tt.F.v{2n}}, Tt.F.v{3n}], Tt.F.so{Tt.F.or{Tt.F.v{0n}, Tt.F.v{1n}}, Tt.F.or{Tt.F.or{Tt.F.v{0n}, Tt.F.not{Tt.F.t{}}}, Tt.F.and{Tt.F.v{2n}, Tt.F.or{Tt.F.v{3n}, Tt.F.not{Tt.F.t{}}}}}}, [U32.is_eq(n, k), I.has(zs, k), I.g.less(o, k, n), U32.is_eq(n, n)], Tuple{Ev.out(j => So(Tt.so(I.has(zs, j), I.g.less(o, j, n))), h, k), Tuple{At.eq.refl(n), Unit{}}}, Unit{}, {==}), Tt.by(2n, [], Tt.F.so{Tt.F.v{0n}, Tt.F.or{Tt.F.v{0n}, Tt.F.or{Tt.F.v{1n}, Tt.F.not{Tt.F.t{}}}}}, [seen(v, k), U32.is_eq(n, k)], Unit{}, Unit{}, {==})}}

# the order of a list does not matter
def back(ks: L.Us(), +xs: L.Us()) -> L.Us():
  List.reverse.go(&2, U32, ks, xs)

def back.has(ks: L.Us(), +xs: L.Us(), +k: U32) -> So(Tt.same(I.has(back(ks, xs), k), (I.has(ks, k) || I.has(xs, k)))):
  match ks:
    case Nil{}:
      Tt.by(1n, [], Tt.F.same{Tt.F.v{0n}, Tt.F.or{Tt.F.not{Tt.F.t{}}, Tt.F.v{0n}}}, [I.has(xs, k)], Unit{}, Unit{}, {==})
    case Con{+j, +r}:
      Tt.by(4n, [Tt.F.same{Tt.F.v{0n}, Tt.F.or{Tt.F.v{2n}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{3n}}}}], Tt.F.same{Tt.F.v{0n}, Tt.F.or{Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}, Tt.F.v{3n}}}, [I.has(back(r, Con{j, xs}), k), U32.is_eq(j, k), I.has(r, k), I.has(xs, k)], Tuple{back.has(r, Con{j, xs}, k), Unit{}}, Unit{}, {==})

# the children are there
def Nodes(ks: L.Us(), -l: L.Link) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, r}:
      K.P2(So(I.l.node(l, k)), Nodes(r, l))

def visits(ks: L.Us(), +js: List<&2, L.Job>, -l: L.Link, +v: L.View, +o: I.Ranks(), +xs: L.Us(), h: Nodes(ks, l), g: Jobs(js, l, v, o, back(ks, xs))) -> Jobs(L.Jobs.visit(ks, js), l, v, o, xs):
  match ks h:
    case Nil{} _:
      g
    case Con{+k, +r} Tuple{a, b}:
      Tuple{a, visits(r, js, l, v, o, Con{k, xs}, b, g)}
