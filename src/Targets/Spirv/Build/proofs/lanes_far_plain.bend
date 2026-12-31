# The state without the number of the first lane
# ==============================================
#
# Each clause of lanes_now.bend that knows the walk of a lane has a form .far, which also says how far the first lane is (N.Far). Its plain name asks for no number. LEMMAS within, between: the first form gives the second one.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def goes(i: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.goes.far(i, g, l, own, c, es, cs, s, v)) -> N.Lane.goes(g, l, own, c, es, cs, s, v):
  match i g l h:
    case None{} N.Prog{+bs, +n, +y, +top, +two, +ms} +l Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, r}}}}}}}}}}:
      (x, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, r))))))))))
    case Some{_} N.Prog{+bs, +n, +y, +top, +two, +ms} 0n Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{_, r}}}}}}}}}}}:
      (x, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, r))))))))))
    case Some{_} N.Prog{+bs, +n, +y, +top, +two, +ms} 1n+l Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, r}}}}}}}}}}:
      (x, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, r))))))))))

def comes(i: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(i, g, l, own, c, es, cs, s, v)) -> N.Lane.comes(g, l, own, c, es, cs, s, v):
  match i g l h:
    case None{} N.Prog{+bs, +n, +y, +top, +two, +ms} +l Tuple{a, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+k, r}}}}}}}:
      (a, (x, (z, (u, (w, (j, (k, r)))))))
    case Some{_} N.Prog{+bs, +n, +y, +top, +two, +ms} 0n Tuple{a, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+k, Tuple{_, r}}}}}}}}:
      (a, (x, (z, (u, (w, (j, (k, r)))))))
    case Some{_} N.Prog{+bs, +n, +y, +top, +two, +ms} 1n+l Tuple{a, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+k, r}}}}}}}:
      (a, (x, (z, (u, (w, (j, (k, r)))))))

def gathers(i: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(i, g, l, own, c, es, cs, s, v)) -> N.Lane.gathers(g, l, own, c, es, cs, s, v):
  match i g l h:
    case None{} N.Prog{+bs, +n, +y, +top, +two, +ms} +l Tuple{a, Tuple{b, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, r}}}}}}}}}}}}:
      (a, (b, (x0, (x, (z, (u, (w, (m, (ks, (j, (k, (last, r))))))))))))
    case Some{_} N.Prog{+bs, +n, +y, +top, +two, +ms} 0n Tuple{a, Tuple{b, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{_, r}}}}}}}}}}}}}:
      (a, (b, (x0, (x, (z, (u, (w, (m, (ks, (j, (k, (last, r))))))))))))
    case Some{_} N.Prog{+bs, +n, +y, +top, +two, +ms} 1n+l Tuple{a, Tuple{b, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, r}}}}}}}}}}}}:
      (a, (b, (x0, (x, (z, (u, (w, (m, (ks, (j, (k, (last, r))))))))))))

def lanes(+i: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: Gc.Alt(N.Lane.goes.far(i, g, l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(i, g, l, own, c, es, cs, s, v), N.Lane.gathers.far(i, g, l, own, c, es, cs, s, v)))) -> Gc.Alt(N.Lane.goes(g, l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes(g, l, own, c, es, cs, s, v), N.Lane.gathers(g, l, own, c, es, cs, s, v))):
  match h:
    case Inl{r}:
      Inl{goes(i, g, l, own, c, es, cs, s, v, r)}
    case Inr{Inl{r}}:
      Inr{Inl{comes(i, g, l, own, c, es, cs, s, v, r)}}
    case Inr{Inr{r}}:
      Inr{Inr{gathers(i, g, l, own, c, es, cs, s, v, r)}}

def task(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, h: N.Task.goes.far(i, g, e, said, cs, bs, u)) -> N.Task.goes(g, e, said, cs, bs, u):
  match u h:
    case S.Task{+own, S.Hand.runs{+l}, S.Point.call{+c}, +es} Tuple{a, Tuple{+v, Tuple{b, Tuple{d, Tuple{f, Tuple{+s, Tuple{x, r}}}}}}}:
      (a, (v, (b, (d, (f, (s, (x, lanes(i, g, l, own, c, es, cs, s, v, r))))))))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{_, S.Hand.left{}, _, _} h:
      h

def task.now(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, h: N.Task.now.far(i, t, o, said, cs, bs, u)) -> N.Task.now(t, o, said, cs, bs, u):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Inl{x}:
      Inl{task(i, g, e, said, cs, bs, u, x)}
    case N.Turn{+g, +q, +s, +r, +e, +w} Inr{x}:
      Inr{x}

def tasks(+i: Maybe<&2, N.Far>, ts: List<&2, S.Task>, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, h: N.Tasks.now.far(i, ts, t, o, said, cs, bs)) -> N.Tasks.now(ts, t, o, said, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, rest} Tuple{a, b}:
      (task.now(i, t, o, said, cs, bs, u, a), tasks(i, rest, t, o, said, cs, bs, b))

def others(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now.far(i, t, o, a, us, cs, bs, p, k, c)) -> N.Others.now(t, o, a, us, cs, bs, p, k, c):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{x, Tuple{y, z}}:
      (x, (tasks(i, us, N.Turn{g, q, s, r, e, w}, o, S.Said.ids(N.All.said(a)), cs, bs, y), z))

def body(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: N.Body.far(i, t, o, a, cs, bs, m, p, k, c)) -> N.Body(t, o, a, cs, bs, m, p, k, c):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{x, y}:
      (others(i, N.Turn{g, q, s, r, e, w}, o, a, N.All.tasks(a), cs, bs, p, k, c, x), y)

def works(+i: Maybe<&2, N.Far>, t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Works.now.far(i, t, a, bs)) -> N.Works.now(t, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, y}}}}}}:
      (cs, (m, (p, (k, (c, (body(i, N.Turn{g, q, s, r, e, w}, w, a, cs, bs, m, p, k, c, x), y))))))

def halts(i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: N.Halts.at.far(i, g, q, c, ck, v)) -> N.Halts.at(g, q, c, ck, v):
  match i h:
    case None{} h:
      h
    case Some{_} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+last, Tuple{+ps, Tuple{_, r}}}}}}}}:
      (x, (z, (u, (w, (j, (last, (ps, r)))))))

def stop(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Stop.body.far(i, t, o, a, bs)) -> N.Stop.body(t, o, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{Tuple{+c, Tuple{+ck, Tuple{x, Tuple{+v, Tuple{y, z}}}}}, rest}:
      ((c, (ck, (x, (v, (y, halts(i, g, q, c, ck, v, z)))))), rest)

def stops(+i: Maybe<&2, N.Far>, t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Stops.now.far(i, t, a, bs)) -> N.Stops.now(t, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{x, y}:
      (stop(i, N.Turn{g, q, s, r, e, w}, w, a, bs, x), y)

# LEMMA
def between(+i: Maybe<&2, N.Far>, +t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Between.lanes.far(i, t, a, bs)) -> N.Between.lanes(t, a, bs):
  match h:
    case Inl{x}:
      Inl{works(i, t, a, bs, x)}
    case Inr{x}:
      Inr{stops(i, t, a, bs, x)}

def on(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Mid.on.far(i, t, o, w0, a, bs)) -> N.Mid.on(t, o, w0, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, y}}}}}}:
      (cs, (m, (p, (k, (c, (body(i, N.Turn{g, q, s, r, e, w}, o, a, cs, bs, m, p, k, c, x), y))))))

def back(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +bs: Mm.Buffers, h: N.Root.back.far(i, g, q, e, c, bs)) -> N.Root.back(g, q, e, c, bs):
  match h:
    case Tuple{+m, Tuple{+x, Tuple{Tuple{a, Tuple{b, d}}, f}}}:
      (m, (x, ((a, (b, task(i, g, e, Nil{}, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}, bs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}, d))), f)))

def new(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +bs: Mm.Buffers, h: N.Root.new.far(i, g, q, r, e, a, bs)) -> N.Root.new(g, q, r, e, a, bs):
  match h:
    case Inl{Tuple{+c, Tuple{x, Tuple{Tuple{+v, Tuple{y, z}}, u}}}}:
      Inl{(c, (x, ((v, (y, halts(i, g, q, c, N.All.check(a), v, z))), u)))}
    case Inr{Tuple{+c, Tuple{x, Tuple{y, Tuple{Tuple{z, u}, f}}}}}:
      Inr{(c, (x, (y, ((back(i, g, q, U32.inc(e), c, bs, z), u), f))))}

# the same while others still work
def halts.first(i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +cs: S.Cells, +v: Mm.Buffers, h: N.Halts.first.far(i, g, q, c, ck, b, cs, v)) -> N.Halts.first.far(None{}, g, q, c, ck, b, cs, v):
  match i h:
    case None{} h:
      h
    case Some{_} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+last, Tuple{+ps, Tuple{_, r}}}}}}}:
      (x, (z, (u, (w, (last, (ps, r))))))

def aside(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +b: Nat, +bs: Mm.Buffers, h: N.Root.aside.far(i, g, q, e, c, b, bs)) -> N.Root.aside.far(None{}, g, q, e, c, b, bs):
  match h:
    case Tuple{+m, Tuple{+x, Tuple{p, Tuple{Tuple{a, Tuple{d, Tuple{+v, Tuple{a1, Tuple{a2, Tuple{a3, a4}}}}}}, f}}}}:
      (m, (x, (p, ((a, (d, (v, (a1, (a2, (a3, comes(i, g, 0n, None{}, c, Nil{}, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}, x, v, a4))))))), f))))

def stood(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, h: N.Root.stood.far(i, g, q, r, e, a, cs, bs)) -> N.Root.stood.far(None{}, g, q, r, e, a, cs, bs):
  match h:
    case Tuple{+b, Tuple{p, Inl{Tuple{+c, Tuple{x, Tuple{Tuple{+v, Tuple{y, z}}, u}}}}}}:
      (b, (p, Inl{(c, (x, ((v, (y, halts.first(i, g, q, c, N.All.check(a), b, cs, v, z))), u)))}))
    case Tuple{+b, Tuple{p, Inr{Tuple{+c, Tuple{x, Tuple{y, Tuple{Tuple{z, u}, f}}}}}}}:
      (b, (p, Inr{(c, (x, (y, ((aside(i, g, q, U32.inc(e), c, b, bs, z), u), f))))}))

def off(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Mid.off.far(i, t, o, w0, a, bs)) -> N.Mid.off(t, o, w0, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+cs, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{y, z}}}}}}}}}:
      (cs, (p, (k, (c, (x1, (x2, (x3, (x4, (stood(i, g, q, r, e, a, cs, bs, y), z)))))))))

def mid.stop(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Mid.stop.far(i, t, o, w0, a, bs)) -> N.Mid.stop(t, o, w0, a, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{x, y}:
      (stop(i, N.Turn{g, q, s, r, e, w}, o, a, bs, x), y)

# LEMMA
def within(+i: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Within.far(i, t, o, w0, a, bs)) -> N.Within(t, o, w0, a, bs):
  match h:
    case Tuple{Tuple{Inl{x}, y}, z}:
      ((Inl{on(i, t, o, w0, a, bs, x)}, y), z)
    case Tuple{Tuple{Inr{Inl{x}}, y}, z}:
      ((Inr{Inl{off(i, t, o, w0, a, bs, x)}}, y), z)
    case Tuple{Tuple{Inr{Inr{x}}, y}, z}:
      ((Inr{Inr{mid.stop(i, t, o, w0, a, bs, x)}}, y), z)
