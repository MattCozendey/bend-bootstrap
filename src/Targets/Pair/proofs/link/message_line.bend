# All that the outside must hear
# ==============================
#
# Written by mkmsgline.py. The queues of the outside, one call after the other. What has no room stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../link.bend as L
import ./inv.bend as I
import ./stops.bend as St
import ./free.bend as Fr
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_shut.bend as Rh
import ./row_cancel.bend as Rd
import ./row_submit.bend as Su
import ./fresh.bend as Fh
import ./entries.bend as Et
import ./row_a.bend as Pa0
import ./row_c.bend as Pc0
import ./row_f.bend as Pf0
import ./row_s.bend as Ps0
import ./outside.bend as Ot
import ./message_note.bend as Mn
import ./message_answer.bend as Ma
import ./message_submit.bend as Ms
import ./message_cancel.bend as Mx

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def ok.row(+f: R.Fix, x: L.Line, +row: I.Row, +row2: I.Row, x1: Mn.Ok(f, x, row), g: St.Spots(L.Line.link(x), R.mid(Ot.outside(f), True{}, row), Nil{}) -> St.Spots(L.Line.link(x), R.mid(Ot.outside(f), True{}, row2), Nil{})) -> Mn.Ok(f, x, row2):
  match x x1:
    case L.Line{+l, +rev, +room, +over} Tuple{ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, ht}}}}}}:
      Tuple{ov, Tuple{u, Tuple{e, Tuple{h, Tuple{tok, Tuple{R.keeps.row(Ot.outside(f), l, True{}, row, True{}, row2, k, g(Fr.fine.spots(l, R.mid(Ot.outside(f), True{}, row), Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)))), ht}}}}}}

# the queues of the outside stay, but for what comes late
def Young(-x: L.Line, -y: L.Line) -> Data:
  Fh.Same(L.Line.link(x), L.Line.link(y), L.Who.out{})

def or.yes(b: Bool) -> So(True{} || b):
  {==}

# first
# -----

def pop.first(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), h: Rh.Told(L.Line.link(x), c, L.Who.out{}), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, qs, qc, Con{c, r}})) -> Mn.Ok(f, x, I.Row{L.Who.out{}, qa, qs, qc, r}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      ok.row(f, L.Line{l, rev, room, over}, I.Row{L.Who.out{}, qa, qs, qc, Con{c, r}}, I.Row{L.Who.out{}, qa, qs, qc, r}, x1, +old => Pf0.row_f(l, R.Fix.d(f), R.Fix.g(f), L.Who.out{}, c, qa, qs, qc, r, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, old, or.yes(Bool.not(I.c.open(l, c) && (I.c.from(l, c, L.Who.out{}) && (Bool.not(I.c.silent(l, c)) && I.s.awaits(l, L.Who.out{}, c)))))))

# g: after a look at the queue. x: before it
def Went.first(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us()) -> Type:
  match g:
    case L.Went{+y, +r}:
      Mn.Ok(f, y, I.Row{L.Who.out{}, qa, qs, qc, List.append(&2, U32, r, tl)}) & Young(x, y)

def then.first(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), y: Young(x, z), s: Went.first(f, g, z, tl, qa, qs, qc)) -> Went.first(f, g, x, tl, qa, qs, qc):
  match g s:
    case L.Went{+v, +r} Tuple{a, d}:
      Tuple{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), L.Who.out{}, y, d)}

def one.first(+f: R.Fix, x: L.Line, +c: U32, +row: I.Row, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.one(L.What.answer{}, L.Who.out{}, x, c), x, row):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      Ma.answer(I.call(l, c), f, l, rev, room, over, row, c, hz, {==}, x1)

def next.first(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), h: Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, m, x, I.Row{L.Who.out{}, qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}), y: Fh.Step(x, m, L.Who.out{}), ih: @+z: L.Line -> Mn.Ok(f, z, I.Row{L.Who.out{}, qa, qs, qc, List.append(&2, U32, r, tl)}) -> Went.first(f, L.Line.go(r, L.What.answer{}, L.Who.out{}, z), z, tl, qa, qs, qc)) ->
  Went.first(f, L.Went.next(m, x, Con{c, r}, z => L.Line.go(r, L.What.answer{}, L.Who.out{}, z)), x, tl, qa, qs, qc):
  match m h y:
    case None{} Tuple{a, _} _:
      Tuple{a, {==}}
    case Some{+z} Tuple{a, b} +y1:
      then.first(f, L.Line.go(r, L.What.answer{}, L.Who.out{}, z), x, z, tl, qa, qs, qc, y1, ih(z)(pop.first(f, z, c, List.append(&2, U32, r, tl), qa, qs, qc, b, a)))

def go.first(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, qs, qc, List.append(&2, U32, cs, tl)})) -> Went.first(f, L.Line.go(cs, L.What.answer{}, L.Who.out{}, x), x, tl, qa, qs, qc):
  match cs:
    case Nil{}:
      Tuple{x1, {==}}
    case Con{+c, +r}:
      next.first(L.Line.one(L.What.answer{}, L.Who.out{}, x, c), f, x, c, r, tl, qa, qs, qc, one.first(f, x, c, I.Row{L.Who.out{}, qa, qs, qc, List.append(&2, U32, Con{c, r}, tl)}, hz, x1), Fh.one(L.What.answer{}, L.Who.out{}, x, c, L.Who.out{}),
        +z => y => go.first(r, f, z, tl, qa, qs, qc, hz, y))

# submit
# ------

def pop.submit(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Su.Known(L.Line.link(x), c, L.Who.out{}), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, Con{c, r}, qc, qf})) -> Mn.Ok(f, x, I.Row{L.Who.out{}, qa, r, qc, qf}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      ok.row(f, L.Line{l, rev, room, over}, I.Row{L.Who.out{}, qa, Con{c, r}, qc, qf}, I.Row{L.Who.out{}, qa, r, qc, qf}, x1, +old => Ps0.row_s(l, R.Fix.d(f), R.Fix.g(f), L.Who.out{}, c, qa, r, qc, qf, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, old, h))

# g: after a look at the queue. x: before it
def Went.submit(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us()) -> Type:
  match g:
    case L.Went{+y, +r}:
      Mn.Ok(f, y, I.Row{L.Who.out{}, qa, List.append(&2, U32, r, tl), qc, qf}) & Young(x, y)

def then.submit(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), y: Young(x, z), s: Went.submit(f, g, z, tl, qa, qc, qf)) -> Went.submit(f, g, x, tl, qa, qc, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, d}:
      Tuple{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), L.Who.out{}, y, d)}

def one.submit(+f: R.Fix, x: L.Line, +c: U32, +row: I.Row, +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, row)) -> Ms.Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, L.Line.one(L.What.submit{}, L.Who.out{}, x, c), x, row):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      Ms.submit(I.call(l, c), f, l, rev, room, over, row, c, hm, hz, {==}, x1)

def next.submit(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Ms.Did(z => Su.Known(L.Line.link(z), c, L.Who.out{}), f, m, x, I.Row{L.Who.out{}, qa, List.append(&2, U32, Con{c, r}, tl), qc, qf}), y: Fh.Step(x, m, L.Who.out{}), ih: @+z: L.Line -> Mn.Ok(f, z, I.Row{L.Who.out{}, qa, List.append(&2, U32, r, tl), qc, qf}) -> Went.submit(f, L.Line.go(r, L.What.submit{}, L.Who.out{}, z), z, tl, qa, qc, qf)) ->
  Went.submit(f, L.Went.next(m, x, Con{c, r}, z => L.Line.go(r, L.What.submit{}, L.Who.out{}, z)), x, tl, qa, qc, qf):
  match m h y:
    case None{} Tuple{a, _} _:
      Tuple{a, {==}}
    case Some{+z} Tuple{a, b} +y1:
      then.submit(f, L.Line.go(r, L.What.submit{}, L.Who.out{}, z), x, z, tl, qa, qc, qf, y1, ih(z)(pop.submit(f, z, c, List.append(&2, U32, r, tl), qa, qc, qf, b, a)))

def go.submit(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, List.append(&2, U32, cs, tl), qc, qf})) -> Went.submit(f, L.Line.go(cs, L.What.submit{}, L.Who.out{}, x), x, tl, qa, qc, qf):
  match cs:
    case Nil{}:
      Tuple{x1, {==}}
    case Con{+c, +r}:
      next.submit(L.Line.one(L.What.submit{}, L.Who.out{}, x, c), f, x, c, r, tl, qa, qc, qf, one.submit(f, x, c, I.Row{L.Who.out{}, qa, List.append(&2, U32, Con{c, r}, tl), qc, qf}, hm, hz, x1), Fh.one(L.What.submit{}, L.Who.out{}, x, c, L.Who.out{}),
        +z => y => go.submit(r, f, z, tl, qa, qc, qf, hm, hz, y))

def Taken.submit(+f: R.Fix, t: L.Taken, +x: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us()) -> Type:
  match t:
    case L.Taken{+y, +q}:
      Mn.Ok(f, y, I.Row{L.Who.out{}, qa, Rw.order(q), qc, qf}) & Young(x, y)

def done.submit(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), y: Young(x, z), s: Went.submit(f, g, z, Nil{}, qa, qc, qf)) -> Taken.submit(f, L.Went.done(g), x, qa, qc, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, d}:
      Tuple{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), L.Who.out{}, y, d)}

def late.submit(+f: R.Fix, g: L.Went, +late: L.Us(), +x: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), s: Went.submit(f, g, x, List.reverse(&2, U32, late), qa, qc, qf)) -> Taken.submit(f, L.Went.late(g, late, L.What.submit{}, L.Who.out{}), x, qa, qc, qf):
  match g s:
    case L.Went{+v, Nil{}} Tuple{a, d}:
      done.submit(f, L.Line.go(List.reverse(&2, U32, late), L.What.submit{}, L.Who.out{}, v), x, v, qa, qc, qf, d, go.submit(List.reverse(&2, U32, late), f, v, Nil{}, qa, qc, qf, hm, hz, (%Equal.sym(L.Us(), List.append(&2, U32, List.reverse(&2, U32, late), Nil{}), List.reverse(&2, U32, late), K.app.nil(U32, List.reverse(&2, U32, late))) : Mn.Ok(f, v, I.Row{L.Who.out{}, qa, _, qc, qf}); a)))
    case L.Went{+v, Con{+c0, +r}} Tuple{a, d}:
      Tuple{a, d}

def queue.submit(+q: L.Queue, +f: R.Fix, +x: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, Rw.order(q), qc, qf})) -> Taken.submit(f, L.Line.queue(q, x, L.What.submit{}, L.Who.out{}), x, qa, qc, qf):
  match q:
    case L.Queue{+todo, +late}:
      late.submit(f, L.Line.go(todo, L.What.submit{}, L.Who.out{}, x), late, x, qa, qc, qf, hm, hz, go.submit(todo, f, x, List.reverse(&2, U32, late), qa, qc, qf, hm, hz, x1))

def queue.if.submit(b: Bool, +q: L.Queue, +f: R.Fix, +x: L.Line, +qa: L.Us(), +qc: L.Us(), +qf: L.Us(), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, Rw.order(q), qc, qf})) -> Taken.submit(f, L.Line.queue.if(b, q, x, L.What.submit{}, L.Who.out{}), x, qa, qc, qf):
  match b:
    case True{}:
      queue.submit(q, f, x, qa, qc, qf, hm, hz, x1)
    case False{}:
      Tuple{x1, {==}}

# answer
# ------

def pop.answer(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Rh.Told(L.Line.link(x), c, L.Who.out{}), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, Con{c, r}, qs, qc, qf})) -> Mn.Ok(f, x, I.Row{L.Who.out{}, r, qs, qc, qf}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      ok.row(f, L.Line{l, rev, room, over}, I.Row{L.Who.out{}, Con{c, r}, qs, qc, qf}, I.Row{L.Who.out{}, r, qs, qc, qf}, x1, +old => Pa0.row_a(l, R.Fix.d(f), R.Fix.g(f), L.Who.out{}, c, r, qs, qc, qf, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, old, h))

# g: after a look at the queue. x: before it
def Went.answer(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us()) -> Type:
  match g:
    case L.Went{+y, +r}:
      Mn.Ok(f, y, I.Row{L.Who.out{}, List.append(&2, U32, r, tl), qs, qc, qf}) & Young(x, y)

def then.answer(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), y: Young(x, z), s: Went.answer(f, g, z, tl, qs, qc, qf)) -> Went.answer(f, g, x, tl, qs, qc, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, d}:
      Tuple{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), L.Who.out{}, y, d)}

def one.answer(+f: R.Fix, x: L.Line, +c: U32, +row: I.Row, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, row)) -> Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, L.Line.one(L.What.answer{}, L.Who.out{}, x, c), x, row):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      Ma.answer(I.call(l, c), f, l, rev, room, over, row, c, hz, {==}, x1)

def next.answer(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), h: Ms.Did(z => Rh.Told(L.Line.link(z), c, L.Who.out{}), f, m, x, I.Row{L.Who.out{}, List.append(&2, U32, Con{c, r}, tl), qs, qc, qf}), y: Fh.Step(x, m, L.Who.out{}), ih: @+z: L.Line -> Mn.Ok(f, z, I.Row{L.Who.out{}, List.append(&2, U32, r, tl), qs, qc, qf}) -> Went.answer(f, L.Line.go(r, L.What.answer{}, L.Who.out{}, z), z, tl, qs, qc, qf)) ->
  Went.answer(f, L.Went.next(m, x, Con{c, r}, z => L.Line.go(r, L.What.answer{}, L.Who.out{}, z)), x, tl, qs, qc, qf):
  match m h y:
    case None{} Tuple{a, _} _:
      Tuple{a, {==}}
    case Some{+z} Tuple{a, b} +y1:
      then.answer(f, L.Line.go(r, L.What.answer{}, L.Who.out{}, z), x, z, tl, qs, qc, qf, y1, ih(z)(pop.answer(f, z, c, List.append(&2, U32, r, tl), qs, qc, qf, b, a)))

def go.answer(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, List.append(&2, U32, cs, tl), qs, qc, qf})) -> Went.answer(f, L.Line.go(cs, L.What.answer{}, L.Who.out{}, x), x, tl, qs, qc, qf):
  match cs:
    case Nil{}:
      Tuple{x1, {==}}
    case Con{+c, +r}:
      next.answer(L.Line.one(L.What.answer{}, L.Who.out{}, x, c), f, x, c, r, tl, qs, qc, qf, one.answer(f, x, c, I.Row{L.Who.out{}, List.append(&2, U32, Con{c, r}, tl), qs, qc, qf}, hz, x1), Fh.one(L.What.answer{}, L.Who.out{}, x, c, L.Who.out{}),
        +z => y => go.answer(r, f, z, tl, qs, qc, qf, hz, y))

def Taken.answer(+f: R.Fix, t: L.Taken, +x: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us()) -> Type:
  match t:
    case L.Taken{+y, +q}:
      Mn.Ok(f, y, I.Row{L.Who.out{}, Rw.order(q), qs, qc, qf}) & Young(x, y)

def done.answer(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), y: Young(x, z), s: Went.answer(f, g, z, Nil{}, qs, qc, qf)) -> Taken.answer(f, L.Went.done(g), x, qs, qc, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, d}:
      Tuple{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), L.Who.out{}, y, d)}

def late.answer(+f: R.Fix, g: L.Went, +late: L.Us(), +x: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), s: Went.answer(f, g, x, List.reverse(&2, U32, late), qs, qc, qf)) -> Taken.answer(f, L.Went.late(g, late, L.What.answer{}, L.Who.out{}), x, qs, qc, qf):
  match g s:
    case L.Went{+v, Nil{}} Tuple{a, d}:
      done.answer(f, L.Line.go(List.reverse(&2, U32, late), L.What.answer{}, L.Who.out{}, v), x, v, qs, qc, qf, d, go.answer(List.reverse(&2, U32, late), f, v, Nil{}, qs, qc, qf, hz, (%Equal.sym(L.Us(), List.append(&2, U32, List.reverse(&2, U32, late), Nil{}), List.reverse(&2, U32, late), K.app.nil(U32, List.reverse(&2, U32, late))) : Mn.Ok(f, v, I.Row{L.Who.out{}, _, qs, qc, qf}); a)))
    case L.Went{+v, Con{+c0, +r}} Tuple{a, d}:
      Tuple{a, d}

def queue.answer(+q: L.Queue, +f: R.Fix, +x: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, Rw.order(q), qs, qc, qf})) -> Taken.answer(f, L.Line.queue(q, x, L.What.answer{}, L.Who.out{}), x, qs, qc, qf):
  match q:
    case L.Queue{+todo, +late}:
      late.answer(f, L.Line.go(todo, L.What.answer{}, L.Who.out{}, x), late, x, qs, qc, qf, hz, go.answer(todo, f, x, List.reverse(&2, U32, late), qs, qc, qf, hz, x1))

def queue.if.answer(b: Bool, +q: L.Queue, +f: R.Fix, +x: L.Line, +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, Rw.order(q), qs, qc, qf})) -> Taken.answer(f, L.Line.queue.if(b, q, x, L.What.answer{}, L.Who.out{}), x, qs, qc, qf):
  match b:
    case True{}:
      queue.answer(q, f, x, qs, qc, qf, hz, x1)
    case False{}:
      Tuple{x1, {==}}

# cancel
# ------

def pop.cancel(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), h: Rd.Kept(L.Line.link(x), c, L.Who.out{}), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, qs, Con{c, r}, qf})) -> Mn.Ok(f, x, I.Row{L.Who.out{}, qa, qs, r, qf}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      ok.row(f, L.Line{l, rev, room, over}, I.Row{L.Who.out{}, qa, qs, Con{c, r}, qf}, I.Row{L.Who.out{}, qa, qs, r, qf}, x1, +old => Pc0.row_c(l, R.Fix.d(f), R.Fix.g(f), L.Who.out{}, c, qa, qs, r, qf, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, old, h))

# g: after a look at the queue. x: before it
def Went.cancel(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us()) -> Type:
  match g:
    case L.Went{+y, +r}:
      Mn.Ok(f, y, I.Row{L.Who.out{}, qa, qs, List.append(&2, U32, r, tl), qf}) & Young(x, y)

def then.cancel(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), y: Young(x, z), s: Went.cancel(f, g, z, tl, qa, qs, qf)) -> Went.cancel(f, g, x, tl, qa, qs, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, d}:
      Tuple{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), L.Who.out{}, y, d)}

def one.cancel(+f: R.Fix, x: L.Line, +c: U32, +row: I.Row, x1: Mn.Ok(f, x, row)) -> Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, L.Line.one(L.What.cancel{}, L.Who.out{}, x, c), x, row):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      Mx.cancel(I.call(l, c), f, l, rev, room, over, row, c, {==}, x1)

def next.cancel(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), h: Ms.Did(z => Rd.Kept(L.Line.link(z), c, L.Who.out{}), f, m, x, I.Row{L.Who.out{}, qa, qs, List.append(&2, U32, Con{c, r}, tl), qf}), y: Fh.Step(x, m, L.Who.out{}), ih: @+z: L.Line -> Mn.Ok(f, z, I.Row{L.Who.out{}, qa, qs, List.append(&2, U32, r, tl), qf}) -> Went.cancel(f, L.Line.go(r, L.What.cancel{}, L.Who.out{}, z), z, tl, qa, qs, qf)) ->
  Went.cancel(f, L.Went.next(m, x, Con{c, r}, z => L.Line.go(r, L.What.cancel{}, L.Who.out{}, z)), x, tl, qa, qs, qf):
  match m h y:
    case None{} Tuple{a, _} _:
      Tuple{a, {==}}
    case Some{+z} Tuple{a, b} +y1:
      then.cancel(f, L.Line.go(r, L.What.cancel{}, L.Who.out{}, z), x, z, tl, qa, qs, qf, y1, ih(z)(pop.cancel(f, z, c, List.append(&2, U32, r, tl), qa, qs, qf, b, a)))

def go.cancel(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, qs, List.append(&2, U32, cs, tl), qf})) -> Went.cancel(f, L.Line.go(cs, L.What.cancel{}, L.Who.out{}, x), x, tl, qa, qs, qf):
  match cs:
    case Nil{}:
      Tuple{x1, {==}}
    case Con{+c, +r}:
      next.cancel(L.Line.one(L.What.cancel{}, L.Who.out{}, x, c), f, x, c, r, tl, qa, qs, qf, one.cancel(f, x, c, I.Row{L.Who.out{}, qa, qs, List.append(&2, U32, Con{c, r}, tl), qf}, x1), Fh.one(L.What.cancel{}, L.Who.out{}, x, c, L.Who.out{}),
        +z => y => go.cancel(r, f, z, tl, qa, qs, qf, y))

def Taken.cancel(+f: R.Fix, t: L.Taken, +x: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us()) -> Type:
  match t:
    case L.Taken{+y, +q}:
      Mn.Ok(f, y, I.Row{L.Who.out{}, qa, qs, Rw.order(q), qf}) & Young(x, y)

def done.cancel(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), y: Young(x, z), s: Went.cancel(f, g, z, Nil{}, qa, qs, qf)) -> Taken.cancel(f, L.Went.done(g), x, qa, qs, qf):
  match g s:
    case L.Went{+v, +r} Tuple{a, d}:
      Tuple{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), L.Who.out{}, y, d)}

def late.cancel(+f: R.Fix, g: L.Went, +late: L.Us(), +x: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), s: Went.cancel(f, g, x, List.reverse(&2, U32, late), qa, qs, qf)) -> Taken.cancel(f, L.Went.late(g, late, L.What.cancel{}, L.Who.out{}), x, qa, qs, qf):
  match g s:
    case L.Went{+v, Nil{}} Tuple{a, d}:
      done.cancel(f, L.Line.go(List.reverse(&2, U32, late), L.What.cancel{}, L.Who.out{}, v), x, v, qa, qs, qf, d, go.cancel(List.reverse(&2, U32, late), f, v, Nil{}, qa, qs, qf, (%Equal.sym(L.Us(), List.append(&2, U32, List.reverse(&2, U32, late), Nil{}), List.reverse(&2, U32, late), K.app.nil(U32, List.reverse(&2, U32, late))) : Mn.Ok(f, v, I.Row{L.Who.out{}, qa, qs, _, qf}); a)))
    case L.Went{+v, Con{+c0, +r}} Tuple{a, d}:
      Tuple{a, d}

def queue.cancel(+q: L.Queue, +f: R.Fix, +x: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, qs, Rw.order(q), qf})) -> Taken.cancel(f, L.Line.queue(q, x, L.What.cancel{}, L.Who.out{}), x, qa, qs, qf):
  match q:
    case L.Queue{+todo, +late}:
      late.cancel(f, L.Line.go(todo, L.What.cancel{}, L.Who.out{}, x), late, x, qa, qs, qf, go.cancel(todo, f, x, List.reverse(&2, U32, late), qa, qs, qf, x1))

def queue.if.cancel(b: Bool, +q: L.Queue, +f: R.Fix, +x: L.Line, +qa: L.Us(), +qs: L.Us(), +qf: L.Us(), x1: Mn.Ok(f, x, I.Row{L.Who.out{}, qa, qs, Rw.order(q), qf})) -> Taken.cancel(f, L.Line.queue.if(b, q, x, L.What.cancel{}, L.Who.out{}), x, qa, qs, qf):
  match b:
    case True{}:
      queue.cancel(q, f, x, qa, qs, qf, x1)
    case False{}:
      Tuple{x1, {==}}

