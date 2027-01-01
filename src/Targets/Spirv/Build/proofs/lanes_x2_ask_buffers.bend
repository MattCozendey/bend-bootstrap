# X2: what the host makes of the buffers after a dispatch of the first module
# ===========================================================================
#
# LEMMA answers: Answers.law of ./lanes_x2_ask.bend. With a question (status 7) the machine alone goes on with the status 0: the host writes in the word 4 whether the other module is ready, and both start the next dispatch alike (`answered` of ../../Machine/proofs/wait_host.bend).
# Without one both have the same status, and the host does the same on both (LEMMA serve of ./lanes_x2_answer.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/fresh.bend as Fr
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_boots_host.bend as Bh
import ./lanes_control_zero.bend as Ze
import ./lanes_x2.bend as X
import ./lanes_x2_both.bend as Bo
import ./lanes_x2_answer.bend as An
import ./lanes_x2_once.bend as O
import ./lanes_x2_ask.bend as Ak

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The words that the host reads
# -----------------------------

def Value(+w: Mm.Buffers, +i: U32) -> Data:
  Hp.Ex(U32, x => {Me.Read(w, 0, i) == Some{x} : MU()})

def value.of(b: MB(), +i: U32, h: Sigma<&2, &2, Mm.Buffer, d => K.P2({b == Some{d} : MB()}, {Me.Has(d, i) == True{} : Bool})>) -> Hp.Ex(U32, x => {Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, i)) == Some{x} : MU()}):
  (+d, (+e, +q)) = h
  %Equal.sym(MB(), b, Some{d}, e) : Hp.Ex(U32, x => {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{x} : MU()})
  (U32{Mm.Buffer.word(d, i)}, (%Equal.sym(Bool, Me.Has(d, i), True{}, q) : {Bool.pick(MU(), _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{U32{Mm.Buffer.word(d, i)}} : MU()}; {==}))

def value(+w: Mm.Buffers, +i: U32, h: Wa.In(w, i)) -> Value(w, i):
  (+n, (+e, +q)) = h
  value.of(Mm.Buffers.at(w, 0), i, W.in.of(Mm.Buffers.at(w, 0), i, n, e, q))

def control.eq(+w: Mm.Buffers, +m: Mm.Buffers, +i: U32, +e: {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()}, h: Value(w, i)) -> {Sv.Spirv.control(w, i) == Sv.Spirv.control(m, i) : U32}:
  (+x, +r) = h
  Equal.trans(U32, Sv.Spirv.control(w, i), x, Sv.Spirv.control(m, i), Bh.control(w, i, x, r), Equal.sym(U32, Sv.Spirv.control(m, i), x, Bh.control(m, i, x, Equal.trans(MU(), Me.Read(m, 0, i), Me.Read(w, 0, i), Some{x}, Equal.sym(MU(), Me.Read(w, 0, i), Me.Read(m, 0, i), e), r))))

# a word below 64 that the two have together
def control(+size: Nat, +ds: Mm.Buffers, +m: Mm.Buffers, +i: Nat, +ro: Wa.Room(size), +l: Wa.Like(Mm.Buffers.settle(ds), m, size, Wa.Asks()), +fi: Sc.Yes(N.fits(Nu.n32(), i)), +f30: Sc.Yes(N.fits(Nu.n30(), i)), +h: {Nat.is_lt(i, 64n) == True{} : Bool}, +o: {Wa.Words.has(Wa.Asks(), Gr.U(i)) == False{} : Bool}) -> {Sv.Spirv.control(ds, Gr.U(i)) == Sv.Spirv.control(m, Gr.U(i)) : U32}:
  (+f, +r) = ro
  +w = Mm.Buffers.settle(ds)
  Equal.trans(U32, Sv.Spirv.control(ds, Gr.U(i)), Sv.Spirv.control(w, Gr.U(i)), Sv.Spirv.control(m, Gr.U(i)), Equal.sym(U32, Sv.Spirv.control(w, Gr.U(i)), Sv.Spirv.control(ds, Gr.U(i)), Se.control(ds, Gr.U(i))),
    control.eq(w, m, Gr.U(i), Bo.like.at(w, m, size, Gr.U(i), N.fits.more(30n, 2n, size, f), l, o, K.and.r(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Gr.U(size)), Wa.low(i, size, f, r, fi, f30, h))),
      value(w, Gr.U(i), Wa.room.in(w, i, size, (f, r), Wa.size.of(w, m, size, Wa.Asks(), l), fi, f30, h))))

# The next dispatch
# -----------------

# the buffers of the next dispatch, from those without marks
def buf(+ds: Mm.Buffers, +ts: X.Rounds()) -> {Md.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts)) == Ak.Buf(ds, ts) : Mm.Buffers}:
  On.ready(ds, Sv.Spirv.turn(ts))

def next.size(+size: Nat, +w: Mm.Buffers, +n: Nat, s: {W.Size(w, 0) == Some{Gr.U(size)} : MU()}) -> {W.Size(Md.Ready(w, n), 0) == Some{Gr.U(size)} : MU()}:
  +w1 = Sv.Spirv.with_control(w, 0, 0)
  Equal.trans(MU(), W.Size(Md.Ready(w, n), 0), W.Size(w1, 0), Some{Gr.U(size)}, Fr.size(w1, 2, U32.from_nat(n)), Equal.trans(MU(), W.Size(w1, 0), W.Size(w, 0), Some{Gr.U(size)}, Fr.size(w, 0, 0), s))

def next.zeros(+size: Nat, +w: Mm.Buffers, +n: Nat, +ro: Wa.Room(size), s: {W.Size(w, 0) == Some{Gr.U(size)} : MU()}, z: Ze.Zeros(w)) -> Ze.Zeros(Md.Ready(w, n)):
  O.ready(size, w, n, ro, next.size(size, w, n, s), z)

def next.word(+size: Nat, +w: Mm.Buffers, +n: Nat, +i: U32, +x: U32, +ro: Wa.Room(size), +s: {W.Size(w, 0) == Some{Gr.U(size)} : MU()}, +a: {U32.is_eq(i, 0) == False{} : Bool}, +b: {U32.is_eq(i, 2) == False{} : Bool}, h: {Me.Read(w, 0, i) == Some{x} : MU()}) -> {Me.Read(Md.Ready(w, n), 0, i) == Some{x} : MU()}:
  Equal.trans(MU(), Me.Read(Md.Ready(w, n), 0, i), Me.Read(w, 0, i), Some{x}, Wh.next.kept(w, U32.from_nat(n), size, i, ro, s, a, b), h)

# Without a question
# ------------------

def One(+b: Bool, +ts: X.Rounds(), +m1: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And(S.Control.is(w, 1, 0), X.One.like(True{}, b, w, m1)), Gc.And({b == True{} : Bool}, Ak.Alike(w, Md.Ready(m1, Sv.Spirv.turn(ts)))))

# the word 1 names the first module, or the other one, and then b is the choice
def Which(+nm: U32, +b: Bool) -> Data:
  Gc.Alt({nm == 0 : U32}, Gc.And({nm == 1 : U32}, {b == True{} : Bool}))

def names(+b: Bool, +nm: U32, +ts: X.Rounds(), +ds1: Mm.Buffers, +m1: Mm.Buffers, +size: Nat, wh: Which(nm, b), st: Bo.Stage(size, nm, Mm.Buffers.settle(ds1), m1)) -> Ak.Names(b, ds1, ts, m1):
  match wh st:
    case Inl{+e} Tuple{Tuple{Tuple{+f, +r}, +pg}, Tuple{Tuple{+l, Tuple{+z, +z1}}, Tuple{+zw, +zm}}}:
      +t = Sv.Spirv.turn(ts)
      +w = Mm.Buffers.settle(ds1)
      +ro = {(f, r) : Wa.Room(size)}
      +sw = Wa.size.of(w, m1, size, Wa.Asks(), l)
      %buf(ds1, ts) : One(b, ts, m1, _)
      Inl{(next.word(size, w, t, 1, 0, ro, sw, {==}, {==}, (%e : S.Control.is(w, 1, _); z1)), ((next.zeros(size, w, t, ro, sw, zw), zm), (size, ((ro, pg), (t, (False{}, (Wh.went(w, m1, size, U32.from_nat(t), f, r, l, z), Unit{})))))))}
    case Inr{Tuple{+e, +eb}} Tuple{Tuple{+ro, +pg}, Tuple{Tuple{+l, Tuple{+z, +z1}}, Tuple{+zw, +zm}}}:
      +t = Sv.Spirv.turn(ts)
      +w = Mm.Buffers.settle(ds1)
      +sw = Wa.size.of(w, m1, size, Wa.Asks(), l)
      +sm = Wa.size.m(w, m1, size, Wa.Asks(), l)
      %buf(ds1, ts) : One(b, ts, m1, _)
      Inr{(eb, ((next.zeros(size, w, t, ro, sw, zw), next.zeros(size, m1, t, ro, sm, zm)), (next.word(size, w, t, 1, 1, ro, sw, {==}, {==}, (%e : S.Control.is(w, 1, _); z1)), (size, ((ro, pg), Wh.next.like(w, m1, size, Wa.Asks(), U32.from_nat(t), ro, l))))))}

def told(+z: X.Fixed, +b: Bool, +nm: U32, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +y: Sv.Spirv.Next, +c: Md.Cfg, +wh: Which(nm, b), h: An.Rel(X.Run.free(X.Fixed.run(z)), nm, X.Fixed.host(z), order, ts, Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), xs, qs, y, c)) -> Ak.Answered(z, b, order, ts, m, xs, qs, y, c):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{Tuple{+q, Tuple{+ds1, Tuple{+m1, Tuple{+gs1, Tuple{+xs1, Tuple{+qs1, Tuple{+ey, Tuple{Tuple{+es, +et}, Tuple{Tuple{+size, +st}, Tuple{+g1, +g2}}}}}}}}}}}}:
      Inr{Inr{(q, (ds1, (m1, (gs1, (xs1, (qs1, (b, (ey, ((es, et), ((g1, g2), (Inl{{==}}, names(b, nm, ts, ds1, m1, size, wh, st))))))))))))}}

def like(+z: X.Fixed, +b: Bool, +nm: U32, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +hm: Bo.Low(X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +size: Nat, +wh: Which(nm, b), +ro: Wa.Room(size), +l: Wa.Like(Mm.Buffers.settle(ds), m, size, Wa.Asks()), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m)) ->
  Ak.Answered(z, b, order, ts, m, xs, qs, Ak.Serve(z, order, ts, gs, ds, xs, qs), X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z))):
  +c0 = {control(size, ds, m, 0n, ro, l, {==}, {==}, {==}, {==}) : {Sv.Spirv.control(ds, 0) == Sv.Spirv.control(m, 0) : U32}}
  +c3 = {control(size, ds, m, 3n, ro, l, {==}, {==}, {==}, {==}) : {Sv.Spirv.control(ds, 3) == Sv.Spirv.control(m, 3) : U32}}
  +c4 = {control(size, ds, m, 4n, ro, l, {==}, {==}, {==}, {==}) : {Sv.Spirv.control(ds, 4) == Sv.Spirv.control(m, 4) : U32}}
  +r = X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z))
  +h = X.Fixed.host(z)
  %Equal.sym(U32, Sv.Spirv.control(ds, 0), Sv.Spirv.control(m, 0), c0) : Ak.Answered(z, b, order, ts, m, xs, qs, Sv.Spirv.serve(_, h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs), r)
  %Equal.sym(U32, Sv.Spirv.control(ds, 3), Sv.Spirv.control(m, 3), c3) : Ak.Answered(z, b, order, ts, m, xs, qs, Sv.Spirv.serve(Sv.Spirv.control(m, 0), h, ds, _, Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs), r)
  %Equal.sym(U32, Sv.Spirv.control(ds, 4), Sv.Spirv.control(m, 4), c4) : Ak.Answered(z, b, order, ts, m, xs, qs, Sv.Spirv.serve(Sv.Spirv.control(m, 0), h, ds, Sv.Spirv.control(m, 3), _, order, ts, gs, xs, qs), r)
  told(z, b, nm, order, ts, m, xs, qs, Sv.Spirv.serve(Sv.Spirv.control(m, 0), h, ds, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), order, ts, gs, xs, qs), r, wh,
    An.serve(Sv.Spirv.control(m, 0), X.Run.free(X.Fixed.run(z)), nm, h, order, ts, m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), xs, qs, size, ds, gs, gr, hm, st))

# With a question
# ---------------

# the answer says whether the other module is ready
def Is.ready(+ts: X.Rounds()) -> Bool:
  U32.is_eq(Sv.Spirv.ready(ts), 1)

def choice(ts: X.Rounds(), +b: Bool, +m: Mm.Buffers, w: X.Wide(m)) -> Ak.Choice(b, Is.ready(ts), m):
  match ts:
    case Nil{}:
      Inr{Inl{{==}}}
    case Con{Sv.Spirv.Round{_, _, True{}}, _}:
      Inr{Inr{w}}
    case Con{Sv.Spirv.Round{_, _, False{}}, _}:
      Inr{Inl{{==}}}

def said(ts: X.Rounds(), +w: Mm.Buffers, h: Wa.Has(w, 4, Sv.Spirv.ready(ts))) -> X.Word.said(True{}, Is.ready(ts), w):
  match ts h:
    case Nil{} e:
      Inl{e}
    case Con{Sv.Spirv.Round{_, _, True{}}, _} e:
      Inr{(e, {==})}
    case Con{Sv.Spirv.Round{_, _, False{}}, _} e:
      Inl{e}

# no driver call
def none(free: Bool) -> X.Grants(free, Nil{}):
  match free:
    case True{}:
      {==}
    case False{}:
      Unit{}

def asked(+z: X.Fixed, +b: Bool, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +size: Nat, +ro: Wa.Room(size), +pg: Up.Paged(Gr.U(size)), +zw: Ze.Zeros(Mm.Buffers.settle(ds)), +zm: Ze.Zeros(m), +a: Wa.Asked(Mm.Buffers.settle(ds), m, size), +wd: X.Wide(m), +one: Wa.Has(Mm.Buffers.settle(ds), 1, 0)) ->
  Ak.Answered(z, b, order, ts, m, xs, qs, Ak.Serve(z, order, ts, gs, ds, xs, qs), X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z))):
  (+f, +rm) = ro
  (+l, (+m0, (+w7, _))) = a
  +hs = {Con{0, Con{3, Wa.Asks()}} : List<&2, U32>}
  +w = Mm.Buffers.settle(ds)
  +t = Sv.Spirv.turn(ts)
  +r = Sv.Spirv.ready(ts)
  +sw = Wa.size.of(w, m, size, hs, l)
  +i4 = {Wa.room.in(w, 4n, size, ro, sw, {==}, {==}, {==}) : Wa.In(w, 4)}
  +wa = Sv.Spirv.with_control(w, 4, r)
  +da = Sv.Spirv.with_control(ds, 4, r)
  +sa = {Equal.trans(MU(), W.Size(wa, 0), W.Size(w, 0), Some{Gr.U(size)}, Fr.size(w, 4, r), sw) : {W.Size(wa, 0) == Some{Gr.U(size)} : MU()}}
  +ew = {Equal.trans(Mm.Buffers, Md.Ready(wa, t), Md.Ready(Mm.Buffers.settle(da), t), Ak.Buf(da, ts), Equal.cong(Mm.Buffers, Mm.Buffers, x => Md.Ready(x, t), wa, Mm.Buffers.settle(da), Se.with_control(ds, 4, r)), buf(da, ts)) : {Md.Ready(wa, t) == Ak.Buf(da, ts) : Mm.Buffers}}
  +c0 = {Equal.trans(U32, Sv.Spirv.control(ds, 0), Sv.Spirv.control(w, 0), 7, Equal.sym(U32, Sv.Spirv.control(w, 0), Sv.Spirv.control(ds, 0), Se.control(ds, 0)), Bh.control(w, 0, 7, w7)) : {Sv.Spirv.control(ds, 0) == 7 : U32}}
  +one1 = {next.word(size, wa, t, 1, 0, ro, sa, {==}, {==}, Equal.trans(MU(), Me.Read(wa, 0, 1), Me.Read(w, 0, 1), Some{0}, Wh.kept(w, 4, r, 1, i4, {==}), one)) : S.Control.is(Md.Ready(wa, t), 1, 0)}
  +zn = {next.zeros(size, wa, t, ro, sa, Ze.write(w, 0, 4, r, wa, Wh.puts(w, 4, r, i4), zw)) : Ze.Zeros(Md.Ready(wa, t))}
  +sd = {said(ts, Md.Ready(wa, t), next.word(size, wa, t, 4, r, ro, sa, {==}, {==}, W.there.of(w, 0, 4, r, wa, W.changed(w, 0, 4, r, wa, Wh.puts(w, 4, r, i4))))) : X.Word.said(True{}, Is.ready(ts), Md.Ready(wa, t))}
  +nm = {(%ew : One(Is.ready(ts), ts, m, _); Inl{(one1, ((zn, zm), (size, ((ro, pg), (t, (True{}, (Wh.answered(w, m, size, r, U32.from_nat(t), f, rm, a), sd)))))))}) : Ak.Names(Is.ready(ts), da, ts, m)}
  %Equal.sym(U32, Sv.Spirv.control(ds, 0), 7, c0) : Ak.Answered(z, b, order, ts, m, xs, qs, Sv.Spirv.serve(_, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs), X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z)))
  Inr{Inr{(X.Asking.none{}, (da, (m, (gs, (xs, (qs, (Is.ready(ts), ({==}, ((Bh.control(m, 0, 0, m0), {==}), ((gr, none(X.Run.free(X.Fixed.run(z)))), (choice(ts, b, m, wd), nm)))))))))))}}

# Both
# ----

def both(+z: X.Fixed, +b: Bool, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +hm: Bo.Low(X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), h: X.One.like(False{}, b, Mm.Buffers.settle(ds), m)) ->
  Ak.Answered(z, b, order, ts, m, xs, qs, Ak.Serve(z, order, ts, gs, ds, xs, qs), X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z))):
  match h:
    case Tuple{Tuple{+zw, +zm}, Tuple{+size, Tuple{Tuple{+ro, +pg}, Inl{Tuple{+a, Tuple{+wd, +one}}}}}}:
      asked(z, b, order, ts, gs, ds, m, xs, qs, gr, size, ro, pg, zw, zm, a, wd, one)
    case Tuple{Tuple{+zw, +zm}, Tuple{+size, Tuple{Tuple{+ro, +pg}, Inr{Tuple{Tuple{+l, +q}, Inl{+n}}}}}}:
      like(z, b, 0, order, ts, gs, ds, m, xs, qs, hm, gr, size, Inl{{==}}, ro, l, ((ro, pg), ((l, (q, n)), (zw, zm))))
    case Tuple{Tuple{+zw, +zm}, Tuple{+size, Tuple{Tuple{+ro, +pg}, Inr{Tuple{Tuple{+l, +q}, Inr{Tuple{+n, +eb}}}}}}}:
      like(z, b, 1, order, ts, gs, ds, m, xs, qs, hm, gr, size, Inr{({==}, eb)}, ro, l, ((ro, pg), ((l, (q, n)), (zw, zm))))

def low(+z: X.Fixed, h: X.Fixed.fine(z)) -> Bo.Low(X.Fixed.most(z)):
  match h:
    case Tuple{_, Tuple{+hm, _}}:
      hm

# LEMMA
def answers() -> Ak.Answers.law():
  +z => +b => +order => +ts => +gs => +ds => +m => +xs => +qs => fi => +gr => lk =>
    both(z, b, order, ts, gs, ds, m, xs, qs, low(z, fi), gr, (%Se.twice(ds) : X.One.like(False{}, b, _, m); lk))
