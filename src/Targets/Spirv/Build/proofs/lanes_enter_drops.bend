# A lane that takes an offer whose value nobody needs any more
# ============================================================
#
# The task that wanted the value may drop the offer (Drop of ../../Machine/group.bend) in the dispatch in which the board still gives it to a lane. Then the lane enters the frame as always (Enter.law), and asks the record at once:
# the word 9, or 10 in the other bank, is not 0. So it writes 5 into its word 17, says that it failed, and does no turn. The other case is ./lanes_takes_on.bend.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/decides.bend as Ds
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start_text.bend as W
import ../../Machine/proofs/work_over_text.bend as O
import ../../Machine/proofs/enter_ends.bend as Ee
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nu
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_links.bend as Ln
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/work_over.bend as Ov
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as Si
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_steps.bend as Sp
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_takes_on.bend as To

def Xs() -> Data:
  List<&2, U32>

def May() -> Data:
  Maybe<&2, Me.St>

# The writes
# ----------

def Fails(+ws: Xs()) -> Xs():
  Me.With(U32, ws, G.Fail(), 0, 1)

# the variables at the end
def Idle(+ws: Xs()) -> Xs():
  Me.With(U32, Fails(ws), Ma.Run(), 0, 0)

def Five(+two: Nat) -> St.Stores():
  [St.Store{0, J.Link.word(two, 17), 5}]

# what the lane sees at the end
def Quit(+u: Mm.Buffers, +two: Nat) -> Mm.Buffers:
  St.After(Five(two), u)

def there(+u: Mm.Buffers, +two: Nat, h: S.Link.is(u, two, 17, 1)) -> St.There(Five(two), u):
  (Sp.in.read(u, 0, J.Link.word(two, 17), 1, h), Unit{})

def gone(+u: Mm.Buffers, +two: Nat, +ws: Xs(), +r: L.Room(ws), +hr: S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +h17: S.Link.is(u, two, 17, 1)) -> J.Runs(Ov.Gone(), ws, u, Fails(ws), Quit(u, two)):
  +us = {[L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}] : L.Sets()}
  +e = {L.selfs(us, ws, (hr, Unit{})) : {L.Puts(us, ws) == ws : Xs()}}
  %e : {Me.Code.run(Ov.Gone(), 0, 0, 0, _, u) == Some{Me.St{Fails(_), Quit(u, two)}} : May()}
  Ro.row(Ov.Gone(), 0, us, ws, Nil{}, u, Ro.Env{Con{L.Known{G.Fail(), 1}, us}, Five(two)}, r, {==}, {==}, there(u, two, h17), {==})

def quit.five(+u: Mm.Buffers, +two: Nat, +h17: S.Link.is(u, two, 17, 1)) -> S.Link.is(Quit(u, two), two, 17, 5):
  +j = J.Link.word(two, 17)
  Equal.trans(Maybe<&2, U32>, Me.Read(Quit(u, two), 0, j), St.Get(Five(two), u, 0, j), Some{5}, St.get(Five(two), u, 0, j, there(u, two, h17)), (%Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{5}, Me.Read(u, 0, j)) == Some{5} : Maybe<&2, U32>}; {==}))

# LEMMA: every other word is as before
def quit.stays(+u: Mm.Buffers, +two: Nat, +h17: S.Link.is(u, two, 17, 1), +a: U32, +i: U32, +x: U32, no: Sp.Free(a, i, [J.Link.word(two, 17)], Nil{}), h: {Me.Read(u, a, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(Quit(u, two), a, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(Quit(u, two), a, i), Me.Read(u, a, i), Some{x}, Sp.stay(u, Quit(u, two), [J.Link.word(two, 17)], Nil{}, a, i, no, (Five(two), ({==}, (there(u, two, h17), (Inl{({==}, Inl{{==}})}, Unit{}))))), h)

# What the lane knows
# -------------------

# what it sees after Enter. x: the word of the record
def Seen(+u: Mm.Buffers, +two: Nat, +id: Nat, +b: Bool, +x: U32, +sa: U32) -> Data:
  K.P2(S.Link.is(u, two, 17, 1), K.P2(S.Link.is(u, two, G.At.own(), S.Bytes(id)), K.P2(S.Note.is(u, id, U32.add(9, Me.Bit(b)), x), K.P2(S.Link.is(u, two, 65, 3), {Me.Read(u, 0, 40) == Some{sa} : Maybe<&2, U32>}))))

def words(+cs: Mm.Buffers, +l: Nat, +two: Nat, +id: Nat, +u: Mm.Buffers, +b: Bool, +x: U32, +does: U32, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, u), h17: S.Link.is(u, two, 17, does), ho: S.Link.is(u, two, G.At.own(), S.Bytes(id)), h9: S.Note.is(u, id, U32.add(9, Me.Bit(b)), x)) ->
  V.All(O.Words(b, x, does), O.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs):
  (To.own(cs, two, l, id, u, 17n, 17, does, sm, vw, {==}, h17, {==}), ((%Equal.sym(U32, Ar.Real(Ar.Ptr{2n, 0}, O.Areas(Ln.Halves(two), id)), S.Bytes(id), To.ptr(two, id)) : V.Holds(1n, G.At.own(), _, O.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs); To.own(cs, two, l, id, u, 102n, G.At.own(), S.Bytes(id), sm, vw, {==}, ho, {==})),
    (To.note(cs, two, l, id, U32.add(9, Me.Bit(b)), x, To.other(u, cs, l, two, U32.add(Ls.At(id), U32.add(9, Me.Bit(b))), x, vw, h9), To.nine(b, Ln.Halves(two), id)), Unit{})))

# the variables that neither Fail nor Run is
def Same(+s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32) -> V.Facts():
  Con{V.Fact{G.Stage(), Ar.Num{0}}, Con{V.Fact{G.Flat(), Ar.Num{fl}}, Con{V.Fact{G.Mode(), Ar.Num{md}}, Con{V.Fact{G.Me(), Ar.Num{me}}, Con{V.Fact{G.Aside(), Ar.Num{0}}, Con{V.Fact{G.Wish(), Ar.Num{0}}, D.Facts(s, b, 1, 0, lt)}}}}}}

def fails.room(+ws: Xs(), +r: L.Room(ws)) -> L.Room(Fails(ws)):
  L.room.puts([L.Known{G.Fail(), 1}], ws, r)

def idle.room(+ws: Xs(), +r: L.Room(ws)) -> L.Room(Idle(ws)):
  L.room.puts([L.Known{Ma.Run(), 0}], Fails(ws), fails.room(ws, r))

def fail.of(+ws: Xs(), +two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, h: L.Has.all(V.Un(To.Vars(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> S.Vars.has(ws, G.Fail(), 0):
  (_, (_, (_, (_, (_, (f, _)))))) = h
  f

def same(+ws: Xs(), +two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, h: L.Has.all(V.Un(To.Vars(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws):
  (a, (c, (d, (e, (f, (_, rest)))))) = h
  (a, (c, (d, (e, (f, rest)))))

def same.put(+ws: Xs(), +two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +i: U32, +x: U32, +r: L.Room(ws), +ok: L.Yes(L.Sets.ok([L.Known{i, x}])), +of: L.Yes(L.Sets.of([L.Known{i, x}], [i])), +no: L.Sets.not(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), [i]), h: L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws)) ->
  L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), L.Puts([L.Known{i, x}], ws)):
  L.keep(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), [L.Known{i, x}], [i], ws, r, ok, of, h, no)

def fails.same(+ws: Xs(), +two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +r: L.Room(ws), h: L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), Fails(ws)):
  same.put(ws, two, s, b, me, md, lt, fl, G.Fail(), 1, r, {==}, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))), h)

def idle.same(+ws: Xs(), +two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +r: L.Room(ws), h: L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), Idle(ws)):
  same.put(Fails(ws), two, s, b, me, md, lt, fl, Ma.Run(), 0, fails.room(ws, r), {==}, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))), fails.same(ws, two, s, b, me, md, lt, fl, r, h))

# as Work.start asks for them. fa: Fail
def over(+ws: Xs(), +two: Nat, +id: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +fa: U32, +hf: S.Vars.has(ws, G.Fail(), fa), h: L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> L.Has.all(V.Un(O.Facts(s, b, 0, fa, 0), O.Areas(Ln.Halves(two), id)), ws):
  (_, (_, (_, (_, (f, (w, (x, (y, (z, _))))))))) = h
  (x, (y, (z, (f, (hf, (w, Unit{}))))))

def start(+ws: Xs(), +two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, h: L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> L.Has.all(V.Un(W.Facts(s, me, 0), W.Areas(Ln.Halves(two))), ws):
  (_, (_, (_, (e, (f, (_, (x, (y, _)))))))) = h
  (x, (y, (e, (f, Unit{}))))

def ends(+ws: Xs(), +two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +hr: S.Vars.has(ws, Ma.Run(), 0), h: L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws)) ->
  L.Has.all(V.Un(Con{V.Fact{G.Stage(), Ar.Num{0}}, Con{V.Fact{Ma.Run(), Ar.Num{Me.Bit(False{})}}, Con{V.Fact{G.Me(), Ar.Num{me}}, Con{V.Fact{G.Flat(), Ar.Num{fl}}, Con{V.Fact{G.Mode(), Ar.Num{md}}, D.Facts(s, b, 1, 0, lt)}}}}}, To.Rs(two)), ws):
  (a, (c, (d, (e, (_, (_, rest)))))) = h
  (a, (hr, (e, (c, (d, rest)))))

def base(+ws: Xs(), +two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, h: L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> Sc.Based(ws, s):
  (_, (_, (_, (_, (_, (_, (_, (y, _)))))))) = h
  y

# The code behind Enter
# ---------------------

# whether somebody needs the work: no
def asks(+ws: Xs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +x: U32, +hx: {U32.is_ne(x, 0) == True{} : Bool}, +fi: Ar.Areas.fine(O.Areas(links, rec)), +r: L.Room(ws), +su: R.Sure(Nil{}, ws, O.Facts(s, b, 0, 0, 0), O.Words(b, x, 1), cs, O.Areas(links, rec), s),
  h: {T.Code(Ov.Gone(), n, ws, cs) == Some{Me.St{Fails(ws), ds}} : May()}) -> {T.Code(O.Over(), n, ws, cs) == Some{Me.St{Fails(ws), ds}} : May()}:
  +fs = O.Facts(s, b, 0, 0, 0)
  +ps = O.Words(b, x, 1)
  +rs = O.Areas(links, rec)
  Equal.trans(May(), T.Code(O.Over(), n, ws, cs), T.Code(G.When(Ov.There(), Ov.Gone()), n, ws, cs), Some{Me.St{Fails(ws), ds}},
    Ws.when(Ee.Does(), G.When(Ov.There(), Ov.Gone()), n, ws, cs, 1, True{}, R.value(Ee.Does(), n, Nil{}, ws, fs, ps, cs, rs, s, Ar.Num{1}, r, fi, su, {==}), {==}),
    Equal.trans(May(), T.Code(G.When(Ov.There(), Ov.Gone()), n, ws, cs), T.Code(Ov.Gone(), n, ws, cs), Some{Me.St{Fails(ws), ds}},
      Ws.when(Ov.There(), Ov.Gone(), n, ws, cs, x, True{}, R.value(Ov.There(), n, Nil{}, ws, fs, ps, cs, rs, s, Ar.Num{x}, r, fi, su, Ov.there(b, s, links, rec, x, 0, 0, 0)), hx), h))

# then it does not run, and the first lane has nothing to look for
def stops(+ws: Xs(), +ds: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +x: U32, +fi: Ar.Areas.fine(O.Areas(links, rec)), +r: L.Room(ws), +ha: L.Has.all(V.Un(O.Facts(s, b, 0, 1, 0), O.Areas(links, rec)), ws), +al: V.All(O.Words(b, x, 5), O.Areas(links, rec), s, ds)) ->
  {T.Code(Ma.Let(Ma.Run(), Ee.Does(), Ee.Look()), n, ws, ds) == Some{Me.St{Me.With(U32, ws, Ma.Run(), 0, 0), ds}} : May()}:
  +fs = O.Facts(s, b, 0, 1, 0)
  +ps = O.Words(b, x, 5)
  +rs = O.Areas(links, rec)
  +zs = Me.With(U32, ws, Ma.Run(), 0, 0)
  +hb = V.known(fs, ws, G.Base(), Ar.Num{s}, rs, ha, {==})
  Equal.trans(May(), T.Code(Ma.Let(Ma.Run(), Ee.Does(), Ee.Look()), n, ws, ds), T.Code(Ee.Look(), n, zs, ds), Some{Me.St{zs, ds}},
    Si.set.by(Ma.Run(), Ee.Does(), Ee.Look(), n, Nil{}, ws, ds, rs, Ar.Num{0}, R.value(Ee.Does(), n, Nil{}, ws, fs, ps, ds, rs, s, Ar.Num{0}, r, fi, (ha, ({==}, (hb, al))), {==})),
    Ws.when(O.Test(), G.Park.look(), n, zs, ds, 0, False{}, R.value(O.Test(), n, [V.Fact{Ma.Run(), Ar.Num{0}}], ws, fs, ps, ds, rs, s, Ar.Num{0}, r, fi, (ha, ({==}, (hb, al))), {==}), {==}))

# a lane that does not run has no turn
def rests(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +sa: U32, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, u), +h40: {Me.Read(u, 0, 40) == Some{sa} : Maybe<&2, U32>}, +h65: S.Link.is(u, two, 65, 3), +r: L.Room(vs),
    +ha: L.Has.all(V.Un(Con{V.Fact{G.Stage(), Ar.Num{0}}, Con{V.Fact{Ma.Run(), Ar.Num{Me.Bit(False{})}}, Con{V.Fact{G.Me(), Ar.Num{me}}, Con{V.Fact{G.Flat(), Ar.Num{fl}}, Con{V.Fact{G.Mode(), Ar.Num{md}}, D.Facts(Ln.Start(l, two), b, 1, 0, lt)}}}}}, To.Rs(two)), vs)) -> {T.Code(Y.Last(), n, vs, cs) == Some{Me.St{vs, cs}} : May()}:
  +h = Ln.Halves(two)
  +s = Ln.Start(l, two)
  +H40 = {To.reg(cs, h, s, sa, Sc.read.zero(u, cs, s, Sl.Slice.size(two), 40, sa, Ln.fits(two, sm), vw, h40)) : V.Holds(0n, 40, sa, D.Areas(h), s, cs)}
  +al = {(H40, (To.read(cs, two, l, u, 64n, 64, sm, vw, {==}, {==}, {==}), (To.at(cs, two, l, u, 65n, 65, 3, sm, vw, {==}, h65, {==}), (To.read(cs, two, l, u, 66n, 66, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 67n, 67, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 68n, 68, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 69n, 69, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 70n, 70, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 71n, 71, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 72n, 72, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 73n, 73, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 74n, 74, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 75n, 75, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 76n, 76, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 77n, 77, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 78n, 78, sm, vw, {==}, {==}, {==}), (To.read(cs, two, l, u, 79n, 79, sm, vw, {==}, {==}, {==}), Unit{}))))))))))))))))) : V.All(Con{V.Cell{0n, G.Reg.start(), Ar.Num{sa}}, D.Words(To.Val(u, two, 64), 3, To.Val(u, two, 66), To.Val(u, two, 67), To.Val(u, two, 68), To.Val(u, two, 69), To.Val(u, two, 70), To.Val(u, two, 71), To.Val(u, two, 72), To.Val(u, two, 73), To.Val(u, two, 74), To.Val(u, two, 75), To.Val(u, two, 76), To.Val(u, two, 77), To.Val(u, two, 78), To.Val(u, two, 79))}, D.Areas(h), s, cs)}
  Ds.idle()(vs, cs, h, s, n, b, 1, 0, lt, To.Val(u, two, 64), 3, To.Val(u, two, 66), To.Val(u, two, 67), To.Val(u, two, 68), To.Val(u, two, 69), To.Val(u, two, 70), To.Val(u, two, 71), To.Val(u, two, 72), To.Val(u, two, 73), To.Val(u, two, 74), To.Val(u, two, 75), To.Val(u, two, 76), To.Val(u, two, 77), To.Val(u, two, 78), To.Val(u, two, 79), 0, 0, 0, 0, 0, 0, 0, 0, 0, False{}, me, sa, fl, 0, md, {==}, Ln.fine(two, sm), r, ha, al)

# The join
# --------

def joined(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +us: Xs(), +ws: Xs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +b: Bool, +x: U32, +me: U32, +md: U32, +lt: U32, +fl: U32, +sa: U32, +sm: Sw.Small(two), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hx: {U32.is_ne(x, 0) == True{} : Bool}, +r: L.Room(ws),
    +fi: Ar.Areas.fine(O.Areas(Ln.Halves(two), id)), +ha: L.Has.all(V.Un(To.Vars(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), ws), +h17: S.Link.is(u, two, 17, 1), +ho: S.Link.is(u, two, G.At.own(), S.Bytes(id)), +h9: S.Note.is(u, id, U32.add(9, Me.Bit(b)), x),
    +g17: S.Link.is(Quit(u, two), two, 17, 5), +go: S.Link.is(Quit(u, two), two, G.At.own(), S.Bytes(id)), +g9: S.Note.is(Quit(u, two), id, U32.add(9, Me.Bit(b)), x), +g65: S.Link.is(Quit(u, two), two, 65, 3), +g40: {Me.Read(Quit(u, two), 0, 40) == Some{sa} : Maybe<&2, U32>},
    +first: {T.Code(X.First(), n, vs, bs) == T.Code(G.Enter(), n, us, bs) : May()}, +a: {T.Code(G.Enter(), n, us, bs) == Some{Me.St{ws, cs}} : May()}, +vw: S.View.of(cs, l, two, u), +c: {T.Code(Ov.Gone(), n, ws, cs) == Some{Me.St{Fails(ws), ds}} : May()}, +wv: S.View.of(ds, l, two, Quit(u, two))) ->
      {T.Code(Y.Rest(), n, vs, bs) == Some{Me.St{Idle(ws), ds}} : May()}:
  +s = Ln.Start(l, two)
  +h = Ln.Halves(two)
  +sf = {same(ws, two, s, b, me, md, lt, fl, ha) : L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), ws)}
  +rf = fails.room(ws, r)
  +sg = {fails.same(ws, two, s, b, me, md, lt, fl, r, sf) : L.Has.all(V.Un(Same(s, b, me, md, lt, fl), To.Rs(two)), Fails(ws))}
  +al = {words(cs, l, two, id, u, b, x, 1, sm, vw, h17, ho, h9) : V.All(O.Words(b, x, 1), O.Areas(h, id), s, cs)}
  +of = {over(ws, two, id, s, b, me, md, lt, fl, 0, fail.of(ws, two, s, b, me, md, lt, fl, ha), sf) : L.Has.all(V.Un(O.Facts(s, b, 0, 0, 0), O.Areas(h, id)), ws)}
  +one = Ws.enters()(vs, bs, us, bs, ws, cs, n, first, a)
  +two2 = Ws.stays.of(ws, cs, h, s, n, me, 0, 1, To.lent(me, nz), {==}, Ln.fine(two, sm), r, start(ws, two, s, b, me, md, lt, fl, sf), (K.p2.fst(V.Holds(1n, 17, 1, O.Areas(h, id), s, cs), V.All([V.Cell{1n, G.At.own(), Ar.Ptr{2n, 0}}, V.Cell{2n, U32.add(9, Me.Bit(b)), Ar.Num{x}}], O.Areas(h, id), s, cs), al), Unit{}))
  +d = {Ma.Let(Ma.Run(), Ee.Does(), Ee.Look()) : Sh.Code}
  +ov = {asks(ws, cs, ds, h, id, s, n, b, x, hx, fi, r, (of, ({==}, (base(ws, two, s, b, me, md, lt, fl, sf), al))), c) : {T.Code(O.Over(), n, ws, cs) == Some{Me.St{Fails(ws), ds}} : May()}}
  +st = {stops(Fails(ws), ds, h, id, s, n, b, x, fi, rf, over(Fails(ws), two, id, s, b, me, md, lt, fl, 1, L.knows([L.Known{G.Fail(), 1}], ws, G.Fail(), 1, r, {==}, {==}), sg), words(ds, l, two, id, Quit(u, two), b, x, 5, sm, wv, g17, go, g9)) : {T.Code(d, n, Fails(ws), ds) == Some{Me.St{Idle(ws), ds}} : May()}}
  +three = {Equal.trans(May(), T.Code(W.Part(), n, ws, cs), T.Code(d, n, Fails(ws), ds), Some{Me.St{Idle(ws), ds}}, Equal.cong(May(), May(), m => T.Goes(m, d, n), T.Code(O.Over(), n, ws, cs), Some{Me.St{Fails(ws), ds}}, ov), st) : {T.Code(W.Part(), n, ws, cs) == Some{Me.St{Idle(ws), ds}} : May()}}
  +work = {Equal.trans(May(), T.Code(G.Work.start(), n, vs, bs), T.Code(W.Second(), n, ws, cs), Some{Me.St{Idle(ws), ds}}, one, Equal.trans(May(), T.Code(W.Second(), n, ws, cs), T.Code(W.Part(), n, ws, cs), Some{Me.St{Idle(ws), ds}}, two2, three)) : {T.Code(G.Work.start(), n, vs, bs) == Some{Me.St{Idle(ws), ds}} : May()}}
  Equal.trans(May(), T.Code(Y.Rest(), n, vs, bs), T.Code(Y.Last(), n, Idle(ws), ds), Some{Me.St{Idle(ws), ds}}, Equal.cong(May(), May(), m => T.Goes(m, Y.Last(), n), T.Code(G.Work.start(), n, vs, bs), Some{Me.St{Idle(ws), ds}}, work),
    rests(l, two, n, Idle(ws), ds, Quit(u, two), b, me, md, lt, fl, sa, sm, wv, g40, g65, idle.room(ws, r), ends(Idle(ws), two, s, b, me, md, lt, fl, L.knows([L.Known{Ma.Run(), 0}], Fails(ws), Ma.Run(), 0, rf, {==}, {==}), idle.same(ws, two, s, b, me, md, lt, fl, r, sf))))
