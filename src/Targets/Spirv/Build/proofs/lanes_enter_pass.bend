# A free lane takes an offer: Enter and Top with the state
# ========================================================
#
# Enter.law and Enter.top.law of ./lanes_enter.bend, one after the other, on the slice of the lane: from Enter in the first part of Work.start to the end of Group.decide (./lanes_takes_on.bend). At its end the lane has its own work
# and nothing else (Tracks), and the machine is at the call that enters the frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../tuning.bend as Tune
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as Sto
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/work_over_text.bend as O
import ../../Machine/proofs/enter_ends.bend as Ee
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fr
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as St
import ./lanes_links.bend as Ln
import ./lanes_enter.bend as E
import ./lanes_enter_counted.bend as Ec
import ./lanes_stands.bend as Sd
import ./lanes_takes_on.bend as To

def Xs() -> Data:
  List<&2, U32>

# The variables
# -------------

# what the lane has before Enter, and what no code changes up to the end of the pass
def Old(+s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32) -> V.Facts():
  [V.Fact{G.Stage(), Ar.Num{0}}, V.Fact{G.Flat(), Ar.Num{fl}}, V.Fact{G.Mode(), Ar.Num{md}}, V.Fact{G.Me(), Ar.Num{me}}, V.Fact{G.Aside(), Ar.Num{0}}, V.Fact{G.Fail(), Ar.Num{0}}, V.Fact{G.Wish(), Ar.Num{0}},
    V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{s}}, V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, V.Fact{G.Late.var(), Ar.Num{lt}}, V.Fact{G.On(), Ar.Num{1}}]

def all.stay(+kn: L.Sets(), +vs: Xs(), +ws: Xs(), +js: Xs(), +r: L.Room(vs), h: J.Sets(vs, ws, js), +k: L.Has.all(kn, vs), n: L.Sets.not(kn, js)) -> L.Has.all(kn, ws):
  (+us, h1) = h
  (+e, h2) = h1
  (ok, of) = h2
  %Equal.sym(Xs(), ws, L.Puts(us, vs), e) : L.Has.all(kn, _)
  L.keep(kn, us, js, vs, r, ok, of, k, n)

def olds(+two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +vs: Xs(), +ws: Xs(), +r: L.Room(vs), h: J.Sets(vs, ws, E.Enter.vars()), +k: L.Has.all(V.Un(Old(s, b, me, md, lt, fl), To.Rs(two)), vs)) -> L.Has.all(V.Un(Old(s, b, me, md, lt, fl), To.Rs(two)), ws):
  all.stay(V.Un(Old(s, b, me, md, lt, fl), To.Rs(two)), vs, ws, E.Enter.vars(), r, h, k, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))

def news(+two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +ws: Xs(), +hf: S.Vars.has(ws, G.Fc(), 1), +hd: S.Vars.has(ws, G.Ready(), 0), h: L.Has.all(V.Un(Old(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> L.Has.all(V.Un(To.Vars(s, b, me, md, lt, fl), To.Rs(two)), ws):
  (a, (c, (d, (e, (f, (g, (i, (j, (k, (m, (n, _))))))))))) = h
  (a, (c, (d, (e, (f, (g, (i, (j, (k, (m, (hf, (hd, (n, Unit{})))))))))))))

def on.of(+two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +ws: Xs(), h: L.Has.all(V.Un(Old(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> S.Vars.has(ws, G.On(), 1):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _)))))))))))) = h
  a

# Run is none of the variables of the entries
def run.stay(+ws: Xs(), +i: U32, +x: U32, +r: L.Room(ws), +no: {U32.is_eq(Ma.Run(), i) || False{} == False{} : Bool}, h: S.Vars.has(ws, i, x)) -> S.Vars.has(Ee.Runs(ws), i, x):
  St.sets.stay(ws, Ee.Runs(ws), [Ma.Run()], i, x, r, no, ([L.Known{Ma.Run(), 1}], ({==}, ({==}, {==}))), h)

def fc.of(+id: Nat, +o: S.Offer, +fs: S.Frames(), +ws: Xs(), +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space, h: E.Works(id, o, fs, ws, u, n, ms, two, c, s)) -> S.Vars.has(ws, G.Fc(), 1):
  match c h:
    case S.Cells{_, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{a, _}}}, _}:
      a

def works.run(+id: Nat, +o: S.Offer, +fs: S.Frames(), +ws: Xs(), +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space, +r: L.Room(ws), h: E.Works(id, o, fs, ws, u, n, ms, two, c, s)) -> E.Works(id, o, fs, Ee.Runs(ws), u, n, ms, two, c, s):
  match c h:
    case S.Cells{+m, +shown, _, _} Tuple{Tuple{a, Tuple{b, Tuple{d, e}}}, rest}:
      ((run.stay(ws, G.Rel(), Gr.U(Sl.Slice.links(two)), r, {==}, a), (run.stay(ws, G.Ent(), 1, r, {==}, b), (run.stay(ws, G.Fc(), 1, r, {==}, d), run.stay(ws, G.Join(), 1, r, {==}, e)))), rest)

# The memory
# ----------

def own.links(+id: Nat, +o: S.Offer, +fs: S.Frames(), +ws: Xs(), +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space, h: E.Works(id, o, fs, ws, u, n, ms, two, c, s)) -> K.P2(S.Link.is(u, two, 65, 3), S.Link.is(u, two, G.At.own(), S.Bytes(id))):
  match c h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{Tuple{_, ab}, _}}:
      ab

def space.of(+id: Nat, +o: S.Offer, +fs: S.Frames(), +ws: Xs(), +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space, h: E.Works(id, o, fs, ws, u, n, ms, two, c, s)) -> S.Space.at(n, u, s):
  match c h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}:
      a

def Space.start(s: S.Space) -> Nat:
  match s:
    case S.Space{a, _, _, _, _, _}:
      a

# the word 40: where the room of the lane starts
def start.of(+n: Lr.Nums, +v: Mm.Buffers, +a: Nat, h: Ls.Has(n, Nt.Wd.adr{a}, v, 0, 20n)) -> {Me.Read(v, 0, 40) == Some{Cd.Low8(a)} : Maybe<&2, U32>}:
  (+lo, (_, ((_, (e, _)), (x, _)))) = h
  %Equal.trans(U32, lo, Lr.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), e, Ex.number.k(n, Cd.Low8(a))) : {Me.Read(v, 0, 40) == Some{_} : Maybe<&2, U32>}
  x

def start(+n: Lr.Nums, +v: Mm.Buffers, s: S.Space, h: S.Space.at(n, v, s)) -> {Me.Read(v, 0, 40) == Some{Cd.Low8(Space.start(s))} : Maybe<&2, U32>}:
  match s h:
    case S.Space{+a, _, _, _, _, _} Tuple{_, Tuple{x, _}}:
      start.of(n, v, a, x)

def fine.with(+y: Rt.Layout, c: S.Cells, +m: List<&2, Nt.Wd>, h: S.Cells.fine(y, c)) -> S.Cells.fine(y, S.Cells.with(c, m)):
  match c:
    case S.Cells{_, _, _, _}:
      h

def lanes.with(c: S.Cells, +m: List<&2, Nt.Wd>, +l: Nat, +s: S.Space, h: {S.Spaces.of(J.Cells.lanes(c), l) == Some{s} : Maybe<&2, S.Space>}) -> {S.Spaces.of(J.Cells.lanes(S.Cells.with(c, m)), l) == Some{s} : Maybe<&2, S.Space>}:
  match c:
    case S.Cells{_, _, _, _}:
      h

def size.of(+v: Mm.Buffers, +u: Mm.Buffers, +js: Xs(), +ks: Xs(), h: J.Writes(v, u, js, ks)) -> {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}:
  (+cs, h1) = h
  (e, h2) = h1
  (t, _) = h2
  %Equal.sym(Mm.Buffers, u, Sto.After(cs, v), e) : {W.Size(_, 1) == W.Size(v, 1) : Maybe<&2, U32>}
  Sto.after.size(cs, v, 1, t)

def reaches(+v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +e: {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, h: J.Reaches(v, a)) -> J.Reaches(u, a):
  (+q, h1) = h
  (f, h2) = h1
  (z, le) = h2
  (q, (f, (Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, e, z), le)))

# LEMMA: the lane stands in its memory as before, after writes into it
def stands(+l: Nat, +c: S.Cells, +m: List<&2, Nt.Wd>, +s: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +js: Xs(), +ks: Xs(), w: J.Writes(v, u, js, ks), h: J.Stands(l, c, s, v)) -> J.Stands(l, S.Cells.with(c, m), s, u):
  (a, h1) = h
  (b, r) = h1
  (fine.with(Tune.layout(), c, m, a), (lanes.with(c, m, l, s, b), reaches(v, u, S.Space.watch(s, 958n), size.of(v, u, js, ks, w), r)))

# The join
# --------

def len.of(+vs: Xs(), +ws: Xs(), +js: Xs(), h: J.Sets(vs, ws, js), +e: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}) -> {List.length(&2, U32, ws) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  (+us, h1) = h
  (a, _) = h1
  %Equal.sym(Xs(), ws, L.Puts(us, vs), a) : {List.length(&2, U32, _) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}
  Equal.trans(Nat, List.length(&2, U32, L.Puts(us, vs)), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), St.puts.len(us, vs), e)

# WHAT THE PASS GIVES. v: what the lane sees before it. u1: what it saw when it had its memory. ws, u, m: after Enter. xs, y, m2: the variables, what the lane sees and the memory at the end
def Facts(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +u1: Mm.Buffers, +c: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +xs: Xs(), +y: Mm.Buffers, +m2: List<&2, Nt.Wd>) -> Data:
  Gc.And(J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, xs, y, n, ms, two, S.Cells.with(S.Cells.with(c, m), m2), s), Gc.And(E.Cpu(ws, top, at), Gc.And(E.Trees(S.Cells.with(c, m), s, o, fs, w), Gc.And(Nw.Room.now(m2, s, 1n),
    Gc.And(S.Wrote(S.Cells.mem(c), m, [Gc.Spot{S.Space.watch(s, 0n), 1n}]), Gc.And(S.Wrote(S.Cells.mem(S.Cells.with(c, m)), m2, [J.Watch.spot(s)]), Gc.And(J.Sets(us, ws, E.Enter.vars()), Gc.And(J.Sets(Ee.Runs(ws), xs, J.Top.vars()),
      Gc.And(J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]), Gc.And(J.Writes(u, y, Nil{}, J.Top.words(s)), Gc.And(J.Runs(G.Enter(), us, v, ws, u), Gc.And(E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s),
        Gc.And(S.Vars.has(ws, G.Ripe(), 1), Gc.And(S.Vars.has(ws, G.Ready(), 0), Gc.And(S.Link.is(u, two, 17, 1), {Nt.Mem.get(m, S.Space.watch(s, 0n)) == w : Nt.Wd})))))))))))))))

# when the run is r
def Done(+r: Maybe<&2, Me.St>, +l: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u1: Mm.Buffers, +c: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32) -> Type:
  Sigma<Xs(), ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => Sigma<Xs(), xs => Sigma<Mm.Buffers, y => Sigma<List<&2, Nt.Wd>, m2 => To.Ran(r, l, two, bs, xs, y) & Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2)>>>>>>

# that the record of the task says nothing in the bank b, after Enter: it writes into its own room only
def Quiet(+u1: Mm.Buffers, +two: Nat, +top: Nat, +s: S.Space, +id: Nat, +b: Bool) -> Type:
  @+u: Mm.Buffers -> J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]) -> S.Note.is(u, id, U32.add(9, Me.Bit(b)), 0)

def topped(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Space.start(s)), 0) == True{} : Bool}, +fi: Ar.Areas.fine(O.Areas(Ln.Halves(two), id)), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +len: {List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
    +ko: L.Has.all(V.Un(Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : Maybe<&2, Me.St>}, +st: J.Stands(l, c, s, u1),
    +run: J.Runs(G.Enter(), us, v, ws, u), +wk: E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s), cp: E.Cpu(ws, top, at), tr: E.Trees(S.Cells.with(c, m), s, o, fs, w), +h17: S.Link.is(u, two, 17, 1), +hrp: S.Vars.has(ws, G.Ripe(), 1), +hd: S.Vars.has(ws, G.Ready(), 0), wr: S.Wrote(S.Cells.mem(c), m, [Gc.Spot{S.Space.watch(s, 0n), 1n}]),
    +js: J.Sets(us, ws, E.Enter.vars()), wt: J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]), +wm: {Nt.Mem.get(m, S.Space.watch(s, 0n)) == w : Nt.Wd}, +q: S.Note.is(u, id, U32.add(9, Me.Bit(b)), 0), +rw: L.Room(ws), t: Sigma<Xs(), xs => Sigma<Mm.Buffers, y => Sigma<List<&2, Nt.Wd>, m2 =>
      J.Runs(G.Top(), Ee.Runs(ws), u, xs, y) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, xs, y, n, ms, two, S.Cells.with(S.Cells.with(c, m), m2), s) & Nw.Room.now(m2, s, 1n) & S.Wrote(S.Cells.mem(S.Cells.with(c, m)), m2, [J.Watch.spot(s)]) &
        J.Sets(Ee.Runs(ws), xs, J.Top.vars()) & J.Writes(u, y, Nil{}, J.Top.words(s))>>>) -> Done(T.Code(Y.Rest(), nn, vs0, bs), l, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at):
  (+xs, t1) = t
  (+y, t2) = t1
  (+m2, t3) = t2
  (rn, (tk, (co, (wr2, (js2, wt2))))) = t3
  +s0 = Ln.Start(l, two)
  +k2 = olds(two, s0, b, me, md, lt, fl, us, ws, ru, js, ko)
  +ow = own.links(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s, wk)
  +se = {(h17, (K.p2.snd(S.Link.is(u, two, 65, 3), S.Link.is(u, two, G.At.own(), S.Bytes(id)), ow), (q, (K.p2.fst(S.Link.is(u, two, 65, 3), S.Link.is(u, two, G.At.own(), S.Bytes(id)), ow), (start(n, u, s, space.of(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s, wk)), hs))))) : To.Seen(u, two, id, b, Cd.Low8(Space.start(s)))}
  (ws, (u, (m, (xs, (y, (m2, (To.takes(l, two, nn, vs0, v, bs, us, ws, u, xs, y, id, b, me, md, lt, fl, Cd.Low8(Space.start(s)), sm, vw, nz, rw, fi, ba, news(two, s0, b, me, md, lt, fl, ws, fc.of(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s, wk), hd, k2), se, first, run, rn),
    (tk, (cp, (tr, (co, (wr, (wr2, (js, (js2, (wt, (wt2, (run, (wk, (hrp, (hd, (h17, wm))))))))))))))))))))))

def at.if(q: Bool, +y: Rt.Layout, +l: Nat, +u: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, h: {Bool.pick(Maybe<&2, S.Space>, q, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}, f: Gc.And(S.Space.fit(y, u), S.Spaces.fit(rest, y)), go: @_: Ap.Of(rest, l, s) -> @_: S.Spaces.fit(rest, y) -> S.Space.fit(y, s)) -> S.Space.fit(y, s):
  match q:
    case True{}:
      (a, _) = f
      %K.some.inj(S.Space, u, s, h) : S.Space.fit(y, _)
      a
    case False{}:
      (_, r) = f
      go(h)(r)

# the memory of one of the lanes is fit
def fit.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, h: Ap.Of(ss, l, s), f: S.Spaces.fit(ss, y)) -> S.Space.fit(y, s):
  match ss:
    case Nil{}:
      K.none.some(S.Space, S.Space.fit(y, s), s, h)
    case Con{S.Lane{+k, +u}, +rest}:
      at.if(Nat.is_eq(k, l), y, l, u, s, rest, h, f, g => x => fit.of(rest, y, l, s, g, x))

def fit.at(c: S.Cells, +y: Rt.Layout, +l: Nat, +s: S.Space, h: Ap.Of(J.Cells.lanes(c), l, s), f: S.Cells.fine(y, c)) -> S.Space.fit(y, s):
  match c f:
    case S.Cells{_, _, _, +ss} Tuple{a, _}:
      fit.of(ss, y, l, s, h, a)

# the first watched frame is behind the first 960 words
def low(+l: Nat, +c: S.Cells, +s: S.Space, +v: Mm.Buffers, h: J.Stands(l, c, s, v)) -> Gc.Le(960n, Sd.Base(s)):
  (f, (e, _)) = h
  Sd.low.of(s, fit.at(c, Tune.layout(), l, s, e, f))

def counts(c: S.Cells, +m: List<&2, Nt.Wd>, +s: S.Space, h: Ec.Numbers(m, s)) -> Ec.Numbers(S.Cells.mem(S.Cells.with(c, m)), s):
  match c:
    case S.Cells{_, _, _, _}:
      h

# nu: the two words that count are numbers
def entered(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Space.start(s)), 0) == True{} : Bool}, +fi: Ar.Areas.fine(O.Areas(Ln.Halves(two), id)), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +len: {List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
    +ko: L.Has.all(V.Un(Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : Maybe<&2, Me.St>}, +st: J.Stands(l, c, s, u1), +nu: Ec.Numbers(S.Cells.mem(c), s), qu: Quiet(u1, two, top, s, id, b),
    g: Sigma<Xs(), ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => J.Runs(G.Enter(), us, v, ws, u) & E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s) & E.Cpu(ws, top, at) & Ls.Words(E.Words(w), n, u, 0, Fr.Fp(1n, top, False{})) & E.Trees(S.Cells.with(c, m), s, o, fs, w) &
      S.Link.is(u, two, 17, 1) & S.Vars.has(ws, G.Ripe(), 1) & S.Vars.has(ws, G.Ready(), 0) & S.Wrote(S.Cells.mem(c), m, [Gc.Spot{S.Space.watch(s, 0n), 1n}]) & J.Sets(us, ws, E.Enter.vars()) & J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]) & {Nt.Mem.get(m, S.Space.watch(s, 0n)) == w : Nt.Wd}>>>) -> Done(T.Code(Y.Rest(), nn, vs0, bs), l, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at):
  (+ws, g1) = g
  (+u, g2) = g1
  (+m, g3) = g2
  (+run, (+wk, (cp, (_, (tr, (+h17, (+hr, (+hd, (+wr, (+js, (+wt, +wm))))))))))) = g3
  +rw = St.room.run(G.Enter(), us, v, ws, u, run, len)
  +k2 = olds(two, Ln.Start(l, two), b, me, md, lt, fl, us, ws, ru, js, ko)
  +ln = len.of(ws, Ee.Runs(ws), [Ma.Run()], ([L.Known{Ma.Run(), 1}], ({==}, ({==}, {==}))), len.of(us, ws, E.Enter.vars(), js, len))
  topped(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, ws, u, m, sm, vw, nz, hs, fi, ba, ru, len, ko, first, st, run, wk, cp, tr, h17, hr, hd, wr, js, wt, wm, qu(u)(wt), rw,
    Ec.all(n, ms, two, l, id, o, fs, Ee.Runs(ws), u, S.Cells.with(c, m), s, St.room(Ee.Runs(ws), ln), run.stay(ws, G.On(), 1, rw, {==}, on.of(two, Ln.Start(l, two), b, me, md, lt, fl, ws, k2)), run.stay(ws, G.Ripe(), 1, rw, {==}, hr),
      stands(l, c, m, s, u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))], wt, st), counts(c, m, s, Ec.kept(S.Cells.mem(c), m, s, low(l, c, s, u1, st), wr, nu)), works.run(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s, rw, wk)))
