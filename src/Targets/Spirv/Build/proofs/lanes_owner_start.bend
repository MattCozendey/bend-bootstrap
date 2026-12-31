import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/owner_start_text.bend as Y
import ../../Machine/proofs/owner_start.bend as Os
import ../../Machine/proofs/owner_wishes.bend as Ow
import ../../Machine/proofs/early_text.bend as E
import ../../Machine/proofs/owner_asked.bend as Oa
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_epoch.bend as Le
import ./lanes_now.bend as N
import ./lanes_main.bend as Mn
import ./lanes_make_words.bend as Mw
import ./lanes_starts.bend as Lt
import ./lanes_asks.bend as La

# The first lane starts, in each mode, said of the state
# ======================================================
#
# All of Owner.start of ../../Machine/group.bend: ./lanes_starts.bend and ../../Machine/proofs/owner_wishes.bend when no answer for pieces is due, ./lanes_asks.bend when one is.

# plain: no pieces. many: with pieces; pays: a stop pays; little: a stop needs all pages that there are, or more; no: the host refused more; new: it was not asked. asked: ./lanes_asks.bend, cl: the class of the pieces before
type End is Data:
  End.plain{}
  End.many{little: Bool, no: Bool, new: Bool, pays: Bool, live: U32, x: U32}
  End.asked{how: La.How, cl: U32}

# the variables that change, the last one first
def End.sets(e: End) -> V.Facts():
  match e:
    case End.plain{}:
      [V.Fact{G.Allowed(), Ar.Num{0}}]
    case End.many{little, no, _, +pays, +live, +x}:
      Ow.Sets(little, no, pays, live, x)
    case End.asked{how, +cl}:
      La.How.sets(how, cl)

# the words that may change
def Plain.words() -> V.Cells():
  [V.Cell{0n, 34, Ar.Num{0}}, V.Cell{0n, 38, Ar.Num{0}}, V.Cell{1n, G.At.asks(), Ar.Num{0}}, V.Cell{1n, G.At.short(), Ar.Num{0}}]

def Many.words() -> V.Cells():
  [V.Cell{0n, 34, Ar.Num{0}}, V.Cell{0n, 38, Ar.Num{0}}, V.Cell{1n, G.At.asks(), Ar.Num{0}}, V.Cell{1n, G.At.short(), Ar.Num{0}}, V.Cell{1n, G.At.used(), Ar.Num{0}}, V.Cell{1n, U32.inc(G.At.used()), Ar.Num{0}}, V.Cell{1n, G.At.free(), Ar.Num{0}}, V.Cell{1n, G.At.away.now(), Ar.Num{0}}, V.Cell{1n, G.At.need(), Ar.Num{0}}]

def End.words(e: End) -> V.Cells():
  match e:
    case End.plain{}:
      Plain.words()
    case End.many{_, _, _, _, _, _}:
      Many.words()
    case End.asked{_, _}:
      La.Written()

def End.mode(e: End, +m: U32) -> U32:
  match e:
    case End.asked{how, _}:
      La.How.mode(how)
    case End.plain{}:
      m
    case End.many{_, _, _, _, _, _}:
      m

# the word i says how many pages the buffer b has: as before, or as the host said
def Pages.now(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32) -> Data:
  Gc.Alt({Me.Read(cs, 0, i) == Me.Read(bs, 0, i) : Maybe<&2, U32>}, Hp.Ex(U32, p => Gc.And(S.Control.is(bs, 4, p), Gc.And(S.Control.is(cs, i, p), {W.Size(cs, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}))))

# in each mode: no question for a buffer is open, and the lane has the answer when it waited for more memory
def Common(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +md: U32) -> Data:
  Gc.And(S.Link.is(cs, two, G.At.asks(), 0), Gc.And(S.Link.is(cs, two, G.At.mode(), md), Gc.And(Hp.Ex(U32, q => Gc.And(S.Link.is(cs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool})), Gc.And(Pages.now(bs, cs, 34, 1), Pages.now(bs, cs, 38, 2)))))

# what is so of a kind only
def End.says(e: End, +n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32) -> Data:
  match e:
    case End.plain{}:
      Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {U32.is_eq(m, G.Mode.many()) == False{} : Bool})
    case End.many{_, _, _, _, _, _}:
      Gc.And({m == G.Mode.many() : U32}, Gc.And(S.Link.is(cs, two, G.At.used(), t2), Gc.And(S.Link.is(cs, two, U32.inc(G.At.used()), u0), Gc.And(S.Link.is(cs, two, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh))), Hp.Ex(U32, x => S.Link.is(cs, two, G.At.need(), x))))))
    case End.asked{+how, +cl}:
      Gc.And({m == G.Mode.asked() : U32}, Hp.Ex(U32, p => Hp.Ex(U32, ba => Hp.Ex(U32, many => Hp.Ex(U32, le => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(bs, 4, p), Gc.And(S.Link.is(bs, two, G.At.base(), ba), Gc.And(S.Link.is(bs, two, G.At.class(), cl), Gc.And(S.Link.is(bs, two, G.At.many(), many), S.Link.is(bs, two, G.At.less(), le))))),
        Gc.And(La.How.why(how, p, ba, cl, many), Gc.And(La.How.said(how, bs, cs, p, ba, cl, many), La.After(two, bs, cs, how, p, ba, cl, many, le, q))))))))))

def Goal(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32) -> Data:
  Hp.Ex(End, e => Hp.Ex(Nat, k => Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(End.sets(e), Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>},
    Gc.And(Nr.Near(k, Ln.Areas(Ln.Halves(two)), 0, End.words(e), bs, cs), Gc.And(Common(two, bs, cs, End.mode(e, m)), End.says(e, n, vs, two, bs, cs, m, t2, u0, fl, fh)))))))

# m: the mode. cl: the class of the pieces. t2, u0, fl, fh: what the boards gave. w: the lanes of the dispatch
def Facts(+m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> V.Facts():
  [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{0}}, V.Fact{G.Me(), Ar.Num{0}}, V.Fact{G.Mode(), Ar.Num{m}}, V.Fact{G.Piece(), Ar.Num{Pt.Piece.of(cl)}}, V.Fact{G.T2(), Ar.Num{t2}}, V.Fact{G.U0(), Ar.Num{u0}}, V.Fact{G.FL(), Ar.Num{fl}}, V.Fact{G.FH(), Ar.Num{fh}}, V.Fact{G.Vars(), Ar.Num{w}}]

# STATEMENT. A lane that asked for its pieces does not wait for memory of its own (N.Question.now)
def Law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+n: U32 -> @+v: Mm.Buffers -> @+m: U32 -> @+cl: U32 -> @+t2: U32 -> @+u0: U32 -> @+fl: U32 -> @+fh: U32 -> @+w: U32 -> Sw.Small(two) -> L.Room(vs) -> L.Has.all(V.Un(Facts(m, cl, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs) -> S.View.of(bs, 0n, two, v) ->
    S.Link.is(bs, two, G.At.mode(), m) -> S.Link.is(bs, two, G.At.class(), cl) -> Gc.Alt({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool}))) -> N.Asks.now(bs, two) -> Mn.Answered(two, bs) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh)

# Proof
# -----

def yes(+x: Bool, +q: Bool, e: {x == q : Bool}) -> {U32.is_ne(Me.Bit(x), 0) == q : Bool}:
  %e : {U32.is_ne(Me.Bit(x), 0) == _ : Bool}
  T.bit(x)

# the word i of the area r is none of ws: it stays
def keep(+k: Nat, +two: Nat, +ws: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: Nat, +i: U32, +sm: Sw.Small(two), +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), r, i) == True{} : Bool}, +c: {Ar.Buf(Ln.Areas(Ln.Halves(two)), r) == 0 : U32}, +f: {Mw.Free(ws, r, i, Ln.Areas(Ln.Halves(two))) == True{} : Bool}, +h: Nr.Near(k, Ln.Areas(Ln.Halves(two)), 0, ws, bs, cs)) -> {Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, i)) == Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, i)) : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, i)) == Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, i)) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>},
    Nr.kept(k, Ln.Areas(Ln.Halves(two)), 0, ws, bs, cs, Ln.fine(two, sm), 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, i), Mw.misses(ws, r, i, Ln.Areas(Ln.Halves(two)), Ln.fine(two, sm), g, c, f), h))

def link(+k: Nat, +two: Nat, +ws: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +x: U32, +sm: Sw.Small(two), +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, i) == True{} : Bool}, +f: {Mw.Free(ws, 1n, i, Ln.Areas(Ln.Halves(two))) == True{} : Bool}, +h: Nr.Near(k, Ln.Areas(Ln.Halves(two)), 0, ws, bs, cs), +e: S.Link.is(bs, two, i, x)) -> S.Link.is(cs, two, i, x):
  Le.root.back(cs, two, Ln.Halves(two), i, x, Ln.halves(two), (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, i)), Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, i)), Some{x}, keep(k, two, ws, bs, cs, 1n, i, sm, g, {==}, f, h),
    K.p2.fst({Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, i)) == Some{x} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, i) == True{} : Bool}, Le.root(bs, two, Ln.Halves(two), i, x, Ln.halves(two), g, e))), g))

# Up to Y.Last
# ------------

def First.words(b: Bool) -> V.Cells():
  match b:
    case True{}:
      [V.Cell{0n, 34, Ar.Num{0}}, V.Cell{0n, 38, Ar.Num{0}}, V.Cell{1n, G.At.asks(), Ar.Num{0}}, V.Cell{1n, G.At.short(), Ar.Num{0}}, V.Cell{1n, G.At.used(), Ar.Num{0}}, V.Cell{1n, U32.inc(G.At.used()), Ar.Num{0}}, V.Cell{1n, G.At.free(), Ar.Num{0}}, V.Cell{1n, G.At.away.now(), Ar.Num{0}}]
    case False{}:
      Plain.words()

def first.same(q: Bool, l: Bool, b: Bool, +g: Bool, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> On.Same.but(Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Y.Known(q, l, b, g, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), First.words(b)):
  match q l b:
    case True{} True{} True{}:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))))))))
    case True{} True{} False{}:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, Unit{}))))))))))
    case True{} False{} True{}:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))))))))
    case True{} False{} False{}:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, Unit{}))))))))))
    case False{} True{} True{}:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))))))))
    case False{} True{} False{}:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, Unit{}))))))))))
    case False{} False{} True{}:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))))))))
    case False{} False{} False{}:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, Unit{}))))))))))

# what is known after it
def Mid(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, cs) : Maybe<&2, Me.St>}, Gc.And(Nr.One(Ln.Areas(Ln.Halves(two)), 0, First.words(U32.is_eq(m, G.Mode.many())), bs, cs), Gc.And(Lt.Opened(two, bs, cs, m, t2, u0, fl, fh), {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}))))

def mid.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +h4: {Me.Read(bs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +h34: {Me.Read(bs, 0, 34) == Some{al} : Maybe<&2, U32>}, +h38: {Me.Read(bs, 0, 38) == Some{tw} : Maybe<&2, U32>}, +ga: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), +gmany: S.Link.is(bs, two, G.At.many(), many), +gus: S.Link.is(bs, two, G.At.used(), us), +gfu: S.Link.is(bs, two, U32.inc(G.At.used()), fu), +gfr: S.Link.is(bs, two, G.At.free(), fr), +gaw: S.Link.is(bs, two, G.At.away.now(), aw), +gsh: S.Link.is(bs, two, G.At.short(), sh), +tk: Lt.Told(k, bs), +tq: Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1)), x: Nr.Runs(Lt.Front(), Y.Last(), n, Nil{}, vs, Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two)), 0, First.words(U32.is_eq(m, G.Mode.many())), bs)) -> Mid(n, vs, two, bs, m, t2, u0, fl, fh):
  match x:
    case (+cs, (+o, (+run, (+goes, +al1)))):
      +e1 = {Sz.sizes(Lt.Front(), 1, {==})(n)(vs)(bs)(vs)(cs)(run) : {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}}
      +e2 = {Sz.sizes(Lt.Front(), 2, {==})(n)(vs)(bs)(vs)(cs)(run) : {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}}
      +c4 = {Lt.four(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, al), r4), U32.is_eq(m, G.Mode.many()), two, cs, U32.is_ge(many, w), k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, al1) : {Me.Read(cs, 0, 4) == Some{r4} : Maybe<&2, U32>}}
      (cs, (goes, (o, (Lt.opened(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, al), r4), U32.is_eq(m, G.Mode.many()), two, bs, cs, U32.is_ge(many, w), k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, {==}, {==}, h4, h34, h38, Lt.told.on(k, bs, cs, r4, h4, c4, e1, e2, tk), Lt.due.on(U32.is_eq(sh, 2), bs, cs, r4, h4, c4, e1, tq), al1), Sz.sizes(Lt.Front(), 0, {==})(n)(vs)(bs)(vs)(cs)(run)))))

def mid.words(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +k: Y.Ask, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, +ga: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), +an: Mn.Answered(two, bs), xr4: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 4) == Some{x} : Maybe<&2, U32>}>, xal: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 34) == Some{x} : Maybe<&2, U32>}>, xtw: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, 38) == Some{x} : Maybe<&2, U32>}>, xmany: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.many(), x)>, xus: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.used(), x)>, xfu: Sigma<&2, &2, U32, x => S.Link.is(bs, two, U32.inc(G.At.used()), x)>, xfr: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.free(), x)>, xaw: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.away.now(), x)>, xsh: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.short(), x)>) -> Mid(n, vs, two, bs, m, t2, u0, fl, fh):
  match xr4 xal xtw xmany xus xfu xfr xaw xsh:
    case Tuple{+r4, +h4} Tuple{+al, +h34} Tuple{+tw, +h38} Tuple{+many, +gmany} Tuple{+us, +gus} Tuple{+fu, +gfu} Tuple{+fr, +gfr} Tuple{+aw, +gaw} Tuple{+sh, +gsh}:
      +a = {Lt.answered(bs, two, k, sh, ga, gsh, an) : K.P2(Lt.Told(k, bs), Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1)))}
      mid.of(n, vs, two, bs, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, h4, h34, h38, ga, gmany, gus, gfu, gfr, gaw, gsh, K.p2.fst(Lt.Told(k, bs), Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1)), a), K.p2.snd(Lt.Told(k, bs), Gc.Alt({U32.is_eq(sh, 2) == False{} : Bool}, N.Pages.said(bs, 1)), a),
        Nr.runs(Lt.Front(), Y.Last(), n, Nil{}, vs, Y.Facts(m, t2, u0, fl, fh, w), Y.Words(k, r4, al, tw, many, us, fu, fr, aw, sh), Os.Known.now(k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two)), 0, First.words(U32.is_eq(m, G.Mode.many())), bs, r, Ln.fine(two, sm), Lt.sure(vs, bs, two, n, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, ha, Lt.all.bs(vs, bs, two, n, k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, h4, h34, h38, ga, gmany, gus, gfu, gfr, gaw, gsh)), {==}, {==}, first.same(U32.is_eq(sh, 2), U32.is_lt(Y.All(k, r4, al), r4), U32.is_eq(m, G.Mode.many()), U32.is_ge(many, w), k, r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w), Lt.front(k, Ln.Halves(two), r4, al, tw, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, (%Equal.sym(Bool, U32.is_eq(m, G.Mode.asked()), False{}, hm) : L.Yes(Bool.not(_)); {==}))))

def mid.ask(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +an: Mn.Answered(two, bs), +x: U32, +hx: S.Link.is(bs, two, G.At.asks(), x), s: Sigma<&2, &2, Y.Ask, k => {Y.Ask.num(k) == x : U32}>) -> Mid(n, vs, two, bs, m, t2, u0, fl, fh):
  match s:
    case (+k, +e):
      mid.words(n, vs, two, bs, k, m, t2, u0, fl, fh, w, sm, r, ha, hm, (%Equal.sym(U32, Y.Ask.num(k), x, e) : S.Link.is(bs, two, G.At.asks(), _); hx), an, Lt.reg(bs, two, v, 4n, {==}, sm, vw), Lt.reg(bs, two, v, 34n, {==}, sm, vw), Lt.reg(bs, two, v, 38n, {==}, sm, vw), Lt.link(bs, two, v, 55n, {==}, sm, vw), Lt.link(bs, two, v, 80n, {==}, sm, vw), Lt.link(bs, two, v, 81n, {==}, sm, vw), Lt.link(bs, two, v, 106n, {==}, sm, vw), Lt.link(bs, two, v, 84n, {==}, sm, vw), Lt.link(bs, two, v, 89n, {==}, sm, vw))

def mid(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, +vw: S.View.of(bs, 0n, two, v), ak: N.Asks.now(bs, two), +an: Mn.Answered(two, bs)) -> Mid(n, vs, two, bs, m, t2, u0, fl, fh):
  match ak:
    case (+x, (+hx, +l)):
      mid.ask(n, vs, two, bs, v, m, t2, u0, fl, fh, w, sm, r, ha, hm, vw, an, x, hx, Lt.ask.of(x, U32.to_nat(x), Ar.as.nat(x), No.lt.nat(x, 3, l)))

# the answer of the host, in the memory after the last part
def pages(+bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32, +e: {Me.Read(cs, 0, i) == Me.Read(ds, 0, i) : Maybe<&2, U32>}, +e4: {Me.Read(ds, 0, 4) == Me.Read(bs, 0, 4) : Maybe<&2, U32>}, +z: {W.Size(cs, b) == W.Size(ds, b) : Maybe<&2, U32>}, h: N.Page.puts(bs, ds, i, b)) -> Pages.now(bs, cs, i, b):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, i), Me.Read(ds, 0, i), Me.Read(bs, 0, i), e, a)}
    case Inr{(a, (+p, (+c, +d)))}:
      Inr{(p, (Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, 4), Me.Read(ds, 0, 4), Some{p}, Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, 4), Me.Read(bs, 0, 4), e4), c),
        (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, i), Me.Read(ds, 0, i), Some{p}, e, Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, i), Me.Read(ds, 0, 4), Some{p}, a, c)), Equal.trans(Maybe<&2, U32>, W.Size(cs, b), W.Size(ds, b), Some{U32.mul(p, 16384)}, z, d))))}

# Without pieces
# --------------

def plain.end(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, +hx: S.Link.is(bs, two, G.At.mode(), m), +hb: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, +goes: {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, ds) : Maybe<&2, Me.St>}, +o: Nr.One(Ln.Areas(Ln.Halves(two)), 0, Plain.words(), bs, ds), op: Lt.Opened(two, bs, ds, m, t2, u0, fl, fh),
    x: Nr.Runs(Y.Last(), Ma.End(), n, [V.Fact{G.Allowed(), Ar.Num{0}}], vs, Nil{}, Ln.Areas(Ln.Halves(two)), 0, Nil{}, ds)) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh):
  match op x:
    case Tuple{+oa, Tuple{Tuple{+sq, Tuple{+osh, +nsh}}, Tuple{+p34, Tuple{+p38, _}}}} Tuple{+cs, (+o2, (+run, _))}:
      +n1 = {(ds, (First.words(False{}), (({==}, ({==}, ({==}, ({==}, Unit{})))), (o, {==})))) : Nr.Near(1n, Ln.Areas(Ln.Halves(two)), 0, Plain.words(), bs, ds)}
      +n2 = {(cs, (Nil{}, (Unit{}, (o2, {==})))) : Nr.Near(1n, Ln.Areas(Ln.Halves(two)), 0, Nil{}, ds, cs)}
      +c4 = {keep(1n, two, First.words(False{}), bs, ds, 0n, 4, sm, {==}, {==}, {==}, n1) : {Me.Read(ds, 0, 4) == Me.Read(bs, 0, 4) : Maybe<&2, U32>}}
      (End.plain{}, (2n, (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), T.Code(Y.Last(), n, vs, ds), Some{Me.St{L.Puts(V.Un([V.Fact{G.Allowed(), Ar.Num{0}}], Ln.Areas(Ln.Halves(two))), vs), cs}}, goes, run),
        ((ds, (Plain.words(), (({==}, ({==}, ({==}, ({==}, Unit{})))), (o, (cs, (Nil{}, (Unit{}, (o2, {==})))))))),
          ((link(1n, two, Nil{}, ds, cs, G.At.asks(), 0, sm, {==}, {==}, n2, oa), (link(1n, two, Nil{}, ds, cs, G.At.mode(), m, sm, {==}, {==}, n2, link(1n, two, First.words(False{}), bs, ds, G.At.mode(), m, sm, {==}, {==}, n1, hx)), ((sq, (link(1n, two, Nil{}, ds, cs, G.At.short(), sq, sm, {==}, {==}, n2, osh), nsh)), (pages(bs, ds, cs, 34, 1, keep(1n, two, Nil{}, ds, cs, 0n, 34, sm, {==}, {==}, {==}, n2), c4, Sz.sizes(Y.Last(), 1, {==})(n)(vs)(ds)(L.Puts(V.Un([V.Fact{G.Allowed(), Ar.Num{0}}], Ln.Areas(Ln.Halves(two))), vs))(cs)(run), p34), pages(bs, ds, cs, 38, 2, keep(1n, two, Nil{}, ds, cs, 0n, 38, sm, {==}, {==}, {==}, n2), c4, Sz.sizes(Y.Last(), 2, {==})(n)(vs)(ds)(L.Puts(V.Un([V.Fact{G.Allowed(), Ar.Num{0}}], Ln.Areas(Ln.Halves(two))), vs))(cs)(run), p38))))), (hm, hb)))))))

def plain.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), +hm: {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, +hx: S.Link.is(bs, two, G.At.mode(), m), +hb: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, x: Mid(n, vs, two, bs, m, t2, u0, fl, fh)) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh):
  match x:
    case (+ds, (+goes, (+o, (+op, _)))):
      plain.end(n, vs, two, bs, ds, m, t2, u0, fl, fh, w, sm, r, ha, hm, hx, hb, goes, (%hb : Nr.One(Ln.Areas(Ln.Halves(two)), 0, First.words(_), bs, ds); o), op,
        Nr.runs(Y.Last(), Ma.End(), n, [V.Fact{G.Allowed(), Ar.Num{0}}], vs, Y.Facts(m, t2, u0, fl, fh, w), Nil{}, Nil{}, Ln.Areas(Ln.Halves(two)), 0, Nil{}, ds, r, Ln.fine(two, sm), (ha, ({==}, (V.known(Y.Facts(m, t2, u0, fl, fh, w), vs, G.Base(), Ar.Num{0}, Ln.Areas(Ln.Halves(two)), ha, {==}), Unit{}))), {==}, {==}, Unit{}, T.go.if(False{}, Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), G.Wishes(), Ma.Let(G.Allowed(), G.K(0), Ma.End()), Ma.End(), Nil{}, Y.Facts(m, t2, u0, fl, fh, w), Nil{}, Ln.Areas(Ln.Halves(two)), Ar.Num{Me.Bit(U32.is_eq(m, G.Mode.many()))}, R.State{[V.Fact{G.Allowed(), Ar.Num{0}}], Nil{}}, R.State{[V.Fact{G.Allowed(), Ar.Num{0}}], Nil{}}, {==}, yes(U32.is_eq(m, G.Mode.many()), False{}, hb), {==}, {==})))

# With pieces
# -----------

def Many.last() -> V.Cells():
  [V.Cell{1n, G.At.need(), Ar.Num{0}}, V.Cell{1n, G.At.short(), Ar.Num{0}}]

# the lane may ask the host for more from now on
def short.no(little: Bool, no: Bool, new: Bool, +x: U32, e: {U32.is_eq(x, 2) == False{} : Bool}) -> {U32.is_eq(Ow.Short(little, no, new, x), 2) == False{} : Bool}:
  match little no new:
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      e
    case True{} True{} True{}:
      e
    case True{} True{} False{}:
      e
    case False{} True{} True{}:
      e
    case False{} True{} False{}:
      e
    case False{} False{} True{}:
      e
    case False{} False{} False{}:
      e

def many.end(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ca: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +hx: S.Link.is(bs, two, G.At.mode(), G.Mode.many()), +goes: {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, ds) : Maybe<&2, Me.St>}, +o: Nr.One(Ln.Areas(Ln.Halves(two)), 0, First.words(True{}), bs, ds), +oa: S.Link.is(ds, two, G.At.asks(), 0), +p34: N.Page.puts(bs, ds, 34, 1), +p38: N.Page.puts(bs, ds, 38, 2), +ou: S.Link.is(ds, two, G.At.used(), t2), +ou2: S.Link.is(ds, two, U32.inc(G.At.used()), u0), +ofr: S.Link.is(ds, two, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh))), +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +base: U32, +many: U32, +used: U32, +used2: U32, +full: U32, +live: U32, +cl: U32, +less: U32, +ep: U32, +ground: U32, +hole: U32, +need: U32, +short: U32, +nsh: {U32.is_eq(short, 2) == False{} : Bool},
    x: Nr.Runs(Y.Last(), Ma.End(), n, Ow.Sets(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), Ow.Pays(Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl), many, used2, full, live, Ow.Most(w, less, ep)), live, Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl)), vs, R.State.ps(Ow.After(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), U32.is_eq(short, 0), Ow.Pays(Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl), many, used2, full, live, Ow.Most(w, less, ep)), Ln.Halves(two), top, hp, end, start, lim, all, base, many, used, used2, full, live, cl, less, ep, ground, hole, need, short, Pt.Piece.of(ca), w)), Ln.Areas(Ln.Halves(two)), 0, Many.last(), ds)) -> Goal(n, vs, two, bs, G.Mode.many(), t2, u0, fl, fh):
  match x:
    case (+cs, (+o2, (+run, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (+wn, (+wsh, _))))))))))))))))))))))):
      +n1 = {(ds, (First.words(True{}), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), (o, {==})))) : Nr.Near(1n, Ln.Areas(Ln.Halves(two)), 0, First.words(True{}), bs, ds)}
      +n2 = {(cs, (Many.last(), (({==}, ({==}, Unit{})), (o2, {==})))) : Nr.Near(1n, Ln.Areas(Ln.Halves(two)), 0, Many.last(), ds, cs)}
      +c4 = {keep(1n, two, First.words(True{}), bs, ds, 0n, 4, sm, {==}, {==}, {==}, n1) : {Me.Read(ds, 0, 4) == Me.Read(bs, 0, 4) : Maybe<&2, U32>}}
      (End.many{U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), U32.is_eq(short, 0), Ow.Pays(Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl), many, used2, full, live, Ow.Most(w, less, ep)), live, Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl)}, (2n, (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), T.Code(Y.Last(), n, vs, ds), Some{Me.St{L.Puts(V.Un(Ow.Sets(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), Ow.Pays(Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl), many, used2, full, live, Ow.Most(w, less, ep)), live, Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl)), Ln.Areas(Ln.Halves(two))), vs), cs}}, goes, run),
        ((ds, (First.words(True{}), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), (o, (cs, (Many.last(), (({==}, ({==}, Unit{})), (o2, {==})))))))),
          ((link(1n, two, Many.last(), ds, cs, G.At.asks(), 0, sm, {==}, {==}, n2, oa), (link(1n, two, Many.last(), ds, cs, G.At.mode(), G.Mode.many(), sm, {==}, {==}, n2, link(1n, two, First.words(True{}), bs, ds, G.At.mode(), G.Mode.many(), sm, {==}, {==}, n1, hx)), ((Ow.Short(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), U32.is_eq(short, 0), short), (Le.root.back(cs, two, Ln.Halves(two), G.At.short(), Ow.Short(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), U32.is_eq(short, 0), short), Ln.halves(two), wsh), short.no(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), U32.is_eq(short, 0), short, nsh))), (pages(bs, ds, cs, 34, 1, keep(1n, two, Many.last(), ds, cs, 0n, 34, sm, {==}, {==}, {==}, n2), c4, Sz.sizes(Y.Last(), 1, {==})(n)(vs)(ds)(L.Puts(V.Un(Ow.Sets(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), Ow.Pays(Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl), many, used2, full, live, Ow.Most(w, less, ep)), live, Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl)), Ln.Areas(Ln.Halves(two))), vs))(cs)(run), p34), pages(bs, ds, cs, 38, 2, keep(1n, two, Many.last(), ds, cs, 0n, 38, sm, {==}, {==}, {==}, n2), c4, Sz.sizes(Y.Last(), 2, {==})(n)(vs)(ds)(L.Puts(V.Un(Ow.Sets(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), Ow.Pays(Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl), many, used2, full, live, Ow.Most(w, less, ep)), live, Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl)), Ln.Areas(Ln.Halves(two))), vs))(cs)(run), p38))))),
            ({==}, (link(1n, two, Many.last(), ds, cs, G.At.used(), t2, sm, {==}, {==}, n2, ou), (link(1n, two, Many.last(), ds, cs, U32.inc(G.At.used()), u0, sm, {==}, {==}, n2, ou2), (link(1n, two, Many.last(), ds, cs, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh)), sm, {==}, {==}, n2, ofr), (E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), Le.root.back(cs, two, Ln.Halves(two), G.At.need(), E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), Ln.halves(two), wn))))))))))))

def many.words(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ca: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +hf: L.Has.all(V.Un(Ow.Facts(Pt.Piece.of(ca), w), Ln.Areas(Ln.Halves(two))), vs), +hx: S.Link.is(bs, two, G.At.mode(), G.Mode.many()), +goes: {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, ds) : Maybe<&2, Me.St>}, +o: Nr.One(Ln.Areas(Ln.Halves(two)), 0, First.words(True{}), bs, ds), +op: Lt.Opened(two, bs, ds, G.Mode.many(), t2, u0, fl, fh), +short: U32, +y18: S.Link.is(ds, two, G.At.short(), short), +nsh: {U32.is_eq(short, 2) == False{} : Bool}, z0: Sigma<&2, &2, U32, x => {Me.Read(ds, 0, 24) == Some{x} : Maybe<&2, U32>}>, z1: Sigma<&2, &2, U32, x => {Me.Read(ds, 0, 16) == Some{x} : Maybe<&2, U32>}>, z2: Sigma<&2, &2, U32, x => {Me.Read(ds, 0, 18) == Some{x} : Maybe<&2, U32>}>, z3: Sigma<&2, &2, U32, x => {Me.Read(ds, 0, G.Reg.start()) == Some{x} : Maybe<&2, U32>}>, z4: Sigma<&2, &2, U32, x => {Me.Read(ds, 0, G.Reg.lim()) == Some{x} : Maybe<&2, U32>}>, z5: Sigma<&2, &2, U32, x => {Me.Read(ds, 0, 34) == Some{x} : Maybe<&2, U32>}>, z6: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.base(), x)>, z7: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.many(), x)>, z8: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.used(), x)>, z9: Sigma<&2, &2, U32, x => S.Link.is(ds, two, U32.inc(G.At.used()), x)>, z10: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.full(), x)>, z11: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.live(), x)>, z12: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.class(), x)>, z13: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.less(), x)>, z14: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.epoch(), x)>, z15: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.ground(), x)>, z16: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.hole(), x)>, z17: Sigma<&2, &2, U32, x => S.Link.is(ds, two, G.At.need(), x)>) -> Goal(n, vs, two, bs, G.Mode.many(), t2, u0, fl, fh):
  match op z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17:
    case Tuple{+oa, Tuple{_, Tuple{+p34, Tuple{+p38, Inr{(+ou, (+ou2, +ofr))}}}}} Tuple{+top, +y0} Tuple{+hp, +y1} Tuple{+end, +y2} Tuple{+start, +y3} Tuple{+lim, +y4} Tuple{+all, +y5} Tuple{+base, +y6} Tuple{+many, +y7} Tuple{+used, +y8} Tuple{+used2, +y9} Tuple{+full, +y10} Tuple{+live, +y11} Tuple{+cl, +y12} Tuple{+less, +y13} Tuple{+ep, +y14} Tuple{+ground, +y15} Tuple{+hole, +y16} Tuple{+need, +y17}:
      many.end(n, vs, two, bs, ds, ca, t2, u0, fl, fh, w, sm, hx, goes, o, oa, p34, p38, ou, ou2, ofr, top, hp, end, start, lim, all, base, many, used, used2, full, live, cl, less, ep, ground, hole, need, short, nsh,
        Nr.runs(Y.Last(), Ma.End(), n, Ow.Sets(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), Ow.Pays(Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl), many, used2, full, live, Ow.Most(w, less, ep)), live, Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl)), vs, Ow.Facts(Pt.Piece.of(ca), w), Ow.Words(top, hp, end, start, lim, all, base, many, used, used2, full, live, cl, less, ep, ground, hole, need, short), R.State.ps(Ow.After(U32.is_ge(E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca)), all), U32.is_eq(short, 3), U32.is_eq(short, 0), Ow.Pays(Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl), many, used2, full, live, Ow.Most(w, less, ep)), Ln.Halves(two), top, hp, end, start, lim, all, base, many, used, used2, full, live, cl, less, ep, ground, hole, need, short, Pt.Piece.of(ca), w)), Ln.Areas(Ln.Halves(two)), 0, Many.last(), ds, r, Ln.fine(two, sm), (hf, ({==}, (V.known(Ow.Facts(Pt.Piece.of(ca), w), vs, G.Base(), Ar.Num{0}, Ln.Areas(Ln.Halves(two)), hf, {==}), ((y0, {==}), ((y1, {==}), ((y2, {==}), ((y3, {==}), ((y4, {==}), ((y5, {==}), (Le.root(ds, two, Ln.Halves(two), G.At.base(), base, Ln.halves(two), {==}, y6), (Le.root(ds, two, Ln.Halves(two), G.At.many(), many, Ln.halves(two), {==}, y7), (Le.root(ds, two, Ln.Halves(two), G.At.used(), used, Ln.halves(two), {==}, y8), (Le.root(ds, two, Ln.Halves(two), U32.inc(G.At.used()), used2, Ln.halves(two), {==}, y9), (Le.root(ds, two, Ln.Halves(two), G.At.full(), full, Ln.halves(two), {==}, y10), (Le.root(ds, two, Ln.Halves(two), G.At.live(), live, Ln.halves(two), {==}, y11), (Le.root(ds, two, Ln.Halves(two), G.At.class(), cl, Ln.halves(two), {==}, y12), (Le.root(ds, two, Ln.Halves(two), G.At.less(), less, Ln.halves(two), {==}, y13), (Le.root(ds, two, Ln.Halves(two), G.At.epoch(), ep, Ln.halves(two), {==}, y14), (Le.root(ds, two, Ln.Halves(two), G.At.ground(), ground, Ln.halves(two), {==}, y15), (Le.root(ds, two, Ln.Halves(two), G.At.hole(), hole, Ln.halves(two), {==}, y16), (Le.root(ds, two, Ln.Halves(two), G.At.need(), need, Ln.halves(two), {==}, y17), (Le.root(ds, two, Ln.Halves(two), G.At.short(), short, Ln.halves(two), {==}, y18), Unit{})))))))))))))))))))))), {==}, {==}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))))))))))))))))), Ow.last(Ln.Halves(two), top, hp, end, start, lim, all, base, many, used, used2, full, live, cl, less, ep, ground, hole, need, short, Pt.Piece.of(ca), w)))
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inl{e}}}}} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _:
      K.ft(Goal(n, vs, two, bs, G.Mode.many(), t2, u0, fl, fh), e)

def many.view(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ca: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +hf: L.Has.all(V.Un(Ow.Facts(Pt.Piece.of(ca), w), Ln.Areas(Ln.Halves(two))), vs), +hx: S.Link.is(bs, two, G.At.mode(), G.Mode.many()), +goes: {Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, ds) : Maybe<&2, Me.St>}, +o: Nr.One(Ln.Areas(Ln.Halves(two)), 0, First.words(True{}), bs, ds), +op: Lt.Opened(two, bs, ds, G.Mode.many(), t2, u0, fl, fh), s: Hp.Ex(U32, q => Gc.And(S.Link.is(ds, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool})), v1: Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, 0n, two, u)>) -> Goal(n, vs, two, bs, G.Mode.many(), t2, u0, fl, fh):
  match s v1:
    case Tuple{+short, (+y18, +nsh)} Tuple{+u, +uw}:
      many.words(n, vs, two, bs, ds, ca, t2, u0, fl, fh, w, sm, r, hf, hx, goes, o, op, short, y18, nsh, Lt.reg(ds, two, u, 24n, {==}, sm, uw), Lt.reg(ds, two, u, 16n, {==}, sm, uw), Lt.reg(ds, two, u, 18n, {==}, sm, uw), Lt.reg(ds, two, u, U32.to_nat(G.Reg.start()), {==}, sm, uw), Lt.reg(ds, two, u, U32.to_nat(G.Reg.lim()), {==}, sm, uw), Lt.reg(ds, two, u, 34n, {==}, sm, uw), Lt.link(ds, two, u, 54n, {==}, sm, uw), Lt.link(ds, two, u, 55n, {==}, sm, uw), Lt.link(ds, two, u, 80n, {==}, sm, uw), Lt.link(ds, two, u, 81n, {==}, sm, uw), Lt.link(ds, two, u, 87n, {==}, sm, uw), Lt.link(ds, two, u, 126n, {==}, sm, uw), Lt.link(ds, two, u, 100n, {==}, sm, uw), Lt.link(ds, two, u, 57n, {==}, sm, uw), Lt.link(ds, two, u, 47n, {==}, sm, uw), Lt.link(ds, two, u, 124n, {==}, sm, uw), Lt.link(ds, two, u, 125n, {==}, sm, uw), Lt.link(ds, two, u, 101n, {==}, sm, uw))

def shorts(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, op: Lt.Opened(two, bs, cs, m, t2, u0, fl, fh)) -> Hp.Ex(U32, q => Gc.And(S.Link.is(cs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool})):
  match op:
    case (_, (s, _)):
      s

def many.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +ca: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +sm: Sw.Small(two), +r: L.Room(vs), +hf: L.Has.all(V.Un(Ow.Facts(Pt.Piece.of(ca), w), Ln.Areas(Ln.Halves(two))), vs), +hx: S.Link.is(bs, two, G.At.mode(), G.Mode.many()), +vw: S.View.of(bs, 0n, two, v), x: Mid(n, vs, two, bs, G.Mode.many(), t2, u0, fl, fh)) -> Goal(n, vs, two, bs, G.Mode.many(), t2, u0, fl, fh):
  match x:
    case (+ds, (+goes, (+o, (+op, +z)))):
      many.view(n, vs, two, bs, ds, ca, t2, u0, fl, fh, w, sm, r, hf, hx, goes, o, op, shorts(two, bs, ds, G.Mode.many(), t2, u0, fl, fh, op), Sw.view.move(0n, two, v, bs, ds, sm, vw, z))

# After it asked for pieces
# -------------------------

def pages.one(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32, +p: U32, +h4: S.Control.is(bs, 4, p), h: La.Pages.are(cs, i, b, p)) -> Pages.now(bs, cs, i, b):
  match h:
    case (a, z):
      Inr{(p, (h4, (a, z)))}

def pages.or(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32, +p: U32, +h4: S.Control.is(bs, 4, p), h: Gc.Alt({Me.Read(cs, 0, i) == Me.Read(bs, 0, i) : Maybe<&2, U32>}, La.Pages.are(cs, i, b, p))) -> Pages.now(bs, cs, i, b):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{x}:
      pages.one(bs, cs, i, b, p, h4, x)

def common.of(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +how: La.How, +p: U32, +ba: U32, +cl: U32, +many: U32, +le: U32, +q: U32, +h4: S.Control.is(bs, 4, p), +hq: {U32.is_eq(q, 2) == False{} : Bool}, h: La.After(two, bs, cs, how, p, ba, cl, many, le, q)) -> Common(two, bs, cs, La.How.mode(how)):
  match h:
    case (a, (m, (_, (_, (_, (_, (s, (x, y)))))))):
      (a, (m, ((q, (s, hq)), (pages.one(bs, cs, 34, 1, p, h4, x), pages.or(bs, cs, 38, 2, p, h4, y)))))

def asked.end(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +ba: U32, +cl: U32, +many: U32, +le: U32, +q: U32, +hq: {U32.is_eq(q, 2) == False{} : Bool}, +gb: S.Link.is(bs, two, G.At.base(), ba), +gc: S.Link.is(bs, two, G.At.class(), cl), +gn: S.Link.is(bs, two, G.At.many(), many), +gl: S.Link.is(bs, two, G.At.less(), le), x: La.Goal(n, vs, two, bs, ba, cl, many, le, q)) -> Goal(n, vs, two, bs, G.Mode.asked(), t2, u0, fl, fh):
  match x:
    case (+p, (+h4, (+cs, ((+how, (run, (why, (said, +af)))), near)))):
      (End.asked{how, cl}, (1n, (cs, (run, (near, (common.of(two, bs, cs, how, p, ba, cl, many, le, q, h4, hq, af), ({==}, (p, (ba, (many, (le, (q, ((h4, (gb, (gc, (gn, gl)))), (why, (said, af)))))))))))))))

def asked.words(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Oa.Facts(Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs), +vw: S.View.of(bs, 0n, two, v), +hx: S.Link.is(bs, two, G.At.mode(), G.Mode.asked()), +gc: S.Link.is(bs, two, G.At.class(), cl), +ak: N.Asks.now(bs, two), +an: Mn.Answered(two, bs), s: Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool})), xb: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.base(), x)>, xn: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.many(), x)>, xl: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.less(), x)>) -> Goal(n, vs, two, bs, G.Mode.asked(), t2, u0, fl, fh):
  match s xb xn xl:
    case Tuple{+q, (+gq, +hq)} Tuple{+ba, +gb} Tuple{+many, +gn} Tuple{+le, +gl}:
      asked.end(n, vs, two, bs, t2, u0, fl, fh, ba, cl, many, le, q, hq, gb, gc, gn, gl, La.asks()(vs)(bs)(two)(n)(v)(ba)(cl)(many)(le)(q)(sm)(r)(ha)(vw)(hx)(gb)(gc)(gn)(gl)(gq)(hq)(ak)(an))

# Each mode
# ---------

def Premises(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> Data:
  Gc.And(Sw.Small(two), Gc.And(L.Room(vs), Gc.And(L.Has.all(V.Un(Facts(m, cl, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs), Gc.And(S.View.of(bs, 0n, two, v), Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.class(), cl), Gc.And(Gc.Alt({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool}))), Gc.And(N.Asks.now(bs, two), Mn.Answered(two, bs)))))))))

def by.many(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, h: Premises(n, vs, two, bs, v, G.Mode.many(), cl, t2, u0, fl, fh, w)) -> Goal(n, vs, two, bs, G.Mode.many(), t2, u0, fl, fh):
  match h:
    case (+sm, (+r, ((+f0, (+f1, (+f2, (+f3, (+f4, (+f5, (+f6, (+f7, (+f8, (+f9, _)))))))))), (+vw, (+hx, (_, (_, (+ak, +an)))))))):
      many.of(n, vs, two, bs, v, cl, t2, u0, fl, fh, w, sm, r, (f0, (f1, (f2, (f3, (f4, (f9, Unit{})))))), hx, vw, mid(n, vs, two, bs, v, G.Mode.many(), t2, u0, fl, fh, w, sm, r, (f0, (f1, (f3, (f5, (f6, (f7, (f8, (f9, Unit{})))))))), {==}, vw, ak, an))

def by.asked(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, h: Premises(n, vs, two, bs, v, G.Mode.asked(), cl, t2, u0, fl, fh, w)) -> Goal(n, vs, two, bs, G.Mode.asked(), t2, u0, fl, fh):
  match h:
    case (_, (_, (_, (_, (_, (_, (Inl{e}, _))))))):
      K.ft(Goal(n, vs, two, bs, G.Mode.asked(), t2, u0, fl, fh), e)
    case (+sm, (+r, ((+f0, (+f1, (_, (+f3, (+f4, _))))), (+vw, (+hx, (+gc, (Inr{s}, (+ak, +an)))))))):
      asked.words(n, vs, two, bs, v, cl, t2, u0, fl, fh, sm, r, (f0, (f1, (f3, (f4, Unit{})))), vw, hx, gc, ak, an, s, Lt.link(bs, two, v, 54n, {==}, sm, vw), Lt.link(bs, two, v, 55n, {==}, sm, vw), Lt.link(bs, two, v, 57n, {==}, sm, vw))

def by.plain(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +hm: {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, +hb: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, h: Premises(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w)) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh):
  match h:
    case (+sm, (+r, ((+f0, (+f1, (_, (+f3, (_, (+f5, (+f6, (+f7, (+f8, (+f9, _)))))))))), (+vw, (+hx, (_, (_, (+ak, +an)))))))):
      +hf = {(f0, (f1, (f3, (f5, (f6, (f7, (f8, (f9, Unit{})))))))) : L.Has.all(V.Un(Y.Facts(m, t2, u0, fl, fh, w), Ln.Areas(Ln.Halves(two))), vs)}
      plain.of(n, vs, two, bs, m, t2, u0, fl, fh, w, sm, r, hf, hm, hx, hb, mid(n, vs, two, bs, v, m, t2, u0, fl, fh, w, sm, r, hf, hm, vw, ak, an))

def by(a: Bool, b: Bool, +n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +ea: {U32.is_eq(m, G.Mode.asked()) == a : Bool}, +eb: {U32.is_eq(m, G.Mode.many()) == b : Bool}, +h: Premises(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w)) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh):
  match a b:
    case True{} True{}:
      +e = {No.eq.of(m, G.Mode.asked(), ea) : {m == G.Mode.asked() : U32}}
      %Equal.sym(U32, m, G.Mode.asked(), e) : Goal(n, vs, two, bs, _, t2, u0, fl, fh)
      by.asked(n, vs, two, bs, v, cl, t2, u0, fl, fh, w, (%e : Premises(n, vs, two, bs, v, _, cl, t2, u0, fl, fh, w); h))
    case True{} False{}:
      +e = {No.eq.of(m, G.Mode.asked(), ea) : {m == G.Mode.asked() : U32}}
      %Equal.sym(U32, m, G.Mode.asked(), e) : Goal(n, vs, two, bs, _, t2, u0, fl, fh)
      by.asked(n, vs, two, bs, v, cl, t2, u0, fl, fh, w, (%e : Premises(n, vs, two, bs, v, _, cl, t2, u0, fl, fh, w); h))
    case False{} True{}:
      +e = {No.eq.of(m, G.Mode.many(), eb) : {m == G.Mode.many() : U32}}
      %Equal.sym(U32, m, G.Mode.many(), e) : Goal(n, vs, two, bs, _, t2, u0, fl, fh)
      by.many(n, vs, two, bs, v, cl, t2, u0, fl, fh, w, (%e : Premises(n, vs, two, bs, v, _, cl, t2, u0, fl, fh, w); h))
    case False{} False{}:
      by.plain(n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, ea, eb, h)

def starts() -> Law():
  +vs => +bs => +two => +n => +v => +m => +cl => +t2 => +u0 => +fl => +fh => +w => +sm => +r => +ha => +vw => +hx => +gc => +sq => +ak => +an =>
    by(U32.is_eq(m, G.Mode.asked()), U32.is_eq(m, G.Mode.many()), n, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, {==}, {==}, (sm, (r, (ha, (vw, (hx, (gc, (sq, (ak, an)))))))))
