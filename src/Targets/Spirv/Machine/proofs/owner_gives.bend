import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./writes.bend as Wr
import ./assign.bend as As
import ./board_text.bend as Bt
import ./lets.bend as L
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./marks.bend as M
import ./areas_then.bend as T
import ./slot_view.bend as Sw
import ./places.bend as P
import ./gives.bend as Gi
import ./takes.bend as Tk
import ./takes_text.bend as X
import ./takes_run.bend as Tr
import ./rooms.bend as Ro
import ./spares.bend as Sp
import ./work_start_text.bend as Ws
import ./work_start.bend as Wp
import ./still.bend as Si
import ./floats/common.bend as Fl
import ./operand.bend as O
import ../../../../Shared/proofs/numop.bend as No

# The first lane at its place gives its offers away
# =================================================
#
# Work.start of ../group.bend for the first lane, when it did not park its place. It takes no offer. When its own board says that somebody may take one of its offers, it marks as many as the board gives (./takes_text.bend); else it does nothing.
# That a variable stays is a function there, and a function is used once. So here it is a law on a list of variables (keep), which one can use for any list.

# the lane has read the board: xs is what the lanes show. f: how many entries are offered. w: the word that the lane shows itself
def Reads(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32) -> Data:
  Gc.And(Gc.And(As.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), Gc.And(As.Yes(Nat.is_le(As.Open(Gr.Nth(0n, xs)), 4n)), {As.Free(Gr.Nth(0n, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(0n, xs)), 0n)) == False{} : Bool})),
    Gc.And(Bt.Board.read(vs, xs), Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w))))

# whether the word w of its board says that it has offers, and is of the epoch e
def Counts(+w: U32, +e: U32) -> Bool:
  U32.is_ne(U32.and(O.Right(w, 2n), 7), 0) && U32.is_eq(O.Right(w, 16n), U32.and(e, 65535))

# or its own board says nothing, or does not count: it is an old one
def Quiet(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: U32) -> Data:
  Gc.And(Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w), Gc.Alt({U32.and(w, 29) == 0 : U32}, {Counts(w, e) == False{} : Bool}))

def Board(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32) -> Data:
  Gc.Alt(Quiet(bs, two, b, e, w), Reads(vs, bs, two, b, e, xs, f, w))

# the lane is the first one, at its place
def Place(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +f: Nat) -> Data:
  Gc.And(Bt.Knows(vs, bs, two, 0n, b, e), Gc.And(Bt.Vars.has(vs, G.Aside(), 0), Bt.Vars.has(vs, G.Fc(), Gr.U(f))))

# it marked g entries, from the number f on
def Gave(+g: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +f: Nat, +ws: List<&2, U32>, +cs: Mm.Buffers) -> Data:
  Gc.And({T.Code(G.Work.start(), 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, Gc.And({Bt.Marked(g, f, bs, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, Gc.And(Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, g))), L.Room(ws))))

# Without a word on its board
# ---------------------------

def Own(+two: Nat, +b: Bool) -> L.Sets():
  [L.Known{G.Me(), 0}, L.Known{G.Base(), 0}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}]

def own(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, k: Bt.Knows(vs, bs, two, 0n, b, e)) -> K.P2(L.Room(vs), L.Has.all(Own(two, b), vs)):
  match k:
    case (r, (m, (s, (l, (t, (c, _)))))):
      (r, (m, (s, (l, (t, (c, Unit{}))))))

def Nums() -> List<&2, U32>:
  [G.Me(), G.Base(), G.Rel(), Ma.Two(), G.Bank()]

# the word of its own board, as the shader reads it
def num(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: U32, +k: Bt.Knows(vs, bs, two, 0n, b, e), +h: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w)) -> {V.Num(G.Board(G.V(G.Me()), G.K(0)), 0, vs, bs) == Some{w} : Maybe<&2, U32>}:
  +us = Own(two, b)
  +o = {own(vs, bs, two, b, e, k) : K.P2(L.Room(vs), L.Has.all(Own(two, b), vs))}
  %L.selfs(us, vs, K.p2.snd(L.Room(vs), L.Has.all(Own(two, b), vs), o)) : {V.Num(G.Board(G.V(G.Me()), G.K(0)), 0, _, bs) == Some{w} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, V.Num(G.Board(G.V(G.Me()), G.K(0)), 0, L.Puts(us, vs), bs), Gi.Own.word(bs, 0n, two, b), Some{w}, L.ev(M.X(G.Board(G.V(G.Me()), G.K(0))), 0, us, vs, bs, K.p2.fst(L.Room(vs), L.Has.all(Own(two, b), vs), o), {==}), Tk.words(vs, bs, 0n, two, b, {==}, w, h))

# Work.start after its first part, for a lane that does its own work
def second(+vs: List<&2, U32>, +bs: Mm.Buffers, +hm: Bt.Vars.has(vs, G.Me(), 0), +hs: Bt.Vars.has(vs, G.Aside(), 0)) -> {T.Code(Ws.Second(), 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  Wp.lent(False{}, 0, vs, bs, 0, 0, hm, hs, {==})

def zero(+f: Nat) -> {Nat.add(f, 0n) == f : Nat}:
  K.add.zero(f)

def none(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +f: Nat, +w: U32, +p: Place(vs, bs, two, b, e, f), +hw: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w), +z: {U32.and(w, 29) == 0 : U32}) -> Gave(0n, vs, bs, two, f, vs, bs):
  match p:
    case (+k, (+ap, +fc)):
      +o = {own(vs, bs, two, b, e, k) : K.P2(L.Room(vs), L.Has.all(Own(two, b), vs))}
      (Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), 0, vs, bs), T.Code(Ws.Second(), 0, vs, bs), Some{Me.St{vs, bs}}, Wp.skips()(vs)(bs)(0)(w)(num(vs, bs, two, b, e, w, k, hw))(z),
          second(vs, bs, L.got(Own(two, b), vs, G.Me(), 0, K.p2.fst(L.Room(vs), L.Has.all(Own(two, b), vs), o), {==}, K.p2.snd(L.Room(vs), L.Has.all(Own(two, b), vs), o), {==}), ap)),
        ({==}, ((%Equal.sym(Nat, Nat.add(f, 0n), f, zero(f)) : Bt.Vars.has(vs, G.Fc(), Gr.U(_)); fc), K.p2.fst(L.Room(vs), L.Has.all(Own(two, b), vs), o))))

# An old board
# ------------

# the parts of a code
def Said(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.set{_, e, _}:
      e
    case Sh.Code.if{t, _, _, _}:
      t
    case _:
      Sh.Exp.k{0}

def Yes.code(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case d:
      d

def Next(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.set{_, _, d}:
      d
    case Sh.Code.if{_, _, _, d}:
      d
    case d:
      d

# what the first part does when its board has a word: how many offers that is, whether they count, and whether there is one for the lane
def Part() -> Sh.Code:
  G.Group.slice(Wp.Rest(X.First()))

# the offers that it gives, and then those that it takes
def Gives() -> Sh.Code:
  Yes.code(Part())

def Takes() -> Sh.Code:
  Next(Part())

def part.is() -> {Part() == Sh.Code.if{Sh.Exp.k{1}, Gives(), Ma.End(), Takes()} : Sh.Code}:
  {==}

def gives.is() -> {Gives() == Sh.Code.set{G.T2(), Said(Gives()), Next(Gives())} : Sh.Code}:
  {==}

def next.is() -> {Next(Gives()) == Sh.Code.if{Said(Next(Gives())), Yes.code(Next(Gives())), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

def takes.is() -> {Takes() == Sh.Code.if{Said(Takes()), Yes.code(Takes()), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

def Runs(+c: Sh.Code, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(c, 0, 0, 0, vs, bs)

def run.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, 0, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {Runs(Sh.Code.set{i, e, d}, vs, bs) == Runs(d, Me.With(U32, vs, i, 0, x), bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, bs), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, y => Runs(d, Me.With(U32, vs, i, 0, y), bs)) == Runs(d, Me.With(U32, vs, i, 0, x), bs) : Maybe<&2, Me.St>}
  {==}

def run.no(+t: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, h: {Me.Exp.eval(t, 0, vs, bs) == Some{x} : Maybe<&2, U32>}, e: {U32.is_ne(x, 0) == False{} : Bool}) -> {Runs(Sh.Code.if{t, a, Ma.End(), d}, vs, bs) == Runs(d, vs, bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, vs, bs), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Runs(a, vs, bs), Some{Me.St{vs, bs}}), ws => cs => Runs(d, ws, cs))) == Runs(d, vs, bs) : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(x, 0), False{}, e) : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Runs(a, vs, bs), Some{Me.St{vs, bs}}), ws => cs => Runs(d, ws, cs)) == Runs(d, vs, bs) : Maybe<&2, Me.St>}
  {==}

def run.seq(+a: Sh.Code, +d: Sh.Code, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, h: {Runs(a, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}) -> {Runs(Sh.Code.if{Sh.Exp.k{1}, a, Ma.End(), d}, vs, bs) == Runs(d, ws, bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, Me.St>, Runs(a, vs, bs), Some{Me.St{ws, bs}}, h) : {Me.St.then(_, us => cs => Runs(d, us, cs)) == Runs(d, ws, bs) : Maybe<&2, Me.St>}
  {==}

def Open.word(+w: U32) -> U32:
  U32.and(O.Right(w, 2n), 7)

def With(+vs: List<&2, U32>, +w: U32) -> List<&2, U32>:
  L.Puts([L.Known{G.T2(), Open.word(w)}], vs)

# what stays
def with.keep(+ks: L.Sets(), +vs: List<&2, U32>, +w: U32, +r: L.Room(vs), +h: L.Has.all(ks, vs), +n: L.Sets.not(ks, [G.T2()])) -> L.Has.all(ks, With(vs, w)):
  L.keep(ks, [L.Known{G.T2(), Open.word(w)}], [G.T2()], vs, r, {==}, {==}, h, n)

def with.knows(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: U32, +k: Bt.Knows(vs, bs, two, 0n, b, e), o: L.Has.all(Own(two, b), With(vs, w)), +r: L.Room(vs)) -> Bt.Knows(With(vs, w), bs, two, 0n, b, e):
  match o:
    case (a1, (a2, (a3, (a4, (a5, _))))):
      (L.room.puts([L.Known{G.T2(), Open.word(w)}], vs, r), (a1, (a2, (a3, (a4, (a5, Gi.epoch(vs, bs, 0n, two, b, e, k)))))))

# The questions
# -------------

def some(m: Maybe<&2, U32>, h: L.Yes(Maybe.is_some(&2, U32, m))) -> Hp.Ex(U32, a => {m == Some{a} : Maybe<&2, U32>}):
  match m:
    case None{}:
      K.ff(Hp.Ex(U32, a => {None{} == Some{a} : Maybe<&2, U32>}), h)
    case Some{+a}:
      (a, {==})

def epoch.num(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +k: Bt.Knows(vs, bs, two, 0n, b, e)) -> {V.Num(G.M(G.K(G.At.epoch())), 0, vs, bs) == Some{e} : Maybe<&2, U32>}:
  +us = Own(two, b)
  +o = {own(vs, bs, two, b, e, k) : K.P2(L.Room(vs), L.Has.all(Own(two, b), vs))}
  %L.selfs(us, vs, K.p2.snd(L.Room(vs), L.Has.all(Own(two, b), vs), o)) : {V.Num(G.M(G.K(G.At.epoch())), 0, _, bs) == Some{e} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, V.Num(G.M(G.K(G.At.epoch())), 0, L.Puts(us, vs), bs), Gi.Epoch.word(bs, 0n, two), Some{e}, L.ev(M.X(G.M(G.K(G.At.epoch()))), 0, us, vs, bs, K.p2.fst(L.Room(vs), L.Has.all(Own(two, b), vs), o), {==}), Tk.epoch(bs, 0n, two, e, Gi.epoch(vs, bs, 0n, two, b, e, k)))

def Lasts(+w: U32, +e: U32) -> U32:
  U32.and(Me.Bit(U32.is_ne(Open.word(w), 0)), Me.Bit(U32.is_eq(O.Right(w, 16n), U32.and(e, 65535))))

def counts(+vs: List<&2, U32>, +bs: Mm.Buffers, +e: U32, +w: U32, +hw: {V.Num(G.Board(G.V(G.Me()), G.K(0)), 0, vs, bs) == Some{w} : Maybe<&2, U32>}, +he: {V.Num(G.M(G.K(G.At.epoch())), 0, vs, bs) == Some{e} : Maybe<&2, U32>}, +ht: Bt.Vars.has(vs, G.T2(), Open.word(w))) -> {Me.Exp.eval(Said(Next(Gives())), 0, vs, bs) == Some{Lasts(w, e)} : Maybe<&2, U32>}:
  +bd = G.Board(G.V(G.Me()), G.K(0))
  Si.two(Sh.Bin.and{}, Ma.Ne(G.V(G.T2()), G.K(0)), Ma.Eq(Ma.Shr(bd, 16), Ma.And(G.M(G.K(G.At.epoch())), G.K(65535))), 0, vs, bs, Me.Bit(U32.is_ne(Open.word(w), 0)), Me.Bit(U32.is_eq(O.Right(w, 16n), U32.and(e, 65535))),
    Si.two(Sh.Bin.ne{}, G.V(G.T2()), G.K(0), 0, vs, bs, Open.word(w), 0, ht, {==}),
    Si.two(Sh.Bin.eq{}, Ma.Shr(bd, 16), Ma.And(G.M(G.K(G.At.epoch())), G.K(65535)), 0, vs, bs, O.Right(w, 16n), U32.and(e, 65535), Si.two(Sh.Bin.shr{}, bd, G.K(16), 0, vs, bs, w, 16, hw, {==}), Si.two(Sh.Bin.and{}, G.M(G.K(G.At.epoch())), G.K(65535), 0, vs, bs, e, 65535, he, {==})))

def mine(+vs: List<&2, U32>, +bs: Mm.Buffers, +r: L.Room(vs), +fl: U32, +fh: U32, +hl: Bt.Vars.has(vs, G.FL(), fl), +hh: Bt.Vars.has(vs, G.FH(), fh), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0)) -> {Me.Exp.eval(Said(Takes()), 0, vs, bs) == Some{0} : Maybe<&2, U32>}:
  +us = {[L.Known{G.FL(), fl}, L.Known{G.FH(), fh}, L.Known{G.Me(), 0}, L.Known{G.Aside(), 0}] : L.Sets()}
  %L.selfs(us, vs, (hl, (hh, (hm, (ha, Unit{}))))) : {Me.Exp.eval(Said(Takes()), 0, _, bs) == Some{0} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Said(Takes()), 0, L.Puts(us, vs), bs), Some{U32.and(0, U32.and(O.Right(fl, 0n), 1))}, Some{0}, L.ev(Said(Takes()), 0, us, vs, bs, r, {==}), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(0, U32.and(O.Right(fl, 0n), 1)), 0, Fl.zero.and(U32.and(O.Right(fl, 0n), 1))))
# The runs
# --------

def Silent(+vs: List<&2, U32>, +bs: Mm.Buffers, +w: U32) -> Data:
  {T.Code(X.First(), 0, vs, bs) == Some{Me.St{With(vs, w), bs}} : Maybe<&2, Me.St>}

def silent.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +e: U32, +w: U32, +x: U32, +z: {U32.is_ne(U32.and(w, 29), 0) == True{} : Bool}, +hw: {V.Num(G.Board(G.V(G.Me()), G.K(0)), 0, vs, bs) == Some{w} : Maybe<&2, U32>}, +e1: {Me.Exp.eval(Said(Next(Gives())), 0, With(vs, w), bs) == Some{x} : Maybe<&2, U32>}, +n1: {U32.is_ne(x, 0) == False{} : Bool},
    +e2: {Me.Exp.eval(Said(Takes()), 0, With(vs, w), bs) == Some{0} : Maybe<&2, U32>}) -> Silent(vs, bs, w):
  +ws = With(vs, w)
  +bd = G.Board(G.V(G.Me()), G.K(0))
  +t0 = {(%Equal.sym(Sh.Code, X.First(), G.When(Wp.Board29(), Wp.Rest(X.First())), Wp.first.is()) : {T.Code(_, 0, vs, bs) == Runs(Part(), vs, bs) : Maybe<&2, Me.St>};
    Wp.when(Wp.Board29(), Wp.Rest(X.First()), 0, vs, bs, U32.and(w, 29), True{}, Si.two(Sh.Bin.and{}, bd, G.K(29), 0, vs, bs, w, 29, hw, {==}), z)) : {T.Code(X.First(), 0, vs, bs) == Runs(Part(), vs, bs) : Maybe<&2, Me.St>}}
  +t1 = {(%Equal.sym(Sh.Code, Gives(), Sh.Code.set{G.T2(), Said(Gives()), Next(Gives())}, gives.is()) : {Runs(_, vs, bs) == Runs(Next(Gives()), ws, bs) : Maybe<&2, Me.St>};
    run.set(G.T2(), Said(Gives()), Next(Gives()), vs, bs, Open.word(w), Si.two(Sh.Bin.and{}, Ma.Shr(bd, 2), G.K(7), 0, vs, bs, O.Right(w, 2n), 7, Si.two(Sh.Bin.shr{}, bd, G.K(2), 0, vs, bs, w, 2, hw, {==}), {==}))) : {Runs(Gives(), vs, bs) == Runs(Next(Gives()), ws, bs) : Maybe<&2, Me.St>}}
  +t2 = {(%Equal.sym(Sh.Code, Next(Gives()), Sh.Code.if{Said(Next(Gives())), Yes.code(Next(Gives())), Ma.End(), Ma.End()}, next.is()) : {Runs(_, ws, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>};
    run.no(Said(Next(Gives())), Yes.code(Next(Gives())), Ma.End(), ws, bs, x, e1, n1)) : {Runs(Next(Gives()), ws, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}}
  +t3 = {(%Equal.sym(Sh.Code, Takes(), Sh.Code.if{Said(Takes()), Yes.code(Takes()), Ma.End(), Ma.End()}, takes.is()) : {Runs(_, ws, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>};
    run.no(Said(Takes()), Yes.code(Takes()), Ma.End(), ws, bs, 0, e2, {==})) : {Runs(Takes(), ws, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}}
  +t4 = {(%Equal.sym(Sh.Code, Part(), Sh.Code.if{Sh.Exp.k{1}, Gives(), Ma.End(), Takes()}, part.is()) : {Runs(_, vs, bs) == Runs(Takes(), ws, bs) : Maybe<&2, Me.St>};
    run.seq(Gives(), Takes(), vs, bs, ws, Equal.trans(Maybe<&2, Me.St>, Runs(Gives(), vs, bs), Runs(Next(Gives()), ws, bs), Some{Me.St{ws, bs}}, t1, t2))) : {Runs(Part(), vs, bs) == Runs(Takes(), ws, bs) : Maybe<&2, Me.St>}}
  Equal.trans(Maybe<&2, Me.St>, T.Code(X.First(), 0, vs, bs), Runs(Part(), vs, bs), Some{Me.St{ws, bs}}, t0, Equal.trans(Maybe<&2, Me.St>, Runs(Part(), vs, bs), Runs(Takes(), ws, bs), Some{Me.St{ws, bs}}, t4, t3))

def lasts.no(+w: U32, +e: U32, h: {Counts(w, e) == False{} : Bool}) -> {U32.is_ne(Lasts(w, e), 0) == False{} : Bool}:
  %Equal.sym(U32, Lasts(w, e), Me.Bit(Counts(w, e)), Gi.and.bits(U32.is_ne(Open.word(w), 0), U32.is_eq(O.Right(w, 16n), U32.and(e, 65535)))) : {U32.is_ne(_, 0) == False{} : Bool}
  %Equal.sym(Bool, Counts(w, e), False{}, h) : {U32.is_ne(Me.Bit(_), 0) == False{} : Bool}
  {==}

def Four(+vs: List<&2, U32>, +f: Nat) -> L.Sets():
  [L.Known{G.Me(), 0}, L.Known{G.Aside(), 0}, L.Known{G.Fc(), Gr.U(f)}]

# the variables but T2 stay
def Kept(+vs: List<&2, U32>, +w: U32, +ws: List<&2, U32>) -> Data:
  Gc.Alt({ws == vs : List<&2, U32>}, {ws == With(vs, w) : List<&2, U32>})

def Told(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +f: Nat, +w: U32) -> Data:
  Hp.Ex(List<&2, U32>, ws => Gc.And(Kept(vs, w, ws), Gave(0n, vs, bs, two, f, ws, bs)))

def old.ends(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +f: Nat, +w: U32, +r: L.Room(vs), +run: Silent(vs, bs, w), h: L.Has.all(Four(vs, f), With(vs, w))) -> Told(vs, bs, two, f, w):
  match h:
    case (+hm, (+ha, (+hf, _))):
      +ws = With(vs, w)
      (ws, (Inr{{==}}, (Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), 0, vs, bs), T.Code(Ws.Second(), 0, ws, bs), Some{Me.St{ws, bs}}, Wp.goes.of(vs, bs, ws, bs, 0, run), second(ws, bs, hm, ha)),
        ({==}, ((%Equal.sym(Nat, Nat.add(f, 0n), f, zero(f)) : Bt.Vars.has(ws, G.Fc(), Gr.U(_)); hf), L.room.puts([L.Known{G.T2(), Open.word(w)}], vs, r))))))

def old.words(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +f: Nat, +w: U32, +r: L.Room(vs), +hm: Bt.Vars.has(vs, G.Me(), 0), +ap: Bt.Vars.has(vs, G.Aside(), 0), +fc: Bt.Vars.has(vs, G.Fc(), Gr.U(f)), +hw: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w), +z: {U32.is_ne(U32.and(w, 29), 0) == True{} : Bool}, +c: {Counts(w, e) == False{} : Bool},
    +k: Bt.Knows(vs, bs, two, 0n, b, e), +k2: Bt.Knows(With(vs, w), bs, two, 0n, b, e), x: Hp.Ex(U32, a => Bt.Vars.has(With(vs, w), G.FL(), a)), y: Hp.Ex(U32, a => Bt.Vars.has(With(vs, w), G.FH(), a))) -> Told(vs, bs, two, f, w):
  match x y:
    case Tuple{+fl, +hl} Tuple{+fh, +hh}:
      +ws = With(vs, w)
      +us = {[L.Known{G.T2(), Open.word(w)}] : L.Sets()}
      +kk = {with.keep(Four(vs, f), vs, w, r, (hm, (ap, (fc, Unit{}))), ({==}, ({==}, ({==}, Unit{})))) : L.Has.all(Four(vs, f), ws)}
      old.ends(vs, bs, two, f, w, r, silent.of(vs, bs, e, w, Lasts(w, e), z, num(vs, bs, two, b, e, w, k, hw), counts(ws, bs, e, w, num(ws, bs, two, b, e, w, k2, hw), epoch.num(ws, bs, two, b, e, k2), L.look(us, vs, G.T2(), r, {==})), lasts.no(w, e, c),
        mine(ws, bs, L.room.puts(us, vs, r), fl, fh, hl, hh, K.p2.fst(Bt.Vars.has(ws, G.Me(), 0), K.P2(Bt.Vars.has(ws, G.Aside(), 0), K.P2(Bt.Vars.has(ws, G.Fc(), Gr.U(f)), Unit)), kk), K.p2.fst(Bt.Vars.has(ws, G.Aside(), 0), K.P2(Bt.Vars.has(ws, G.Fc(), Gr.U(f)), Unit), K.p2.snd(Bt.Vars.has(ws, G.Me(), 0), K.P2(Bt.Vars.has(ws, G.Aside(), 0), K.P2(Bt.Vars.has(ws, G.Fc(), Gr.U(f)), Unit)), kk)))), kk)

def not.false(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft(({False{} == True{} : Bool}), h)

def eq.zero(+x: U32, h: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  No.eq.of(x, 0, not.false(U32.is_eq(x, 0), h))

def quiet.if(q: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +f: Nat, +w: U32, +qe: {U32.is_ne(U32.and(w, 29), 0) == q : Bool}, +p: Place(vs, bs, two, b, e, f), +hw: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w), +c: {Counts(w, e) == False{} : Bool}, h: Place(vs, bs, two, b, e, f)) -> Told(vs, bs, two, f, w):
  match q h:
    case False{} _:
      (vs, (Inl{{==}}, none(vs, bs, two, b, e, f, w, p, hw, eq.zero(U32.and(w, 29), qe))))
    case True{} Tuple{+k, Tuple{+ap, +fc}}:
      +o = {own(vs, bs, two, b, e, k) : K.P2(L.Room(vs), L.Has.all(Own(two, b), vs))}
      +r = {K.p2.fst(L.Room(vs), L.Has.all(Own(two, b), vs), o) : L.Room(vs)}
      +ho = {K.p2.snd(L.Room(vs), L.Has.all(Own(two, b), vs), o) : L.Has.all(Own(two, b), vs)}
      +ws = With(vs, w)
      +r2 = {L.room.puts([L.Known{G.T2(), Open.word(w)}], vs, r) : L.Room(ws)}
      old.words(vs, bs, two, b, e, f, w, r, L.got(Own(two, b), vs, G.Me(), 0, r, {==}, ho, {==}), ap, fc, hw, qe, c, k, with.knows(vs, bs, two, b, e, w, k, with.keep(Own(two, b), vs, w, r, ho, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r),
        some(Me.At(U32, ws, G.FL(), 0), L.there(ws, G.FL(), r2, {==})), some(Me.At(U32, ws, G.FH(), 0), L.there(ws, G.FH(), r2, {==})))

# LEMMA. It gives nothing
def quiet(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +f: Nat, +w: U32, +p: Place(vs, bs, two, b, e, f), q: Quiet(bs, two, b, e, w)) -> Told(vs, bs, two, f, w):
  match q:
    case (+hw, Inl{+z}):
      (vs, (Inl{{==}}, none(vs, bs, two, b, e, f, w, p, hw, z)))
    case (+hw, Inr{+c}):
      quiet.if(U32.is_ne(U32.and(w, 29), 0), vs, bs, two, b, e, f, w, {==}, p, hw, c, p)

def kept.all(+ks: L.Sets(), +vs: List<&2, U32>, +w: U32, +ws: List<&2, U32>, +r: L.Room(vs), +h: L.Has.all(ks, vs), +n: L.Sets.not(ks, [G.T2()]), k: Kept(vs, w, ws)) -> L.Has.all(ks, ws):
  match k:
    case Inl{+e}:
      %Equal.sym(List<&2, U32>, ws, vs, e) : L.Has.all(ks, _)
      h
    case Inr{+e}:
      %Equal.sym(List<&2, U32>, ws, With(vs, w), e) : L.Has.all(ks, _)
      with.keep(ks, vs, w, r, h, n)

# With one
# --------

# all that the first part needs. cs: the memory with the marks
def All(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32, +cs: Mm.Buffers) -> Data:
  Gc.And(Place(vs, bs, two, b, e, f), Gc.And(Reads(vs, bs, two, b, e, xs, f, w), {Bt.Marked(As.Gives(xs, 0n), f, bs, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}))

def stays(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32, +cs: Mm.Buffers, h: All(vs, bs, two, b, e, xs, f, w, cs)) -> X.Stays(vs, bs, cs, 0n, f, xs):
  match h:
    case ((+k, (+ap, +fc)), (((+len, (+o4, +fine)), (+bo, (+sh, +hw))), +mk)):
      Tr.works()(vs)(bs)(cs)(two)(0n)(b)(e)(xs)(f)(0)(w)(len)({==})(o4)(fine)(k)(bo)(fc)(ap)(sh)(hw)(mk)

def St.vars(s: Me.St) -> List<&2, U32>:
  match s:
    case Me.St{vs, _}:
      vs

def same.vars(+us: List<&2, U32>, +ws: List<&2, U32>, +cs: Mm.Buffers, h: {Some{Me.St{us, cs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {us == ws : List<&2, U32>}:
  Equal.cong(Me.St, List<&2, U32>, x => St.vars(x), Me.St{us, cs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{us, cs}, Me.St{ws, cs}, h))

def First.run(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers) -> Data:
  {T.Code(X.First(), 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}

# a variable that the first part does not set
def one.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +f: Nat, +xs: List<&2, U32>, +i: U32, +run: First.run(vs, bs, ws, cs), +n: {Bt.Numbers.has(X.First.vars(), i) == False{} : Bool}, s: X.Stays(vs, bs, cs, 0n, f, xs)) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}:
  match s:
    case (+us, (+r, (_, but))):
      %same.vars(us, ws, cs, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{us, cs}}, T.Code(X.First(), 0, vs, bs), Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, T.Code(X.First(), 0, vs, bs), Some{Me.St{us, cs}}, r), run)) : {Me.At(U32, _, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}
      but(i)(n)

# LAW: the values of any variables that it does not set are as before
def keep(kp: L.Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32, +ws: List<&2, U32>, +cs: Mm.Buffers, +a: All(vs, bs, two, b, e, xs, f, w, cs), +run: First.run(vs, bs, ws, cs), h: L.Has.all(kp, vs), n: L.Sets.not(kp, X.First.vars())) -> L.Has.all(kp, ws):
  match kp h n:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{c, d} Tuple{+m, o}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, one.of(vs, bs, ws, cs, f, xs, i, run, m, stays(vs, bs, two, b, e, xs, f, w, cs, a)), c), keep(rest, vs, bs, two, b, e, xs, f, w, ws, cs, a, run, d, o))

# The marks
# ---------

def Marks(+n: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(Mm.Buffers, cs => {Bt.Marked(n, f, bs, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>})

def spot(+two: Nat, +i: Nat) -> U32:
  Gr.U(Nat.add(Nat.mul(0n, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)))

def there(+bs: Mm.Buffers, +two: Nat, +i: Nat, +v: Mm.Buffers, +h: Li.Le(1n+i, 128n), sm: Sw.Small(two), vw: Sw.View.of(bs, 0n, two, v)) -> Hp.Ex(U32, x => {Me.Read(bs, 0, spot(two, i)) == Some{x} : Maybe<&2, U32>}):
  match sm vw:
    case Tuple{+f, +g} Tuple{+w, (+s, _)}:
      %Gr.zero.l(spot(two, i)) : Hp.Ex(U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>})
      Sw.there.word(v, bs, bs, 0, Sl.Slice.size(two), Nat.add(Sl.Slice.links(two), i), f, g, K.le.lt(Nat.add(Sl.Slice.links(two), i), Sl.Slice.size(two), Sl.link.word(two, i, h)), w, s, {==})

def can.at(+bs: Mm.Buffers, +two: Nat, +i: Nat, h: Hp.Ex(U32, x => {Me.Read(bs, 0, spot(two, i)) == Some{x} : Maybe<&2, U32>})) -> Wr.Can(bs, 0, spot(two, i), 1):
  match h:
    case (+x, +e):
      R.can(bs, 0, spot(two, i), x, 1, e)

def mark.view(+p: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +ds: Mm.Buffers, next: @+ds: Mm.Buffers -> @+u: Mm.Buffers -> Sw.View.of(ds, 0n, two, u) -> Marks(p, 1n+f, ds, two), s: Sigma<&2, &2, Mm.Buffers, u => Sw.View.of(ds, 0n, two, u)>) -> Marks(p, 1n+f, ds, two):
  match s:
    case (+u, +uw):
      next(ds)(u)(uw)

# one more write, and then the others
def mark.one(+p: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: Sw.View.of(bs, 0n, two, v), next: @+ds: Mm.Buffers -> @+u: Mm.Buffers -> Sw.View.of(ds, 0n, two, u) -> Marks(p, 1n+f, ds, two), c: Wr.Can(bs, 0, spot(two, Nat.add(65n, Nat.double(f))), 1)) -> Marks(1n+p, f, bs, two):
  match c:
    case (+ds, +e):
      %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bs, 0, spot(two, Nat.add(65n, Nat.double(f))), 1), Some{ds}, e) : Hp.Ex(Mm.Buffers, cs => {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, z => Bt.Marked(p, 1n+f, z, two, 0n)) == Some{cs} : Maybe<&2, Mm.Buffers>})
      mark.view(p, f, bs, two, ds, next, Sw.view.move(0n, two, v, bs, ds, sm, vw, Wr.size(bs, 0, spot(two, Nat.add(65n, Nat.double(f))), 1, ds, 0, e)))

def near(+f: Nat, +p: Nat, h: Li.Le(Nat.add(f, 1n+p), 31n)) -> Li.Le(1n+Nat.add(65n, Nat.double(f)), 128n):
  %Li.twice(f) : Li.Le(1n+Nat.add(65n, _), 128n)
  Li.lin([f, p], [Li.Hy{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{31n}}], Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.k{128n}, {==}, (h, {==}))

def marks(n: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: Sw.View.of(bs, 0n, two, v), +h: Li.Le(Nat.add(f, n), 31n)) -> Marks(n, f, bs, two):
  match n:
    case 0n:
      (bs, {==})
    case 1n+(+p):
      +i = Nat.add(65n, Nat.double(f))
      mark.one(p, f, bs, two, v, sm, vw, +ds => +u => +uw => marks(p, 1n+f, ds, two, u, sm, uw, (%Li.lineq([f, p], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}) : Li.Le(_, 31n); h)),
        can.at(bs, two, i, there(bs, two, i, v, near(f, p, h), sm, vw)))

def few(+xs: List<&2, U32>, +f: Nat, +hf: Li.Le(f, 8n), +o4: Li.Le(As.Open(Gr.Nth(0n, xs)), 4n)) -> Li.Le(Nat.add(f, As.Gives(xs, 0n)), 31n):
  +g = As.Gives(xs, 0n)
  +hg = {K.le.trans(g, As.Open(Gr.Nth(0n, xs)), 4n, Mx.min.l(As.Open(Gr.Nth(0n, xs)), Nat.sub(As.Frees(xs), As.Opens(As.First(0n, xs)))), o4) : Li.Le(g, 4n)}
  Li.lin([f, g], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{4n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{31n}, {==}, (hf, (hg, {==})))

# All of it
# ---------

# what the first lane did, and that the first part was a run
def Given(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32) -> Data:
  Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, cs => Gc.And(Gave(As.Gives(xs, 0n), vs, bs, two, f, ws, cs), Gc.And(First.run(vs, bs, ws, cs), All(vs, bs, two, b, e, xs, f, w, cs)))))

def given.at(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32, +cs: Mm.Buffers, +a: All(vs, bs, two, b, e, xs, f, w, cs), +k: Bt.Knows(vs, bs, two, 0n, b, e), +ap: Bt.Vars.has(vs, G.Aside(), 0), +mk: {Bt.Marked(As.Gives(xs, 0n), f, bs, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, s: X.Stays(vs, bs, cs, 0n, f, xs)) -> Given(vs, bs, two, b, e, xs, f, w):
  match s:
    case (+ws, (+run, (+fc, _))):
      +o = {own(vs, bs, two, b, e, k) : K.P2(L.Room(vs), L.Has.all(Own(two, b), vs))}
      +hm = {L.got(Own(two, b), vs, G.Me(), 0, K.p2.fst(L.Room(vs), L.Has.all(Own(two, b), vs), o), {==}, K.p2.snd(L.Room(vs), L.Has.all(Own(two, b), vs), o), {==}) : Bt.Vars.has(vs, G.Me(), 0)}
      +kp = {keep([L.Known{G.Me(), 0}, L.Known{G.Aside(), 0}], vs, bs, two, b, e, xs, f, w, ws, cs, a, run, (hm, (ap, Unit{})), ({==}, ({==}, Unit{}))) : L.Has.all([L.Known{G.Me(), 0}, L.Known{G.Aside(), 0}], ws)}
      (ws, (cs, ((Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), 0, vs, bs), T.Code(Ws.Second(), 0, ws, cs), Some{Me.St{ws, cs}}, Wp.goes()(vs)(bs)(ws)(cs)(0)(run), second(ws, cs, K.p2.fst(Bt.Vars.has(ws, G.Me(), 0), K.P2(Bt.Vars.has(ws, G.Aside(), 0), Unit), kp), K.p2.fst(Bt.Vars.has(ws, G.Aside(), 0), Unit, K.p2.snd(Bt.Vars.has(ws, G.Me(), 0), K.P2(Bt.Vars.has(ws, G.Aside(), 0), Unit), kp)))),
        (mk, (fc, Ro.room(G.Group.slice(X.First()), 0, 0, 0, vs, bs, ws, cs, K.p2.fst(L.Room(vs), L.Has.all(Own(two, b), vs), o), run)))), (run, a))))

def aside(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +f: Nat, p: Place(vs, bs, two, b, e, f)) -> Bt.Vars.has(vs, G.Aside(), 0):
  match p:
    case (_, (a, _)):
      a

def given.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32, +p: Place(vs, bs, two, b, e, f), +r: Reads(vs, bs, two, b, e, xs, f, w), m: Marks(As.Gives(xs, 0n), f, bs, two)) -> Given(vs, bs, two, b, e, xs, f, w):
  match m:
    case (+cs, +mk):
      +a = {(p, (r, mk)) : All(vs, bs, two, b, e, xs, f, w, cs)}
      given.at(vs, bs, two, b, e, xs, f, w, cs, a, K.p2.fst(Bt.Knows(vs, bs, two, 0n, b, e), K.P2(Bt.Vars.has(vs, G.Aside(), 0), Bt.Vars.has(vs, G.Fc(), Gr.U(f))), p), aside(vs, bs, two, b, e, f, p), mk, stays(vs, bs, two, b, e, xs, f, w, cs, a))

def four(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32, r: Reads(vs, bs, two, b, e, xs, f, w)) -> Li.Le(As.Open(Gr.Nth(0n, xs)), 4n):
  match r:
    case ((_, (o, _)), _):
      o

# LAW: with a word on its board. v: what the lane sees; at most 8 entries are offered
def given(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +xs: List<&2, U32>, +f: Nat, +w: U32, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: Sw.View.of(bs, 0n, two, v), +hf: Li.Le(f, 8n), +p: Place(vs, bs, two, b, e, f), +r: Reads(vs, bs, two, b, e, xs, f, w)) -> Given(vs, bs, two, b, e, xs, f, w):
  given.of(vs, bs, two, b, e, xs, f, w, p, r, marks(As.Gives(xs, 0n), f, bs, two, v, sm, vw, few(xs, f, hf, four(vs, bs, two, b, e, xs, f, w, r))))
