import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/begins.bend as Be
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as S
import ./lanes_lane.bend as La
import ./lanes_lane_reads.bend as Rd

# The end of the first code of a lane: it reads the boards, or not
# ================================================================
#
# The last thing in Group.start is to begin with the boards when T is not 0. After it, and the passes that read them, the lane decides. What it knew before (kn) it still knows.

def Xs() -> Data:
  List<&2, U32>

def Code() -> Sh.Code:
  G.Group.slice(G.When(G.V(G.T()), G.Board.begin()))

# the variables that this sets
def Sets() -> List<&2, U32>:
  Con{G.J(), Bt.Read.vars()}

# what is so at the end, in ws. q: whether it reads
def Seen(q: Bool, +vs: Xs(), +ws: Xs(), +xs: Xs()) -> Data:
  match q:
    case True{}:
      Gc.And(Bt.Board.read(ws, xs), Gc.And(Bt.Vars.has(ws, G.T2(), Bt.Pages(xs, 0)), Bt.Vars.has(ws, G.U0(), Bt.Full(xs, 0))))
    case False{}:
      {ws == vs : Xs()}

# from vs, before the last code, to ws, where the lane decides
def Ends(+q: Bool, +l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +kn: L.Sets()) -> Data:
  Hp.Ex(Xs(), us => Hp.Ex(Nat, j => Hp.Ex(Xs(), ws => Gc.And({Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{us, bs}} : Maybe<&2, Me.St>}, Gc.And(La.Passes(j, Gr.U(l), Me.St{us, bs}, Me.St{ws, bs}),
    Gc.And(Gc.And(L.Room(ws), Rd.Len(vs, ws)), Gc.And(L.Has.all(kn, ws), Gc.And(Bt.Vars.has(ws, G.Stage(), 9), Seen(q, vs, ws, xs)))))))))

# STATEMENT. t: the value of T. u: how many lanes the last dispatch had, and w this one. xs: the boards. kn speaks of no variable that this code sets
def Law() -> Type:
  @+vs: Xs() -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+w: Nat -> @+u: Nat -> @+t: U32 -> @+q: Bool -> @+xs: Xs() -> @+kn: L.Sets() -> Le.Enough(vs) -> Gc.Le(w, 64n) -> Gc.Le(u, 64n) -> Bt.Knows(vs, bs, two, l, b, e) -> Bt.Vars.has(vs, G.Vars(), Gr.U(w)) -> Bt.Vars.has(vs, Ma.Run(), 1) -> Bt.Vars.has(vs, G.Stage(), 9) ->
    Bt.Vars.has(vs, G.T(), t) -> {U32.is_ne(t, 0) == q : Bool} -> Gc.Alt({q == False{} : Bool}, Gc.And(Bt.Slot.is(bs, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)), Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), {List.length(&2, U32, xs) == Nat.min(u, w) : Nat}))) ->
      L.Has.all(kn, vs) -> L.Sets.not(kn, Sets()) -> Ends(q, l, vs, bs, xs, kn)

# Its proof
# ---------

def Go(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs()) -> Data:
  {Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}

def Begun(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +u: Nat, +w: Nat) -> Type:
  Sigma<Xs(), ws => Go(l, vs, bs, ws) & Bt.Cleared(ws) & Bt.Vars.has(ws, G.J(), Gr.U(Nat.min(u, w))) & Bt.Vars.but(Sets(), vs, ws)>

def one(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +u: Nat, +w: Nat, +ws: Xs(), +i: U32, +x: U32, +run: Go(l, vs, bs, ws), +h: Bt.Vars.has(vs, i, x), +no: {Bt.Numbers.has(Sets(), i) == False{} : Bool}, p: Begun(vs, bs, l, u, w)) -> Bt.Vars.has(ws, i, x):
  match p:
    case (+us, (go, (_, (_, but)))):
      %Rd.same(Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs), us, ws, bs, go, run) : Bt.Vars.has(_, i, x)
      L.keep.one(Sets(), vs, us, i, x, but, h, no)

def keeps(kn: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w: Nat, +u: Nat, +ws: Xs(), +hw: Gc.Le(w, 64n), +hu: Gc.Le(u, 64n), +k: Bt.Knows(vs, bs, two, l, b, e), +vw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +sl: Bt.Slot.is(bs, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)),
    +run: Go(l, vs, bs, ws), h: L.Has.all(kn, vs), n: L.Sets.not(kn, Sets())) -> L.Has.all(kn, ws):
  match kn h n:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{h0, h1} Tuple{n0, n1}:
      (one(vs, bs, l, u, w, ws, i, x, run, h0, n0, Be.begins()(vs)(bs)(two)(l)(b)(e)(w)(u)(hw)(hu)(k)(vw)(ru)(sl)), keeps(rest, vs, bs, two, l, b, e, w, u, ws, hw, hu, k, vw, ru, sl, run, h1, n1))

# what a lane must know of itself to read the boards
def Own(+two: Nat, +l: Nat, +b: Bool) -> L.Sets():
  [L.Known{G.Me(), Gr.U(l)}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}]

def own(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, k: Bt.Knows(vs, bs, two, l, b, e)) -> L.Has.all(Own(two, l, b), vs):
  match k:
    case (_, (a1, (a2, (a3, (a4, (a5, _)))))):
      (a1, (a2, (a3, (a4, (a5, Unit{})))))

def first(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, k: Bt.Knows(vs, bs, two, l, b, e)) -> L.Room(vs):
  match k:
    case (r, _):
      r

def len(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +run: Go(l, vs, bs, ws)) -> Rd.Len(vs, ws):
  Le.lens(G.Board.begin(), {==})(Gr.U(l))(vs)(bs)(ws)(bs)(run)

def knows(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +ws: Xs(), +run: Go(l, vs, bs, ws), +en: Le.Enough(vs), k: Bt.Knows(vs, bs, two, l, b, e), h: L.Has.all(Own(two, l, b), ws)) -> Bt.Knows(ws, bs, two, l, b, e):
  match k h:
    case Tuple{_, (_, (_, (_, (_, (_, ep)))))} Tuple{a1, (a2, (a3, (a4, (a5, _))))}:
      (Le.room(ws, (%Equal.sym(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), len(l, vs, bs, ws, run)) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; en)), (a1, (a2, (a3, (a4, (a5, ep))))))

# not to read the next line twice: the subset of what is not set
def fewer(kn: L.Sets(), n: L.Sets.not(kn, Sets())) -> L.Sets.not(kn, Bt.Read.vars()):
  match kn n:
    case Nil{} _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{n0, n1}:
      (L.among(Bt.Read.vars(), Sets(), i, {==}, n0), fewer(rest, n1))

def when(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +us: Xs(), +t: U32, +ht: Bt.Vars.has(vs, G.T(), t), +ne: {U32.is_ne(t, 0) == True{} : Bool}, +run: Go(l, vs, bs, us)) -> {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{us, bs}} : Maybe<&2, Me.St>}:
  +end = {Some{Me.St{us, bs}} : Maybe<&2, Me.St>}
  +a = Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs)
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.T(), 0), Some{t}, ht) : {Maybe.bind(&2, U32, Me.St, _, y => L.End(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), a, Some{Me.St{vs, bs}}))) == end : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(t, 0), True{}, ne) : {L.End(Bool.pick(Maybe<&2, Me.St>, _, a, Some{Me.St{vs, bs}})) == end : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Me.St>, a, end, run) : {L.End(_) == end : Maybe<&2, Me.St>}
  {==}

def not(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +t: U32, +ht: Bt.Vars.has(vs, G.T(), t), +ne: {U32.is_ne(t, 0) == False{} : Bool}) -> {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  +end = {Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
  +a = Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs)
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.T(), 0), Some{t}, ht) : {Maybe.bind(&2, U32, Me.St, _, y => L.End(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), a, end))) == end : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(t, 0), False{}, ne) : {L.End(Bool.pick(Maybe<&2, Me.St>, _, a, end)) == end : Maybe<&2, Me.St>}
  {==}

def after(+l: Nat, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +xs: Xs(), +kn: L.Sets(), +go: {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{us, bs}} : Maybe<&2, Me.St>}, +n0: Rd.Len(vs, us), h: Rd.Out(l, xs, us, bs, kn)) -> Ends(True{}, l, vs, bs, xs, kn):
  match h:
    case (+j, (+ws, (ps, ((r, n), (k, (br, (st, more))))))):
      (us, (j, (ws, (go, (ps, ((r, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, us), List.length(&2, U32, vs), n, n0)), (k, (st, (br, more)))))))))

def reads.of(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w: Nat, +u: Nat, +t: U32, +xs: Xs(), +kn: L.Sets(), +en: Le.Enough(vs), +hw: Gc.Le(w, 64n), +hu: Gc.Le(u, 64n), +k: Bt.Knows(vs, bs, two, l, b, e), +vw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +ht: Bt.Vars.has(vs, G.T(), t), +ne: {U32.is_ne(t, 0) == True{} : Bool},
    +sl: Bt.Slot.is(bs, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +ln: {List.length(&2, U32, xs) == Nat.min(u, w) : Nat}, +h: L.Has.all(kn, vs), +n: L.Sets.not(kn, Sets()), p: Begun(vs, bs, l, u, w)) -> Ends(True{}, l, vs, bs, xs, kn):
  match p:
    case (+us, (+run, (+cl, (+j, _)))):
      after(l, vs, us, bs, xs, kn, when(l, vs, bs, us, t, ht, ne, run), len(l, vs, bs, us, run),
        Rd.reads()(us)(bs)(two)(l)(b)(e)(xs)(kn)((%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, w), ln) : Gc.Le(_, 64n); K.le.trans(Nat.min(u, w), u, 64n, Mx.min.l(u, w), hu)))(knows(vs, bs, two, l, b, e, us, run, en, k, keeps(Own(two, l, b), vs, bs, two, l, b, e, w, u, us, hw, hu, k, vw, ru, sl, run, own(vs, bs, two, l, b, e, k), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))(cl)((%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, w), ln) : Bt.Vars.has(us, G.J(), Gr.U(_)); j))(sh)(keeps(kn, vs, bs, two, l, b, e, w, u, us, hw, hu, k, vw, ru, sl, run, h, n))(fewer(kn, n)))

def looks.if(q: Bool, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w: Nat, +u: Nat, +t: U32, +xs: Xs(), +kn: L.Sets(), +en: Le.Enough(vs), +hw: Gc.Le(w, 64n), +hu: Gc.Le(u, 64n), +k: Bt.Knows(vs, bs, two, l, b, e), +vw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +st: Bt.Vars.has(vs, G.Stage(), 9), +ht: Bt.Vars.has(vs, G.T(), t), +ne: {U32.is_ne(t, 0) == q : Bool},
    o: Gc.Alt({q == False{} : Bool}, Gc.And(Bt.Slot.is(bs, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)), Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), {List.length(&2, U32, xs) == Nat.min(u, w) : Nat}))), +h: L.Has.all(kn, vs), +n: L.Sets.not(kn, Sets())) -> Ends(q, l, vs, bs, xs, kn):
  match q o:
    case False{} _:
      (vs, (0n, (vs, (not(l, vs, bs, t, ht, ne), ({==}, ((first(vs, bs, two, l, b, e, k), {==}), (h, (st, {==}))))))))
    case True{} Inl{e0}:
      K.ft(Ends(True{}, l, vs, bs, xs, kn), e0)
    case True{} Inr{(+sl, (+sh, +ln))}:
      reads.of(vs, bs, two, l, b, e, w, u, t, xs, kn, en, hw, hu, k, vw, ru, ht, ne, sl, sh, ln, h, n, Be.begins()(vs)(bs)(two)(l)(b)(e)(w)(u)(hw)(hu)(k)(vw)(ru)(sl))

def looks() -> Law():
  +vs => +bs => +two => +l => +b => +e => +w => +u => +t => +q => +xs => +kn => +en => +hw => +hu => +k => +vw => +ru => +st => +ht => +ne => o => +h => +n => looks.if(q, vs, bs, two, l, b, e, w, u, t, xs, kn, en, hw, hu, k, vw, ru, st, ht, ne, o, h, n)
