import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/banks_peers.bend as Pe
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/epoch_text.bend as Et
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/marks.bend as Mk
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_all.bend as Sa
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/width_text.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_epoch.bend as Ep
import ./lanes_lane.bend as La
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_known.bend as Kn
import ./lanes_lane_looks.bend as Lo
import ./lanes_links.bend as Ln

# A lane other than the first one, from the variables of the host to where it decides
# ==================================================================================
#
# The run of Start.law of ./lanes_lane.bend for such a lane l, and what it then has in its variables. It finds the bank with the word ck of its class, hears of the epoch, and reads the boards when its own word there says so. The
# buffers: bs before the lane, cs with its clock, es when it knows the epoch, ds when it has said the word that it still had to say (Echo). f: whether the epoch is a new one, so that it has forgotten its work.

def Xs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

# the words of the entries, or that there is none
def Loads(f: Bool, +w: Kn.Words) -> V.Facts():
  match f:
    case False{}:
      Kn.Loads(w)
    case True{}:
      [V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ready(), A.Num{0}}, V.Fact{G.Spec(), A.Num{0}}, V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}]

def Last(+p: U32, +nw: Nat) -> L.Sets():
  Con{L.Known{G.Mode(), G.Mode.none()}, Con{L.Known{G.Aside(), 0}, Con{L.Known{G.Piece(), Y.Pages(p)}, Con{L.Known{G.Vars(), Gr.U(nw)}, Fs.Zeros()}}}}

# all that it knows. b: the bank that it reads. p: the word of the pieces there
def Knows(+l: Nat, +two: Nat, +tn: U32, +f: Bool, +w: Kn.Words, +b: U32, +p: U32, +nw: Nat) -> L.Sets():
  +rs = Y.Areas(two)
  L.And.more(V.Un(Fs.Is(l, two, tn, w, b), rs), L.And.more(V.Un(Kn.Early(Gr.U(l), w), rs), L.And.more(V.Un(Loads(f, w), rs), Last(p, nw))))

# What it knows is what Decides asks
# ----------------------------------

def Piece.exp() -> Sh.Exp:
  Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(Ln.Told(G.At.pieces()), 24))

def piece(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +p: U32, +h: {V.Num(Ln.Told(G.At.pieces()), n, vs, bs) == Some{p} : Maybe<&2, U32>}) -> {V.Num(Piece.exp(), n, vs, bs) == Some{Y.Pages(p)} : Maybe<&2, U32>}:
  +y = O.Right(p, 24n)
  Wd.op(Sh.Bin.shr{}, Mk.X(G.K(G.Helper.pages())), Mk.X(Ma.And(Ma.Shr(Ln.Told(G.At.pieces()), 24), Ma.K(31))), n, vs, bs, G.Helper.pages(), U32.and(y, 31), Y.Pages(p), {==},
    Wd.op(Sh.Bin.and{}, Mk.X(Ma.Shr(Ln.Told(G.At.pieces()), 24)), Ma.K(31), n, vs, bs, y, 31, U32.and(y, 31), Wd.op(Sh.Bin.shr{}, Mk.X(Ln.Told(G.At.pieces())), Ma.K(24), n, vs, bs, p, 24, y, h, {==}, Wo.shr(p, 24)), {==}, {==}), Wo.shr(G.Helper.pages(), y))

def words(+k: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +p: U32, +nw: Nat, +h: {V.Num(Ln.Told(G.At.pieces()), n, vs, bs) == Some{p} : Maybe<&2, U32>}, l: L.Has.all(Last(p, nw), vs)) -> Ag.Still(G.Group.slice(La.Words.code(1n+k)), n, vs, bs):
  match l:
    case (h1, (h2, (h3, _))):
      Ag.still.set(G.Mode(), G.K(G.Mode.none()), G.Group.slice(Ma.Let(G.Aside(), G.K(0), Ma.Let(G.Piece(), Piece.exp(), Ma.End()))), n, vs, bs, G.Mode.none(), {==}, h1,
        Ag.still.set(G.Aside(), G.K(0), G.Group.slice(Ma.Let(G.Piece(), Piece.exp(), Ma.End())), n, vs, bs, 0, {==}, h2,
          Ag.still.set(G.Piece(), Mk.X(Piece.exp()), Ma.End(), n, vs, bs, Y.Pages(p), piece(n, vs, bs, p, h), h3, {==})))

# the entries are the saved ones, or forgotten
def Loaded(f: Bool, +n: U32, +vs: Xs(), +ds: Mm.Buffers) -> Data:
  match f:
    case False{}:
      Ag.Still(G.Group.slice(La.Loads.code()), n, vs, ds)
    case True{}:
      Gc.And(Bt.Vars.has(vs, G.Ent(), 0), Gc.And(Bt.Vars.has(vs, G.Fc(), 0), Gc.And(Bt.Vars.has(vs, G.Ripe(), 0), Gc.And(Bt.Vars.has(vs, G.Join(), 0), Gc.And(Bt.Vars.has(vs, G.Spec(), 0), Bt.Vars.has(vs, G.Ready(), 0))))))

def loaded(f: Bool, +l: Nat, +vs: Xs(), +ds: Mm.Buffers, +tn: U32, +two: Nat, +b: U32, +w: Kn.Words, h: L.Has.all(V.Un(Loads(f, w), Y.Areas(two)), vs), +has: Kn.Has(vs, ds, At(l, two), Gr.U(l), tn, Pe.Top(Gr.U(l)), two, b, w)) -> Loaded(f, Gr.U(l), vs, ds):
  match f h:
    case False{} h0:
      Kn.loads(Gr.U(l), vs, ds, At(l, two), Gr.U(l), tn, Pe.Top(Gr.U(l)), two, b, w, h0, has)
    case True{} Tuple{a1, (a2, (a3, (a4, (a5, (a6, _)))))}:
      (a6, (a2, (a1, (a5, (a4, a3)))))

def Here(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +nw: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers) -> La.Here:
  La.Here{N.Turn{g, q, sp, r, e, nw}, d, l, w0, most, a, j, bs}

def Decides(+h: La.Here, +f: Bool, +vs: Xs(), +ds: Mm.Buffers) -> Data:
  Gc.And(La.Var(Me.St{vs, ds}, Ma.Run(), 1), Gc.And(La.Fresh(h, Me.St{vs, ds}), Gc.And(La.Known(h, Me.St{vs, ds}), Loaded(f, La.Here.n(h), vs, ds))))

def after(+p: U32, +nw: Nat, +vs: Xs(), h: L.Has.all(Last(p, nw), vs)) -> L.Has.all(Con{L.Known{G.Vars(), Gr.U(nw)}, Fs.Zeros()}, vs):
  match h:
    case (_, (_, (_, a))):
      a

def decides(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +nw: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +two: Nat, +tn: U32, +f: Bool, +w: Kn.Words, +b: U32, +p: U32, +vs: Xs(), +ds: Mm.Buffers, +sl: Se.Small(1n+k),
    +c2: {Me.Read(ds, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(two)), +rm: L.Room(vs), +al: V.All(Kn.Cells(w), Y.Areas(two), At(1n+k, two), ds), +eb: {b == N.Other(r) : U32}, +ln: {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat},
    +hp: {V.Num(Ln.Told(G.At.pieces()), Gr.U(1n+k), vs, ds) == Some{p} : Maybe<&2, U32>}, +h: L.Has.all(Knows(1n+k, two, tn, f, w, b, p, nw), vs)) -> Decides(Here(g, q, sp, r, e, nw, d, 1n+k, w0, most, a, j, bs), f, vs, ds):
  +l = {1n+k : Nat}
  +n = Gr.U(l)
  +s = At(l, two)
  +rs = Y.Areas(two)
  +fs = Fs.Is(l, two, tn, w, b)
  +u0 = V.Un(fs, rs)
  +u1 = V.Un(Kn.Early(n, w), rs)
  +u2 = V.Un(Loads(f, w), rs)
  +k3 = Last(p, nw)
  +k2 = L.And.more(u2, k3)
  +k1 = L.And.more(u1, k2)
  +h0 = Fs.first(u0, k1, vs, h)
  +h1 = Fs.then(u0, k1, vs, h)
  +h2 = Fs.then(u1, k2, vs, h1)
  +h3 = Fs.then(u2, k3, vs, h2)
  +he = Fs.first(u1, k2, vs, h1)
  +hl = Fs.first(u2, k3, vs, h2)
  +h4 = after(p, nw, vs, h3)
  +has = {(c4, (fi, (rm, (h0, al)))) : Kn.Has(vs, ds, s, n, tn, Pe.Top(n), two, b, w)}
  (Kn.var(vs, two, fs, Ma.Run(), A.Num{1}, h0, {==}), ((Kn.resume(n, vs, ds, s, n, tn, Pe.Top(n), two, b, w, has), (Kn.early(n, vs, ds, s, n, tn, Pe.Top(n), two, b, w, he, has), Fs.zeros(vs, nw, h4))),
    ((Kn.fixed(l, vs, ds, tn, Pe.Top(n), two, b, w, sl, c2, has), (words(k, n, vs, ds, p, nw, hp, h3), ((%eb : La.Var(Me.St{vs, ds}, G.Bank(), _); Kn.var(vs, two, fs, G.Bank(), A.Num{b}, h0, {==})), (Fs.vars(vs, nw, h4), ln)))),
      loaded(f, l, vs, ds, tn, two, b, w, hl, has))))

# The run
# -------

# the variables where it asks for the epoch. x: the clock
def Banked(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, w: Kn.Words) -> Xs():
  match w:
    case Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      L.Puts(V.Un(Con{V.Fact{G.Bank(), A.Num{U32.xor(bk, ck)}}, Y.Resumed(two, Gr.U(l), tn, pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl)}, Y.Areas(two)), Op.Vars(n, size, l, two, x, tn))

# what it hears. e: the epoch
def Heard(f: Bool, +two: Nat, +e: U32) -> L.Sets():
  match f:
    case False{}:
      [L.Known{G.T(), e}]
    case True{}:
      V.Un(List.append(&2, V.Fact, Et.Nothing(), [V.Fact{G.T(), A.Num{e}}]), Y.Areas(two))

# the variables up to Echo. p: the word of the pieces, bw: its own board
def Started(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, +f: Bool, +e: U32, +p: U32, +bw: U32, +w: Kn.Words) -> Xs():
  L.Puts(Con{L.Known{G.T(), U32.and(bw, 29)}, Con{L.Known{G.Piece(), Y.Pages(p)}, Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}}}, Banked(n, size, l, two, x, tn, ck, w))

def Run(+c: Sh.Code, +l: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(c, Gr.U(l), 0, 0, vs, bs)

# a lane that was free, or showed offers, reads the boards
def Sees(+bw: U32) -> Bool:
  U32.is_ne(U32.and(bw, 29), 0)

def Ends(+h: La.Here, +l: Nat, +f: Bool, +n: Nat, +size: U32, +bw: U32, +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +xs: Xs()) -> Data:
  Hp.Ex(Me.St, z => Hp.Ex(Nat, j => Hp.Ex(Xs(), ws => Gc.And({Run(Pa.Start(), l, W.Vars(n, size), bs) == Some{z} : Maybe<&2, Me.St>}, Gc.And(La.Passes(j, Gr.U(l), z, Me.St{ws, ds}), Gc.And(La.Var(Me.St{ws, ds}, G.Stage(), 9), Gc.And(Decides(h, f, ws, ds), Lo.Seen(Sees(bw), vs, ws, xs))))))))

def Reads(+l: Nat, +two: Nat, +tn: U32, +w: Kn.Words, +ds: Mm.Buffers) -> Data:
  Gc.And({Me.Read(ds, 0, 2) == Some{tn} : Maybe<&2, U32>}, Gc.And({Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, V.All(Kn.Cells(w), Y.Areas(two), At(l, two), ds)))

# the word of the first lane for the class of the lane
def Class.is(+l: Nat, +two: Nat, +ck: U32, +cs: Mm.Buffers) -> Data:
  {Me.Read(cs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(Pe.Top(Gr.U(l)), 1))))) == Some{ck} : Maybe<&2, U32>}

# STATEMENT. b: the bank that the lane reads. u: how many lanes the last dispatch had. xs: the boards. e: the epoch. The lane is 1 + k
def Law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+sp: Fl.Step -> @+r: U32 -> @+e: U32 -> @+kk: Nat -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+n: Nat -> @+size: U32 -> @+two: Nat -> @+x: U32 -> @+tn: U32 -> @+ck: U32 -> @+f: Bool -> @+p: U32 -> @+bw: U32 -> @+w: Kn.Words -> @+b: Bool -> @+u: Nat -> @+xs: Xs() ->
    @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+es: Mm.Buffers -> @+ds: Mm.Buffers -> A.Areas.fine(Y.Areas(two)) -> Gc.Le(2n+k, 64n) -> Gc.Le(2n+k, n) -> {Nat.is_lt(1n+k, W.Wide(n)) == True{} : Bool} -> Gc.Le(W.Wide(n), 64n) -> Gc.Le(u, 64n) -> {U32.xor(Fs.Bank(w), ck) == Me.Bit(b) : U32} -> {Me.Bit(b) == N.Other(r) : U32} ->
      Bt.Slot.is(bs, two, 1n+k, 23n, x) -> {Bt.Hold.go(bs, two, 1n+k, 23n, Op.Clock(W.Wide(n), 1n+k, x)) == Some{cs} : Maybe<&2, Mm.Buffers>} -> Reads(1n+k, two, tn, w, cs) -> Class.is(1n+k, two, ck, cs) ->
        {Run(G.Group.slice(G.Epoch.see()), 1n+k, Banked(n, size, 1n+k, two, x, tn, ck, w), cs) == Some{Me.St{L.Puts(Heard(f, two, e), Banked(n, size, 1n+k, two, x, tn, ck, w)), es}} : Maybe<&2, Me.St>} ->
          Gc.And({Me.Read(es, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Gc.And(S.Link.is(es, two, U32.add(G.At.pieces(), Me.Bit(b)), p), Bt.Slot.is(es, two, 1n+k, Bt.Place(b, 0n), bw))) ->
            {Run(Fs.Echo.code(), 1n+k, Started(n, size, 1n+k, two, x, tn, ck, f, e, p, bw, w), es) == Some{Me.St{Started(n, size, 1n+k, two, x, tn, ck, f, e, p, bw, w), ds}} : Maybe<&2, Me.St>} -> Reads(1n+k, two, tn, w, ds) -> S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), p) -> Bt.Slot.is(ds, two, 1n+k, 47n, e) ->
              Gc.Alt({Sees(bw) == False{} : Bool}, Gc.And(Bt.Slot.is(ds, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)), Gc.And(Bt.Shown(xs, 0n, ds, two, b, e), {List.length(&2, U32, xs) == Nat.min(u, W.Wide(n)) : Nat}))) -> W.Fits(n, size, two, bs) ->
                Ends(Here(g, q, sp, r, e, W.Wide(n), M.Disp{n, size, kk}, 1n+k, w0, most, a, j, bs), 1n+k, f, n, size, bw, Started(n, size, 1n+k, two, x, tn, ck, f, e, p, bw, w), bs, ds, xs)

# Its proof: what it knows
# ------------------------

# in any list that the code of the start makes, so far: where the lane is, and its bank
def is.at(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, f: Bool, +e: U32, w: Kn.Words) -> L.Has.all(V.Un(Fs.Is(l, two, tn, w, U32.xor(Fs.Bank(w), ck)), Y.Areas(two)), L.Puts(Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}, Banked(n, size, l, two, x, tn, ck, w))):
  match f w:
    case True{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))
    case False{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))

def is.next(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, f: Bool, +e: U32, +p: U32, w: Kn.Words) -> L.Has.all(V.Un(Fs.Is(l, two, tn, w, U32.xor(Fs.Bank(w), ck)), Y.Areas(two)), L.Puts(Con{L.Known{G.Piece(), Y.Pages(p)}, Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}}, Banked(n, size, l, two, x, tn, ck, w))):
  match f w:
    case True{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))
    case False{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))

def all(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, f: Bool, +e: U32, +p: U32, +bw: U32, w: Kn.Words) -> L.Has.all(Knows(l, two, tn, f, w, U32.xor(Fs.Bank(w), ck), p, W.Wide(n)), Started(n, size, l, two, x, tn, ck, f, e, p, bw, w)):
  match f w:
    case True{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))
    case False{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))

def not(+l: Nat, +two: Nat, +tn: U32, f: Bool, w: Kn.Words, +b: U32, +p: U32, +nw: Nat) -> L.Sets.not(Knows(l, two, tn, f, w, b, p, nw), Lo.Sets()):
  match f w:
    case True{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))
    case False{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))

def Few(+vs: Xs(), +n: Nat, +size: U32) -> Data:
  K.P2({List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}, Le.Enough(vs))

def few(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, f: Bool, +e: U32, +p: U32, +bw: U32, w: Kn.Words) -> Few(Started(n, size, l, two, x, tn, ck, f, e, p, bw, w), n, size):
  match f w:
    case True{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, {==})
    case False{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, {==})

def few.at(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, f: Bool, +e: U32, +p: U32, w: Kn.Words) -> K.P2(L.Room(L.Puts(Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}, Banked(n, size, l, two, x, tn, ck, w))), L.Room(L.Puts(Con{L.Known{G.Piece(), Y.Pages(p)}, Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}}, Banked(n, size, l, two, x, tn, ck, w)))):
  match f w:
    case True{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, {==})
    case False{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, {==})

def stage(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, f: Bool, +e: U32, +p: U32, +bw: U32, w: Kn.Words) -> K.P2(Bt.Vars.has(Started(n, size, l, two, x, tn, ck, f, e, p, bw, w), G.T(), U32.and(bw, 29)), Bt.Vars.has(Started(n, size, l, two, x, tn, ck, f, e, p, bw, w), G.Stage(), 9)):
  match f w:
    case True{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, {==})
    case False{} Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, {==})

# where the lane is, as the reader of the boards has it
def own(+vs: Xs(), +l: Nat, +two: Nat, +tn: U32, +w: Kn.Words, +b: Bool, +h: L.Has.all(V.Un(Fs.Is(l, two, tn, w, Me.Bit(b)), Y.Areas(two)), vs)) -> L.Has.all(Lo.Own(two, l, b), vs):
  +fs = Fs.Is(l, two, tn, w, Me.Bit(b))
  (Kn.var(vs, two, fs, G.Me(), A.Num{Gr.U(l)}, h, {==}), (Kn.var(vs, two, fs, G.Base(), A.Num{At(l, two)}, h, {==}), ((%Fs.rel(two) : Bt.Vars.has(vs, G.Rel(), _); Kn.var(vs, two, fs, G.Rel(), A.Wrd{1n, 0}, h, {==})), (Kn.var(vs, two, fs, Ma.Two(), A.Num{Gr.U(two)}, h, {==}), (Kn.var(vs, two, fs, G.Bank(), A.Num{Me.Bit(b)}, h, {==}), Unit{})))))

def told(+vs: Xs(), +l: Nat, +two: Nat, +tn: U32, +w: Kn.Words, +b: Bool, +h: L.Has.all(V.Un(Fs.Is(l, two, tn, w, Me.Bit(b)), Y.Areas(two)), vs)) -> L.Has.all(V.Un(Ln.Told.facts(At(l, two), b), Ln.Areas(Y.Halves(two))), vs):
  +fs = Fs.Is(l, two, tn, w, Me.Bit(b))
  (Kn.var(vs, two, fs, G.Rel(), A.Wrd{1n, 0}, h, {==}), (Kn.var(vs, two, fs, G.Base(), A.Num{At(l, two)}, h, {==}), (Kn.var(vs, two, fs, G.Bank(), A.Num{Me.Bit(b)}, h, {==}), Unit{})))

# the word of the pieces
def pieces(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +tn: U32, +w: Kn.Words, +b: Bool, +p: U32, +fi: A.Areas.fine(Y.Areas(two)), +rm: L.Room(vs), +h: L.Has.all(V.Un(Fs.Is(l, two, tn, w, Me.Bit(b)), Y.Areas(two)), vs), +hp: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p)) -> {V.Num(Ln.Told(G.At.pieces()), Gr.U(l), vs, bs) == Some{p} : Maybe<&2, U32>}:
  Ln.told(G.At.pieces(), vs, bs, two, Y.Halves(two), At(l, two), Gr.U(l), b, p, Ln.halves(two), fi, rm, told(vs, l, two, tn, w, b, h), hp)

# its own board
def board(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +bw: U32, +sl: Se.Small(l), +rm: L.Room(vs), +h: L.Has.all(Lo.Own(two, l, b), vs), +hw: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), bw)) -> {V.Num(G.Board(G.V(G.Me()), G.K(0)), Gr.U(l), vs, bs) == Some{bw} : Maybe<&2, U32>}:
  +us = Lo.Own(two, l, b)
  +ex = Mk.X(G.Board(G.V(G.Me()), G.K(0)))
  +at = P.Board(At(l, two), Gr.U(l), two, b, 0)
  %L.selfs(us, vs, h) : {Me.Exp.eval(ex, Gr.U(l), _, bs) == Some{bw} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(ex, Gr.U(l), L.Puts(us, vs), bs), L.Ev(ex, Gr.U(l), us, vs, bs), Some{bw}, L.ev(ex, Gr.U(l), us, vs, bs, rm, {==}),
    Equal.trans(Maybe<&2, U32>, L.Ev(ex, Gr.U(l), us, vs, bs), Me.Read(bs, 0, at), Some{bw}, {==}, P.read.at(bs, at, P.At(l, two, Bt.Place(b, 0n)), bw, P.board(At(l, two), l, two, b, 0n, sl), hw)))

# Its proof: the run
# ------------------

def Bank.is(+w: Kn.Words, +ck: U32, +b: Bool) -> Data:
  {U32.xor(Fs.Bank(w), ck) == Me.Bit(b) : U32}

# Group.start up to the epoch
def banked(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, w: Kn.Words, +cs: Mm.Buffers, +fi: A.Areas.fine(Y.Areas(two)), +ne: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +hc: Class.is(l, two, ck, cs), +c4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +al: V.All(Kn.Cells(w), Y.Areas(two), At(l, two), cs)) ->
    {Run(G.Group.slice(G.Group.start()), l, Op.Vars(n, size, l, two, x, tn), cs) == Run(G.Group.slice(G.Seq(G.Epoch.see(), Y.Reads())), l, Banked(n, size, l, two, x, tn, ck, w), cs) : Maybe<&2, Me.St>}:
  match w al:
    case Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl} al0:
      Fi.lane()(Op.Vars(n, size, l, two, x, tn))(cs)(two)(Gr.U(l))(At(l, two))(Gr.U(l))(tn)(Pe.Top(Gr.U(l)))(pc)(kp)(ax)(sp)(ac)(en)(jo)(se)(rd)(fc)(rp)(bk)(gd)(md)(pk)(cl)(ck)(ne)(hc)((c4, (fi, ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), al0)))))

# what it reads then
def reads(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, +f: Bool, +e: U32, +p: U32, +bw: U32, +w: Kn.Words, +b: Bool, +es: Mm.Buffers, +sl: Se.Small(l), +fi: A.Areas.fine(Y.Areas(two)), +hb: Bank.is(w, ck, b), +hp: S.Link.is(es, two, U32.add(G.At.pieces(), Me.Bit(b)), p), +hw: Bt.Slot.is(es, two, l, Bt.Place(b, 0n), bw),
    rs: K.P2(L.Room(L.Puts(Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}, Banked(n, size, l, two, x, tn, ck, w))), L.Room(L.Puts(Con{L.Known{G.Piece(), Y.Pages(p)}, Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}}, Banked(n, size, l, two, x, tn, ck, w))))) ->
    {Run(G.Group.slice(Y.Reads()), l, L.Puts(Heard(f, two, e), Banked(n, size, l, two, x, tn, ck, w)), es) == Run(G.Group.slice(Y.Rest()), l, Started(n, size, l, two, x, tn, ck, f, e, p, bw, w), es) : Maybe<&2, Me.St>}:
  match rs:
    case (+r1, +r2):
      +v0 = Banked(n, size, l, two, x, tn, ck, w)
      +v1 = L.Puts(Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}, v0)
      +v2 = L.Puts(Con{L.Known{G.Piece(), Y.Pages(p)}, Con{L.Known{G.Mode(), G.Mode.none()}, Heard(f, two, e)}}, v0)
      +h1 = {(%hb : L.Has.all(V.Un(Fs.Is(l, two, tn, w, _), Y.Areas(two)), v1); is.at(n, size, l, two, x, tn, ck, f, e, w)) : L.Has.all(V.Un(Fs.Is(l, two, tn, w, Me.Bit(b)), Y.Areas(two)), v1)}
      +h2 = {(%hb : L.Has.all(V.Un(Fs.Is(l, two, tn, w, _), Y.Areas(two)), v2); is.next(n, size, l, two, x, tn, ck, f, e, p, w)) : L.Has.all(V.Un(Fs.Is(l, two, tn, w, Me.Bit(b)), Y.Areas(two)), v2)}
      Fi.then()(L.Puts(Heard(f, two, e), v0))(es)(Gr.U(l))(p)(bw)(pieces(v1, es, l, two, tn, w, b, p, fi, r1, h1, hp))(board(v2, es, l, two, b, bw, sl, r2, own(v2, l, two, tn, w, b, h2), hw))

def Told.is(+two: Nat, +l: Nat, +b: Bool, +p: U32, +bw: U32, +es: Mm.Buffers) -> Data:
  Gc.And({Me.Read(es, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Gc.And(S.Link.is(es, two, U32.add(G.At.pieces(), Me.Bit(b)), p), Bt.Slot.is(es, two, l, Bt.Place(b, 0n), bw)))

def Fresh.run(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, +f: Bool, +e: U32, +w: Kn.Words, +cs: Mm.Buffers, +es: Mm.Buffers) -> Data:
  {Run(G.Group.slice(G.Epoch.see()), l, Banked(n, size, l, two, x, tn, ck, w), cs) == Some{Me.St{L.Puts(Heard(f, two, e), Banked(n, size, l, two, x, tn, ck, w)), es}} : Maybe<&2, Me.St>}

def Echo.run(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, +f: Bool, +e: U32, +p: U32, +bw: U32, +w: Kn.Words, +es: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  {Run(Fs.Echo.code(), l, Started(n, size, l, two, x, tn, ck, f, e, p, bw, w), es) == Some{Me.St{Started(n, size, l, two, x, tn, ck, f, e, p, bw, w), ds}} : Maybe<&2, Me.St>}

def run(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32, +ck: U32, +f: Bool, +e: U32, +p: U32, +bw: U32, +w: Kn.Words, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +es: Mm.Buffers, +ds: Mm.Buffers, +sl: Se.Small(l), +l64: Gc.Le(1n+l, 64n), +ln: Gc.Le(1n+l, n), +ne: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)),
    +hw: {Nat.is_lt(l, W.Wide(n)) == True{} : Bool}, +hb: Bank.is(w, ck, b), +hx: Bt.Slot.is(bs, two, l, 23n, x), +go: {Bt.Hold.go(bs, two, l, 23n, Op.Clock(W.Wide(n), l, x)) == Some{cs} : Maybe<&2, Mm.Buffers>}, +hc: Class.is(l, two, ck, cs), +fr: Fresh.run(n, size, l, two, x, tn, ck, f, e, w, cs, es), +ec: Echo.run(n, size, l, two, x, tn, ck, f, e, p, bw, w, es, ds),
    rc: Reads(l, two, tn, w, cs), td: Told.is(two, l, b, p, bw, es), ft: W.Fits(n, size, two, bs)) -> {Run(Pa.Start(), l, W.Vars(n, size), bs) == Run(Lo.Code(), l, Started(n, size, l, two, x, tn, ck, f, e, p, bw, w), ds) : Maybe<&2, Me.St>}:
  match rc td:
    case Tuple{+c2, (+c4, +al)} Tuple{_, (+hp, +ho)}:
      +v1 = Op.Vars(n, size, l, two, x, tn)
      +v2 = Banked(n, size, l, two, x, tn, ck, w)
      +v3 = L.Puts(Heard(f, two, e), v2)
      +v4 = Started(n, size, l, two, x, tn, ck, f, e, p, bw, w)
      +c1 = G.Group.slice(G.Group.start())
      +ce = G.Group.slice(G.Seq(G.Epoch.see(), Y.Reads()))
      +cr = G.Group.slice(Y.Reads())
      +cq = G.Group.slice(Y.Rest())
      +end = Run(Lo.Code(), l, v4, ds)
      Equal.trans(Maybe<&2, Me.St>, Run(Pa.Start(), l, W.Vars(n, size), bs), Run(c1, l, v1, cs), end, Op.opens()(n)(size)(two)(l)(x)(tn)(bs)(cs)(l64)(ln)(hw)(ft)(c4)(c2)(hx)(go),
        Equal.trans(Maybe<&2, Me.St>, Run(c1, l, v1, cs), Run(ce, l, v2, cs), end, banked(n, size, l, two, x, tn, ck, w, cs, fi, ne, hc, c4, al),
          Equal.trans(Maybe<&2, Me.St>, Run(ce, l, v2, cs), Run(cr, l, v3, es), end, L.seq(G.Group.slice(G.Epoch.see()), cr, Gr.U(l), v2, cs, v3, es, fr),
            Equal.trans(Maybe<&2, Me.St>, Run(cr, l, v3, es), Run(cq, l, v4, es), end, reads(n, size, l, two, x, tn, ck, f, e, p, bw, w, b, es, sl, fi, hb, hp, ho, few.at(n, size, l, two, x, tn, ck, f, e, p, w)),
              L.seq(Fs.Echo.code(), Lo.Code(), Gr.U(l), v4, es, v4, ds, ec)))))

def ends(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +kk: Nat, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +n: Nat, +size: U32, +two: Nat, +tn: U32, +f: Bool, +p: U32, +bw: U32, +w: Kn.Words, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +xs: Xs(), +sl: Se.Small(1n+k), +fi: A.Areas.fine(Y.Areas(two)), +hr: {Me.Bit(b) == N.Other(r) : U32},
    +rn: {Run(Pa.Start(), 1n+k, W.Vars(n, size), bs) == Run(Lo.Code(), 1n+k, vs, ds) : Maybe<&2, Me.St>}, +ln: {List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}, +hp: S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), p), +rd: Reads(1n+k, two, tn, w, ds), o: Lo.Ends(Sees(bw), 1n+k, vs, ds, xs, Knows(1n+k, two, tn, f, w, Me.Bit(b), p, W.Wide(n)))) ->
      Ends(Here(g, q, sp, r, e, W.Wide(n), M.Disp{n, size, kk}, 1n+k, w0, most, a, j, bs), 1n+k, f, n, size, bw, vs, bs, ds, xs):
  match rd o:
    case Tuple{+c2, (+c4, +al)} Tuple{+us, (+i, (+ws, (go, (ps, ((+rm, +n1), (+has, (st, se)))))))}:
      +l = {1n+k : Nat}
      +rs = Y.Areas(two)
      +si = Fs.first(V.Un(Fs.Is(l, two, tn, w, Me.Bit(b)), rs), L.And.more(V.Un(Kn.Early(Gr.U(l), w), rs), L.And.more(V.Un(Loads(f, w), rs), Last(p, W.Wide(n)))), ws, has)
      (Me.St{us, ds}, (i, (ws, (Equal.trans(Maybe<&2, Me.St>, Run(Pa.Start(), l, W.Vars(n, size), bs), Run(Lo.Code(), l, vs, ds), Some{Me.St{us, ds}}, rn, go), (ps, (st,
        (decides(g, q, sp, r, e, W.Wide(n), M.Disp{n, size, kk}, k, w0, most, a, j, bs, two, tn, f, w, Me.Bit(b), p, ws, ds, sl, c2, c4, fi, rm, al, hr, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, W.Vars(n, size)), n1, ln), pieces(ws, ds, l, two, tn, w, b, p, fi, rm, si, hp), has), se)))))))

def number(+l: Nat, +two: Nat, +tn: U32, +f: Bool, +w: Kn.Words, +b: U32, +p: U32, +nw: Nat, +vs: Xs(), +h: L.Has.all(Knows(l, two, tn, f, w, b, p, nw), vs)) -> Bt.Vars.has(vs, G.Vars(), Gr.U(nw)):
  +rs = Y.Areas(two)
  +k3 = Last(p, nw)
  +k2 = L.And.more(V.Un(Loads(f, w), rs), k3)
  +k1 = L.And.more(V.Un(Kn.Early(Gr.U(l), w), rs), k2)
  Fs.vars(vs, nw, after(p, nw, vs, Fs.then(V.Un(Loads(f, w), rs), k3, vs, Fs.then(V.Un(Kn.Early(Gr.U(l), w), rs), k2, vs, Fs.then(V.Un(Fs.Is(l, two, tn, w, b), rs), k1, vs, h)))))

def knows(+vs: Xs(), +ds: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +rm: L.Room(vs), +ep: Bt.Slot.is(ds, two, l, 47n, e), h: L.Has.all(Lo.Own(two, l, b), vs)) -> Bt.Knows(vs, ds, two, l, b, e):
  match h:
    case (a1, (a2, (a3, (a4, (a5, _))))):
      (rm, (a1, (a2, (a3, (a4, (a5, ep))))))

def looks(+l: Nat, +two: Nat, +tn: U32, +f: Bool, +w: Kn.Words, +b: Bool, +e: U32, +p: U32, +bw: U32, +nw: Nat, +u: Nat, +vs: Xs(), +ds: Mm.Buffers, +xs: Xs(), +w64: Gc.Le(nw, 64n), +u64: Gc.Le(u, 64n), +en: Le.Enough(vs), +ep: Bt.Slot.is(ds, two, l, 47n, e), +h: L.Has.all(Knows(l, two, tn, f, w, Me.Bit(b), p, nw), vs), st: K.P2(Bt.Vars.has(vs, G.T(), U32.and(bw, 29)), Bt.Vars.has(vs, G.Stage(), 9)),
    o: Gc.Alt({Sees(bw) == False{} : Bool}, Gc.And(Bt.Slot.is(ds, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)), Gc.And(Bt.Shown(xs, 0n, ds, two, b, e), {List.length(&2, U32, xs) == Nat.min(u, nw) : Nat})))) -> Lo.Ends(Sees(bw), l, vs, ds, xs, Knows(l, two, tn, f, w, Me.Bit(b), p, nw)):
  match st:
    case (+ht, +hs):
      +rs = Y.Areas(two)
      +fs = Fs.Is(l, two, tn, w, Me.Bit(b))
      +si = Fs.first(V.Un(fs, rs), L.And.more(V.Un(Kn.Early(Gr.U(l), w), rs), L.And.more(V.Un(Loads(f, w), rs), Last(p, nw))), vs, h)
      Lo.looks()(vs)(ds)(two)(l)(b)(e)(nw)(u)(U32.and(bw, 29))(Sees(bw))(xs)(Knows(l, two, tn, f, w, Me.Bit(b), p, nw))(en)(w64)(u64)(knows(vs, ds, l, two, b, e, Le.room(vs, en), ep, own(vs, l, two, tn, w, b, si)))(number(l, two, tn, f, w, Me.Bit(b), p, nw, vs, h))(Kn.var(vs, two, fs, Ma.Run(), A.Num{1}, si, {==}))(hs)(ht)({==})(o)(h)(not(l, two, tn, f, w, Me.Bit(b), p, nw))

def small(+l: Nat, +h: Gc.Le(1n+l, 64n)) -> Se.Small(l):
  K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), h), {==})

def starts() -> Law():
  +g => +q => +sp => +r => +e => +kk => +k => +w0 => +most => +a => +j => +n => +size => +two => +x => +tn => +ck => +f => +p => +bw => +w => +b => +u => +xs => +bs => +cs => +es => +ds => +fi => +l64 => +ln => +hw => +w64 => +u64 => +hb => +hr => +hx => +go => +rc => +hc => +fr => +td => +ec => +rd => +hp => +ep => o => ft =>
    (+l = {1n+k : Nat};
     +vs = Started(n, size, l, two, x, tn, ck, f, e, p, bw, w);
     +fw = few(n, size, l, two, x, tn, ck, f, e, p, bw, w);
     +le = K.p2.fst({List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}, Le.Enough(vs), fw);
     +en = K.p2.snd({List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}, Le.Enough(vs), fw);
     +sl = small(l, l64);
     +has = {(%hb : L.Has.all(Knows(l, two, tn, f, w, _, p, W.Wide(n)), vs); all(n, size, l, two, x, tn, ck, f, e, p, bw, w)) : L.Has.all(Knows(l, two, tn, f, w, Me.Bit(b), p, W.Wide(n)), vs)};
     ends(g, q, sp, r, e, kk, k, w0, most, a, j, n, size, two, tn, f, p, bw, w, b, vs, bs, ds, xs, sl, fi, hr, run(n, size, l, two, x, tn, ck, f, e, p, bw, w, b, bs, cs, es, ds, sl, l64, ln, Sa.me.yes(k, Sa.lane.fits(l, l64)), fi, hw, hb, hx, go, hc, fr, ec, rc, td, ft), le, hp, rd,
       looks(l, two, tn, f, w, b, e, p, bw, W.Wide(n), u, vs, ds, xs, w64, u64, en, ep, has, stage(n, size, l, two, x, tn, ck, f, e, p, bw, w), o)))
