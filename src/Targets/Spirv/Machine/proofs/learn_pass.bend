# The first lane walks down its stack: its passes
# ===============================================
#
# Learn.pass of ../group.bend is four steps and a question. LEMMA walk: the passes come to the end of the walk. Either the turns were not enough (Cut), and the lane has no entries, or it noted all forks: then it has as
# many entries as there are forks, and at most 24, in the memory All.noted of learn_walk.bend.

import Base
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_out.bend as Po
import ./park_back.bend as Bk
import ./park_round.bend as Ro
import ./sure.bend as Su
import ./park_show.bend as Sw
import ./park_turn.bend as Tu
import ./park_among.bend as Am
import ./learn_step.bend as Ls
import ./learn_walk.bend as Lw

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# The text
# --------

def Less() -> Sh.Code:
  Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End())

def Again() -> Sh.Code:
  Ma.Let(G.J(), G.K(1), Ma.Let(G.CL(), G.V(G.KL()), Ma.Let(G.CH(), G.V(G.KH()), Ma.End())))

def Turn() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.J()), G.K(0)), Ma.Ne(G.V(G.KF()), G.K(0)))

def Deep() -> Sh.Code:
  Sh.Code.if{G.V(Ma.Left()), Less(), G.Learn.end(G.K(0)), Ma.End()}

def Over() -> Sh.Code:
  Sh.Code.if{Turn(), Again(), G.Learn.end(G.V(G.Ent())), Ma.End()}

def Asks() -> Sh.Code:
  Sh.Code.if{Ls.More(), Deep(), Over(), Ma.End()}

def pass.is() -> {G.Learn.pass() == Sh.Code.if{Sh.Exp.k{1}, Lw.Steps(4n), Ma.End(), Asks()} : Sh.Code}:
  {==}

# What the lane keeps in its walk
# -------------------------------

# more: other variables that it keeps. kl, kh: the frame of its jump
def Base(+kl: U32, +kh: U32, +more: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Stage(), 12}, Con{Le.Known{Ma.Run(), 1}, Con{Le.Known{G.KL(), kl}, Con{Le.Known{G.KH(), kh}, more}}}}

def Keeps(+l: U32, +kl: U32, +kh: U32, +more: Le.Sets()) -> Le.Sets():
  Con{Le.Known{Ma.Left(), l}, Base(kl, kh, more)}

def Loose(+more: Le.Sets()) -> Data:
  K.P2(Ls.Free(more), K.P2(Ls.Apart(more, G.J()), Ls.Apart(more, Ma.Left())))

def free.of(+l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), h: Loose(more)) -> Ls.Free(Keeps(l, kl, kh, more)):
  (((a, (b, c)), (d, (e, f))), _) = h
  ((a, (b, c)), (d, (e, f)))

def apart.left(+kl: U32, +kh: U32, +more: Le.Sets(), h: Loose(more)) -> Ls.Apart(Base(kl, kh, more), Ma.Left()):
  (_, (_, x)) = h
  x

# the walk, with l turns left
def At(+noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  Lw.Walks(noting, Keeps(l, kl, kh, more), b, r, total, w, fs, vs, v)

# A pass
# ------

# the pass comes to the code q with the variables ws and the buffers d
def Comes(+q: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers) -> Data:
  {Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Me.Code.run(q, n, 0, 0, ws, d) : Maybe<&2, Me.St>}

def four.run(+n: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, e: {Me.Code.run(Lw.Steps(4n), n, 0, 0, vs, v) == Some{Me.St{ws, d}} : Maybe<&2, Me.St>}) -> Comes(Asks(), n, vs, v, ws, d):
  Le.seq(Lw.Steps(4n), Asks(), n, vs, v, ws, d, e)

def on.of(+p: Nat, +h: U32, +fork: Bool, +rest: Ls.Frames(), +cl: U32, +ch: U32, +r: Nat, +v: Mm.Buffers, s: Ls.Stack(Con{Ls.Frame{p, h, fork}, rest}, cl, ch, r, v)) -> Ls.On(cl, ch):
  ((_, o), _) = s
  o

def left.of(+noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +c: Nat, +e: Nat, h: Ls.Walking(Keeps(l, kl, kh, more), vs, cl, ch, noting, c, e)) -> K.P2(Ps.Held(vs, Ma.Left(), l), K.P2(Le.Has.all(Base(kl, kh, more), vs), Le.Room(vs))):
  (((h1, h2), r), _) = h
  (h1, (h2, r))

# there are more frames
def deep.at(+n: U32, +noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +p: Nat, +h: U32, +fork: Bool, +rest: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +f: Comes(Asks(), n, vs, v, ws, d), k: At(noting, l, kl, kh, more, b, r, total, w, Con{Ls.Frame{p, h, fork}, rest}, ws, d)) -> Comes(Deep(), n, vs, v, ws, d):
  (+cl, (+ch, (+c, (+e, ((+wk, +st), _))))) = k
  +hd = {Lw.cl.of(Keeps(l, kl, kh, more), ws, cl, ch, noting, c, e, Ls.walking.now(Keeps(l, kl, kh, more), ws, cl, ch, noting, c, e, wk)) : K.P2(Ps.Held(ws, G.CL(), cl), Ps.Held(ws, G.CH(), ch))}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v), Me.Code.run(Asks(), n, 0, 0, ws, d), Me.Code.run(Deep(), n, 0, 0, ws, d), f,
    Pw.way(Ls.More(), Deep(), Over(), n, ws, d, 1, True{}, Ls.more.on(n, ws, d, cl, ch, K.p2.fst(Ps.Held(ws, G.CL(), cl), Ps.Held(ws, G.CH(), ch), hd), K.p2.snd(Ps.Held(ws, G.CL(), cl), Ps.Held(ws, G.CH(), ch), hd), on.of(p, h, fork, rest, cl, ch, r, d, st)), {==}))

# and none
def over.at(+n: U32, +noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +f: Comes(Asks(), n, vs, v, ws, d), k: At(noting, l, kl, kh, more, b, r, total, w, Nil{}, ws, d)) -> Comes(Over(), n, vs, v, ws, d):
  (+cl, (+ch, (+c, (+e, ((+wk, +st), _))))) = k
  +hd = {Lw.cl.of(Keeps(l, kl, kh, more), ws, cl, ch, noting, c, e, Ls.walking.now(Keeps(l, kl, kh, more), ws, cl, ch, noting, c, e, wk)) : K.P2(Ps.Held(ws, G.CL(), cl), Ps.Held(ws, G.CH(), ch))}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v), Me.Code.run(Asks(), n, 0, 0, ws, d), Me.Code.run(Over(), n, 0, 0, ws, d), f,
    Pw.way(Ls.More(), Deep(), Over(), n, ws, d, 0, False{}, Ls.more.off(n, ws, d, cl, ch, K.p2.fst(Ps.Held(ws, G.CL(), cl), Ps.Held(ws, G.CH(), ch), hd), K.p2.snd(Ps.Held(ws, G.CL(), cl), Ps.Held(ws, G.CH(), ch), hd), st), {==}))

# one turn less
def less.walks(+noting: Bool, +l: U32, +x: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +ws: Vals(), +cl: U32, +ch: U32, +c: Nat, +e: Nat, wk: Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, noting, c, e)) -> Ls.Walking(Keeps(x, kl, kh, more), Me.With(U32, ws, Ma.Left(), 0, x), cl, ch, noting, c, e):
  (((_, +hb), +rv), (+h1, (+h2, (+h3, (+h4, (+h5, _)))))) = wk
  (((Ls.held.new(ws, Ma.Left(), x, rv, {==}), Am.has.set(Base(kl, kh, more), ws, Ma.Left(), x, apart.left(kl, kh, more, ho), hb)), Ls.room.set(ws, Ma.Left(), x, rv)),
    Le.looks(Ls.Now(cl, ch, noting, c, e), [Le.Known{Ma.Left(), x}], ws, rv, {==}, (h1, (h2, (h3, (h4, (h5, Unit{})))))))

def less.at(+n: U32, +noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +nl: {U32.is_ne(l, 0) == True{} : Bool}, +f: Comes(Deep(), n, vs, v, ws, d), k: At(noting, l, kl, kh, more, b, r, total, w, fs, ws, d)) ->
  K.P2({Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{Me.With(U32, ws, Ma.Left(), 0, U32.sub(l, 1)), d}} : Maybe<&2, Me.St>}, At(noting, U32.sub(l, 1), kl, kh, more, b, r, total, w, fs, Me.With(U32, ws, Ma.Left(), 0, U32.sub(l, 1)), d)):
  (+cl, (+ch, (+c, (+e, ((+wk, +st), +rest))))) = k
  +x = U32.sub(l, 1)
  +hl = {K.p2.fst(Ps.Held(ws, Ma.Left(), l), K.P2(Le.Has.all(Base(kl, kh, more), ws), Le.Room(ws)), left.of(noting, l, kl, kh, more, ws, cl, ch, c, e, wk)) : Ps.Held(ws, Ma.Left(), l)}
  (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v), Me.Code.run(Deep(), n, 0, 0, ws, d), Some{Me.St{Me.With(U32, ws, Ma.Left(), 0, x), d}}, f,
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Deep(), n, 0, 0, ws, d), Me.Code.run(Less(), n, 0, 0, ws, d), Some{Me.St{Me.With(U32, ws, Ma.Left(), 0, x), d}}, Pw.way(G.V(Ma.Left()), Less(), G.Learn.end(G.K(0)), n, ws, d, l, True{}, hl, nl),
        Tu.set.of(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End(), n, ws, d, x, Pw.op(Sh.Bin.sub{}, G.V(Ma.Left()), G.K(1), n, ws, d, l, 1, x, hl, {==}, {==})))),
    (cl, (ch, (c, (e, ((less.walks(noting, l, x, kl, kh, more, ho, ws, cl, ch, c, e, wk), st), rest))))))

# no turn is left: the walk ends without entries
def cut.at(+n: U32, +noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +nl: {U32.is_ne(l, 0) == False{} : Bool}, +f: Comes(Deep(), n, vs, v, ws, d), k: At(noting, l, kl, kh, more, b, r, total, w, fs, ws, d)) -> Comes(G.Learn.end(G.K(0)), n, vs, v, ws, d):
  (+cl, (+ch, (+c, (+e, ((+wk, _), _))))) = k
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v), Me.Code.run(Deep(), n, 0, 0, ws, d), Me.Code.run(G.Learn.end(G.K(0)), n, 0, 0, ws, d), f,
    Pw.way(G.V(Ma.Left()), Less(), G.Learn.end(G.K(0)), n, ws, d, l, False{}, K.p2.fst(Ps.Held(ws, Ma.Left(), l), K.P2(Le.Has.all(Base(kl, kh, more), ws), Le.Room(ws)), left.of(noting, l, kl, kh, more, ws, cl, ch, c, e, wk)), nl))

# The last frame was there
# ------------------------

# whether the lane goes back to the first frame
def turn.at(+n: U32, +noting: Bool, +us: Le.Sets(), +cl: U32, +ch: U32, +c: Nat, +e: Nat, +ws: Vals(), +d: Mm.Buffers, wk: Ls.Walking(us, ws, cl, ch, noting, c, e)) -> {Me.Exp.eval(Turn(), n, ws, d) == Some{U32.and(Me.Bit(U32.is_eq(Ls.Times(noting), 0)), Me.Bit(U32.is_ne(Gr.U(c), 0)))} : MU()}:
  (_, (_, (_, (+h3, (+h4, _))))) = wk
  +a = Me.Bit(U32.is_eq(Ls.Times(noting), 0))
  +b = Me.Bit(U32.is_ne(Gr.U(c), 0))
  Pw.op(Sh.Bin.and{}, Ma.Eq(G.V(G.J()), G.K(0)), Ma.Ne(G.V(G.KF()), G.K(0)), n, ws, d, a, b, U32.and(a, b), Pw.op(Sh.Bin.eq{}, G.V(G.J()), G.K(0), n, ws, d, Ls.Times(noting), 0, a, h3, {==}, {==}), Pw.op(Sh.Bin.ne{}, G.V(G.KF()), G.K(0), n, ws, d, Gr.U(c), 0, b, h4, {==}, {==}), {==})

def and.zero(b: Bool) -> {U32.is_ne(U32.and(0, Me.Bit(b)), 0) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# what the walk found: total forks, noted in the memory w
def Found(+l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +total: Nat, +w: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers) -> Data:
  K.P2(K.P2(Le.Has.all(Con{Le.Known{G.Ent(), Gr.U(Lw.Few(total))}, Keeps(l, kl, kh, more)}, ws), Le.Room(ws)), {d == w : Mm.Buffers})

def ent.of(+us: Le.Sets(), +cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat, +f: Nat, +ee: {e == f : Nat}, +ws: Vals(), h: Ls.Walking(us, ws, cl, ch, noting, c, e)) -> K.P2(Le.Has.all(Con{Le.Known{G.Ent(), Gr.U(f)}, us}, ws), Le.Room(ws)):
  ((hu, r), (_, (_, (_, (_, (h5, _)))))) = h
  (((%ee : Ps.Held(ws, G.Ent(), Gr.U(_)); h5), hu), r)

def over.end(+n: U32, +c: U32, +x: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +f: Comes(Over(), n, vs, v, ws, d), +e: {Me.Exp.eval(Turn(), n, ws, d) == Some{x} : MU()}, +z: {U32.is_ne(x, 0) == False{} : Bool}) -> Comes(G.Learn.end(G.V(G.Ent())), n, vs, v, ws, d):
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v), Me.Code.run(Over(), n, 0, 0, ws, d), Me.Code.run(G.Learn.end(G.V(G.Ent())), n, 0, 0, ws, d), f, Pw.way(Turn(), Again(), G.Learn.end(G.V(G.Ent())), n, ws, d, x, False{}, e, z))

# the forks are noted
def noted.end(+n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +f: Comes(Over(), n, vs, v, ws, d), k: At(True{}, l, kl, kh, more, b, r, total, w, Nil{}, ws, d)) -> K.P2(Comes(G.Learn.end(G.V(G.Ent())), n, vs, v, ws, d), Found(l, kl, kh, more, total, w, ws, d)):
  (+cl, (+ch, (+c, (+e, ((+wk, _), (_, ((_, +ee), ev))))))) = k
  +y = Me.Bit(U32.is_ne(Gr.U(c), 0))
  (over.end(n, 0, U32.and(0, y), vs, v, ws, d, f, turn.at(n, True{}, Keeps(l, kl, kh, more), cl, ch, c, e, ws, d, wk), and.zero(U32.is_ne(Gr.U(c), 0))),
    (ent.of(Keeps(l, kl, kh, more), cl, ch, True{}, c, e, Lw.Few(total), Equal.trans(Nat, e, Nat.add(e, 0n), Lw.Few(total), Equal.sym(Nat, Nat.add(e, 0n), e, K.add.zero(e)), ee), ws, wk), ev))

def ne.zero(+t: Nat, +ft: Pc.Fits(1n+t)) -> {U32.is_ne(Gr.U(1n+t), 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(Gr.U(1n+t), Gr.U(0n)), False{}, Pp.other.word(1n+t, 0n, ft, {==}, {==})) : {Bool.not(_) == True{} : Bool}
  {==}

# the lane goes back to the first frame, to note the forks
def back.vars(+ws: Vals(), +kl: U32, +kh: U32) -> Vals():
  Me.With(U32, Me.With(U32, Me.With(U32, ws, G.J(), 0, 1), G.CL(), 0, kl), G.CH(), 0, kh)

def back.run(+n: U32, +kl: U32, +kh: U32, +ws: Vals(), +d: Mm.Buffers, +h1: Ps.Held(ws, G.KL(), kl), +h2: Ps.Held(ws, G.KH(), kh)) -> {Me.Code.run(Again(), n, 0, 0, ws, d) == Some{Me.St{back.vars(ws, kl, kh), d}} : Maybe<&2, Me.St>}:
  +w1 = Me.With(U32, ws, G.J(), 0, 1)
  +w2 = Me.With(U32, w1, G.CL(), 0, kl)
  +c2 = Ma.Let(G.CL(), G.V(G.KL()), Ma.Let(G.CH(), G.V(G.KH()), Ma.End()))
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Again(), n, 0, 0, ws, d), Me.Code.run(c2, n, 0, 0, w1, d), Some{Me.St{back.vars(ws, kl, kh), d}}, Tu.set.of(G.J(), G.K(1), c2, n, ws, d, 1, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c2, n, 0, 0, w1, d), Me.Code.run(Ma.Let(G.CH(), G.V(G.KH()), Ma.End()), n, 0, 0, w2, d), Some{Me.St{back.vars(ws, kl, kh), d}}, Tu.set.of(G.CL(), G.V(G.KL()), Ma.Let(G.CH(), G.V(G.KH()), Ma.End()), n, w1, d, kl, Ps.held.other(ws, G.J(), G.KL(), kl, 1, {==}, h1)),
      Tu.set.of(G.CH(), G.V(G.KH()), Ma.End(), n, w2, d, kh, Ps.held.other(w1, G.CL(), G.KH(), kh, kl, {==}, Ps.held.other(ws, G.J(), G.KH(), kh, 1, {==}, h2)))))

def loose.of(+more: Le.Sets(), h: Loose(more)) -> K.P2(Ls.Apart(more, G.J()), K.P2(Ls.Apart(more, G.CL()), Ls.Apart(more, G.CH()))):
  (((_, (b, c)), _), (j, _)) = h
  (j, (b, c))

def keys.of(+l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ws: Vals(), +cl: U32, +ch: U32, +c: Nat, h: Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, False{}, c, 0n)) -> K.P2(Ps.Held(ws, G.KL(), kl), Ps.Held(ws, G.KH(), kh)):
  (((_, (_, (_, (h1, (h2, _))))), _), _) = h
  (h1, h2)

def back.walks(+l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +cl: U32, +ch: U32, +c: Nat, +ws: Vals(), h: Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, False{}, c, 0n)) -> Ls.Walking(Keeps(l, kl, kh, more), back.vars(ws, kl, kh), kl, kh, True{}, c, 0n):
  ((+hu, +rv), (_, (_, (_, (+h4, (+h5, _)))))) = h
  +us = Keeps(l, kl, kh, more)
  +w1 = Me.With(U32, ws, G.J(), 0, 1)
  +w2 = Me.With(U32, w1, G.CL(), 0, kl)
  +oo = {loose.of(more, ho) : K.P2(Ls.Apart(more, G.J()), K.P2(Ls.Apart(more, G.CL()), Ls.Apart(more, G.CH())))}
  +o1 = {K.p2.fst(Ls.Apart(more, G.J()), K.P2(Ls.Apart(more, G.CL()), Ls.Apart(more, G.CH())), oo) : Ls.Apart(more, G.J())}
  +o2 = {K.p2.snd(Ls.Apart(more, G.J()), K.P2(Ls.Apart(more, G.CL()), Ls.Apart(more, G.CH())), oo) : K.P2(Ls.Apart(more, G.CL()), Ls.Apart(more, G.CH()))}
  (Ls.now.set(w2, G.CH(), kh, us, K.p2.snd(Ls.Apart(more, G.CL()), Ls.Apart(more, G.CH()), o2), Ls.now.set(w1, G.CL(), kl, us, K.p2.fst(Ls.Apart(more, G.CL()), Ls.Apart(more, G.CH()), o2), Ls.now.set(ws, G.J(), 1, us, o1, (hu, rv)))),
    Le.looks(Ls.Now(kl, kh, True{}, c, 0n), [Le.Known{G.CH(), kh}, Le.Known{G.CL(), kl}, Le.Known{G.J(), 1}], ws, rv, {==}, ({==}, ({==}, ({==}, (h4, (h5, Unit{})))))))

# counted: total is not 0. fs: the frames from the first one on
def counted.back(+n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +t: Nat, +v0: Mm.Buffers, +fs: Ls.Frames(), +ef: {Ls.Forks(fs) == 1n+t : Nat}, +s0: Ls.Stack(fs, kl, kh, r, v0), +ft: Pc.Fits(1n+t), +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +f: Comes(Over(), n, vs, v, ws, d), k: At(False{}, l, kl, kh, more, b, r, 1n+t, v0, Nil{}, ws, d)) ->
  K.P2({Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{back.vars(ws, kl, kh), d}} : Maybe<&2, Me.St>}, At(True{}, l, kl, kh, more, b, r, 1n+t, Lw.All.noted(fs, r, v0), fs, back.vars(ws, kl, kh), d)):
  (+cl, (+ch, (+c, (+e, ((+wk, _), ((+g, _), ((+ec, +ee), +ev))))))) = k
  +c1 = {Equal.trans(Nat, c, Nat.add(c, 0n), 1n+t, Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)), ec) : {c == 1n+t : Nat}}
  +w0 = {(%ee : Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, False{}, c, _); wk) : Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, False{}, c, 0n)}
  +w1 = {(%c1 : Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, False{}, _, 0n); w0) : Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, False{}, 1n+t, 0n)}
  +hk = {keys.of(l, kl, kh, more, ws, cl, ch, 1n+t, w1) : K.P2(Ps.Held(ws, G.KL(), kl), Ps.Held(ws, G.KH(), kh))}
  (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v), Me.Code.run(Over(), n, 0, 0, ws, d), Some{Me.St{back.vars(ws, kl, kh), d}}, f,
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Over(), n, 0, 0, ws, d), Me.Code.run(Again(), n, 0, 0, ws, d), Some{Me.St{back.vars(ws, kl, kh), d}},
        Pw.way(Turn(), Again(), G.Learn.end(G.V(G.Ent())), n, ws, d, U32.and(1, Me.Bit(U32.is_ne(Gr.U(1n+t), 0))), True{}, turn.at(n, False{}, Keeps(l, kl, kh, more), cl, ch, 1n+t, 0n, ws, d, w1), (%Equal.sym(Bool, U32.is_ne(Gr.U(1n+t), 0), True{}, ne.zero(t, ft)) : {U32.is_ne(U32.and(1, Me.Bit(_)), 0) == True{} : Bool}; {==})),
        back.run(n, kl, kh, ws, d, K.p2.fst(Ps.Held(ws, G.KL(), kl), Ps.Held(ws, G.KH(), kh), hk), K.p2.snd(Ps.Held(ws, G.KL(), kl), Ps.Held(ws, G.KH(), kh), hk)))),
    (kl, (kh, (1n+t, (0n, ((back.walks(l, kl, kh, more, ho, cl, ch, 1n+t, ws, w1), (%Equal.sym(Mm.Buffers, d, v0, ev) : Ls.Stack(fs, kl, kh, r, _); s0)), ((g, (%Equal.sym(Nat, Ls.Forks(fs), 1n+t, ef) : Li.Le(_, 1n+t); K.le.refl(1n+t))),
      ((Equal.sym(Nat, Ls.Forks(fs), 1n+t, ef), Equal.cong(Nat, Nat, z => Lw.Few(z), Ls.Forks(fs), 1n+t, ef)), Equal.cong(Mm.Buffers, Mm.Buffers, z => Lw.All.noted(fs, r, z), d, v0, ev)))))))))

# counted: there is no fork
def none.end(+n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +v0: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +f: Comes(Over(), n, vs, v, ws, d), k: At(False{}, l, kl, kh, more, b, r, 0n, v0, Nil{}, ws, d)) -> K.P2(Comes(G.Learn.end(G.V(G.Ent())), n, vs, v, ws, d), Found(l, kl, kh, more, 0n, v0, ws, d)):
  (+cl, (+ch, (+c, (+e, ((+wk, _), (_, ((+ec, +ee), ev))))))) = k
  +c1 = {Equal.trans(Nat, c, Nat.add(c, 0n), 0n, Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)), ec) : {c == 0n : Nat}}
  +w1 = {(%c1 : Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, False{}, _, e); wk) : Ls.Walking(Keeps(l, kl, kh, more), ws, cl, ch, False{}, 0n, e)}
  (over.end(n, 0, 0, vs, v, ws, d, f, turn.at(n, False{}, Keeps(l, kl, kh, more), cl, ch, 0n, e, ws, d, w1), {==}), (ent.of(Keeps(l, kl, kh, more), cl, ch, False{}, 0n, e, 0n, ee, ws, w1), ev))
