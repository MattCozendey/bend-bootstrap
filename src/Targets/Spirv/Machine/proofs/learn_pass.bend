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
import ./park_regs.bend as Re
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

# All passes
# ----------

# the loop goes on, and its pass is one of the walk
def Loops(+vs: Vals()) -> Data:
  K.P2(Ps.Held(vs, Ma.Run(), 1), Ps.Held(vs, G.Stage(), 12))

# m passes
def Runs(m: Nat, +n: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers) -> Data:
  match m:
    case 0n:
      {Me.St{vs, v} == Me.St{ws, d} : Me.St}
    case 1n+q:
      Sigma<&2, &2, Vals(), xs => Sigma<&2, &2, Mm.Buffers, x => K.P2(K.P2(Loops(vs), {Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{xs, x}} : Maybe<&2, Me.St>}), Runs(q, n, xs, x, ws, d))>>

# y becomes w when the frames hs are noted too
def Near(+r: Nat, +y: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Ls.Frames(), hs => {Lw.All.noted(hs, r, y) == w : Mm.Buffers}>

# the last pass, which finds ws and d. In the first case no turn is left, and the memory is still on its way to w
def Last(+n: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers) -> Data:
  K.P2(Loops(ws), Sigma<&2, &2, U32, l => Sigma<&2, &2, Vals(), xs => Sigma<&2, &2, Mm.Buffers, u => Either<&2, &2,
    K.P2(Comes(G.Learn.end(G.K(0)), n, ws, d, xs, u), Sigma<&2, &2, Bool, noting => Sigma<&2, &2, Ls.Frames(), gs => Sigma<&2, &2, Mm.Buffers, y => K.P2(Near(r, y, w), At(noting, l, kl, kh, more, b, r, total, y, gs, xs, u))>>>),
    K.P2(Comes(G.Learn.end(G.V(G.Ent())), n, ws, d, xs, u), Found(l, kl, kh, more, total, w, xs, u))>>>>)

# LEMMA walk gives this
def Walked(+n: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, d => K.P2(Runs(m, n, vs, v, ws, d), Last(n, kl, kh, more, b, r, total, w, ws, d))>>>

def run.of(+noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, k: At(noting, l, kl, kh, more, b, r, total, w, fs, vs, v)) -> Loops(vs):
  (_, (_, (_, (_, (((((_, (y, (x, _))), _), _), _), _))))) = k
  (x, y)

def walked.now(+n: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, h: Last(n, kl, kh, more, b, r, total, w, vs, v)) -> Walked(n, kl, kh, more, b, r, total, w, vs, v):
  (0n, (vs, (v, ({==}, h))))

def walked.next(+n: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +x: Mm.Buffers, +hr: Loops(vs), +e: {Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{xs, x}} : Maybe<&2, Me.St>}, h: Walked(n, kl, kh, more, b, r, total, w, xs, x)) -> Walked(n, kl, kh, more, b, r, total, w, vs, v):
  (+m, (+ws, (+d, (rs, la)))) = h
  (1n+m, (ws, (d, ((xs, (x, ((hr, e), rs))), la))))

def Size(fs: Ls.Frames()) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Size(rest)

def tail.size(fs: Ls.Frames(), +k: Nat, le: Li.Le(Size(fs), k)) -> Li.Le(Size(Lw.Tail(fs)), k):
  match fs:
    case Nil{}:
      le
    case Con{_, +rest}:
      K.lt.weak(Size(rest), k, K.le.lt(Size(rest), k, le))

def drop.le(m: Nat, +fs: Ls.Frames(), +k: Nat, le: Li.Le(Size(fs), k)) -> Li.Le(Size(Lw.Drop(m, fs)), k):
  match m:
    case 0n:
      le
    case 1n+(+q):
      drop.le(q, Lw.Tail(fs), k, tail.size(fs, k, le))

def nil.drop(m: Nat) -> {Lw.Drop(m, Nil{}) == Nil{} : Ls.Frames()}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      nil.drop(q)

# fewer frames are left, when some are
def drop.size(+m: Nat, fs: Ls.Frames(), +k: Nat, le: Li.Le(Size(fs), 1n+k), +p: Nat, +h: U32, +fork: Bool, +rest: Ls.Frames(), +e: {Lw.Drop(1n+m, fs) == Con{Ls.Frame{p, h, fork}, rest} : Ls.Frames()}) -> Li.Le(Size(Con{Ls.Frame{p, h, fork}, rest}), k):
  match fs:
    case Nil{}:
      (%e : Li.Le(Size(_), k); drop.le(m, Nil{}, k, K.le.of_zero(k)))
    case Con{_, +gs}:
      (%e : Li.Le(Size(_), k); drop.le(m, gs, k, le))

def nil.size(+m: Nat, fs: Ls.Frames(), le: Li.Le(Size(fs), 0n)) -> {Lw.Drop(m, fs) == Nil{} : Ls.Frames()}:
  match fs:
    case Nil{}:
      nil.drop(m)
    case Con{+x, +gs}:
      K.ff({Lw.Drop(m, Con{x, gs}) == Nil{} : Ls.Frames()}, le)

# four steps, and what comes then
def Four(+noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +gs: Ls.Frames(), +n: U32, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, d => K.P2(Comes(Asks(), n, vs, v, ws, d), At(noting, l, kl, kh, more, b, r, total, w, gs, ws, d))>>

def four.of(+noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +gs: Ls.Frames(), +n: U32, +vs: Vals(), +v: Mm.Buffers, h: Lw.Goes(Lw.Steps(4n), n, noting, Keeps(l, kl, kh, more), b, r, total, w, gs, vs, v)) -> Four(noting, l, kl, kh, more, b, r, total, w, gs, n, vs, v):
  (+ws, (+d, (+e, k))) = h
  (ws, (d, (four.run(n, vs, v, ws, d, e), k)))

def four(+noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +n: U32, +vs: Vals(), +v: Mm.Buffers, +ft: Pc.Fits(total), k: At(noting, l, kl, kh, more, b, r, total, w, fs, vs, v)) -> Four(noting, l, kl, kh, more, b, r, total, w, Lw.Drop(4n, fs), n, vs, v):
  four.of(noting, l, kl, kh, more, b, r, total, w, Lw.Drop(4n, fs), n, vs, v, Lw.steps(4n, n, noting, Keeps(l, kl, kh, more), b, r, total, w, fs, vs, v, free.of(l, kl, kh, more, ho), ft, k))

# there are more frames: a turn less, or the end without entries
def deep.if(q: Bool, +noting: Bool, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +total: Nat, +y: Mm.Buffers, +w: Mm.Buffers, +gs: Ls.Frames(), +n: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +nl: {U32.is_ne(l, 0) == q : Bool}, +ny: Near(r, y, w), +hr: Loops(vs), +f: Comes(Deep(), n, vs, v, ws, d), +k: At(noting, l, kl, kh, more, b, r, total, y, gs, ws, d),
  next: @+xs: Vals() -> At(noting, U32.sub(l, 1), kl, kh, more, b, r, total, y, gs, xs, d) -> Walked(n, kl, kh, more, b, r, total, w, xs, d)) -> Walked(n, kl, kh, more, b, r, total, w, vs, v):
  match q:
    case True{}:
      +x = {less.at(n, noting, l, kl, kh, more, ho, b, r, total, y, gs, vs, v, ws, d, nl, f, k) : K.P2({Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{Me.With(U32, ws, Ma.Left(), 0, U32.sub(l, 1)), d}} : Maybe<&2, Me.St>}, At(noting, U32.sub(l, 1), kl, kh, more, b, r, total, y, gs, Me.With(U32, ws, Ma.Left(), 0, U32.sub(l, 1)), d))}
      +zs = Me.With(U32, ws, Ma.Left(), 0, U32.sub(l, 1))
      walked.next(n, kl, kh, more, b, r, total, w, vs, v, zs, d, hr, K.p2.fst({Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}, At(noting, U32.sub(l, 1), kl, kh, more, b, r, total, y, gs, zs, d), x),
        next(zs)(K.p2.snd({Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}, At(noting, U32.sub(l, 1), kl, kh, more, b, r, total, y, gs, zs, d), x)))
    case False{}:
      walked.now(n, kl, kh, more, b, r, total, w, vs, v, (hr, (l, (ws, (d, Inl{(cut.at(n, noting, l, kl, kh, more, b, r, total, y, gs, vs, v, ws, d, nl, f, k), (noting, (gs, (y, (ny, k)))))})))))

def note.none(+n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +hr: Loops(vs), f: Four(True{}, l, kl, kh, more, b, r, total, w, Nil{}, n, vs, v)) -> Walked(n, kl, kh, more, b, r, total, w, vs, v):
  (+ws, (+d, (+f1, +k))) = f
  walked.now(n, kl, kh, more, b, r, total, w, vs, v, (hr, (l, (ws, (d, Inr{noted.end(n, l, kl, kh, more, b, r, total, w, vs, v, ws, d, over.at(n, True{}, l, kl, kh, more, b, r, total, w, vs, v, ws, d, f1, k), k)})))))

# the second walk. j: at least as many passes as frames
def note.at(+n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, gs: Ls.Frames(), +fs: Ls.Frames(), +eg: {Lw.Drop(4n, fs) == gs : Ls.Frames()}, +j: Nat, +le: Li.Le(Size(fs), 1n+j), +vs: Vals(), +v: Mm.Buffers, +hr: Loops(vs), f: Four(True{}, l, kl, kh, more, b, r, total, w, gs, n, vs, v),
  next: @+hs: Ls.Frames() -> Li.Le(Size(hs), j) -> @+xs: Vals() -> @+x: Mm.Buffers -> At(True{}, U32.sub(l, 1), kl, kh, more, b, r, total, w, hs, xs, x) -> Walked(n, kl, kh, more, b, r, total, w, xs, x)) -> Walked(n, kl, kh, more, b, r, total, w, vs, v):
  match gs f:
    case Nil{} +f0:
      note.none(n, l, kl, kh, more, b, r, total, w, vs, v, hr, f0)
    case Con{Ls.Frame{+p, +h, +fork}, +rest} Tuple{+ws, Tuple{+d, Tuple{+f1, +k}}}:
      deep.if(U32.is_ne(l, 0), True{}, l, kl, kh, more, ho, b, r, total, w, w, Con{Ls.Frame{p, h, fork}, rest}, n, vs, v, ws, d, {==}, (Nil{}, {==}), hr, deep.at(n, True{}, l, kl, kh, more, b, r, total, w, p, h, fork, rest, vs, v, ws, d, f1, k), k,
        +xs => a => next(Con{Ls.Frame{p, h, fork}, rest})(drop.size(3n, fs, j, le, p, h, fork, rest, eg))(xs)(d)(a))

# LEMMA: from the first frame, or any other one, the passes note the forks that are left
def note(j: Nat, +n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +le: Li.Le(Size(fs), j), +vs: Vals(), +v: Mm.Buffers, +ft: Pc.Fits(total), +k: At(True{}, l, kl, kh, more, b, r, total, w, fs, vs, v)) -> Walked(n, kl, kh, more, b, r, total, w, vs, v):
  match j:
    case 0n:
      note.none(n, l, kl, kh, more, b, r, total, w, vs, v, run.of(True{}, l, kl, kh, more, b, r, total, w, fs, vs, v, k), (%nil.size(4n, fs, le) : Four(True{}, l, kl, kh, more, b, r, total, w, _, n, vs, v); four(True{}, l, kl, kh, more, ho, b, r, total, w, fs, n, vs, v, ft, k)))
    case 1n+(+i):
      note.at(n, l, kl, kh, more, ho, b, r, total, w, Lw.Drop(4n, fs), fs, {==}, i, le, vs, v, run.of(True{}, l, kl, kh, more, b, r, total, w, fs, vs, v, k), four(True{}, l, kl, kh, more, ho, b, r, total, w, fs, n, vs, v, ft, k),
        +hs => +ls => +xs => +x => +a => note(i, n, U32.sub(l, 1), kl, kh, more, ho, b, r, total, w, hs, ls, xs, x, ft, a))

# The first walk, and then the second one
# ---------------------------------------

# without a fork the memory is as it was
def none.noted(fs: Ls.Frames(), +r: Nat, +v: Mm.Buffers, e: {Ls.Forks(fs) == 0n : Nat}) -> {Lw.All.noted(fs, r, v) == v : Mm.Buffers}:
  match fs:
    case Nil{}:
      {==}
    case Con{Ls.Frame{+p, +h, True{}}, +rest}:
      K.zero.succ({Lw.All.noted(Con{Ls.Frame{p, h, True{}}, rest}, r, v) == v : Mm.Buffers}, Ls.Forks(rest), Equal.sym(Nat, 1n+Ls.Forks(rest), 0n, e))
    case Con{Ls.Frame{_, _, False{}}, +rest}:
      none.noted(rest, r, v, e)

def count.over(total: Nat, +n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +v0: Mm.Buffers, +fs: Ls.Frames(), +ef: {Ls.Forks(fs) == total : Nat}, +s0: Ls.Stack(fs, kl, kh, r, v0), +ft: Pc.Fits(total), +vs: Vals(), +v: Mm.Buffers, +hr: Loops(vs), f: Four(False{}, l, kl, kh, more, b, r, total, v0, Nil{}, n, vs, v)) ->
  Walked(n, kl, kh, more, b, r, total, Lw.All.noted(fs, r, v0), vs, v):
  match total f:
    case 0n Tuple{+ws, Tuple{+d, Tuple{+f1, +k}}}:
      %Equal.sym(Mm.Buffers, Lw.All.noted(fs, r, v0), v0, none.noted(fs, r, v0, ef)) : Walked(n, kl, kh, more, b, r, 0n, _, vs, v)
      walked.now(n, kl, kh, more, b, r, 0n, v0, vs, v, (hr, (l, (ws, (d, Inr{none.end(n, l, kl, kh, more, b, r, v0, vs, v, ws, d, over.at(n, False{}, l, kl, kh, more, b, r, 0n, v0, vs, v, ws, d, f1, k), k)})))))
    case 1n+(+t) Tuple{+ws, Tuple{+d, Tuple{+f1, +k}}}:
      +w = Lw.All.noted(fs, r, v0)
      +zs = back.vars(ws, kl, kh)
      +x = {counted.back(n, l, kl, kh, more, ho, b, r, t, v0, fs, ef, s0, ft, vs, v, ws, d, over.at(n, False{}, l, kl, kh, more, b, r, 1n+t, v0, vs, v, ws, d, f1, k), k) : K.P2({Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}, At(True{}, l, kl, kh, more, b, r, 1n+t, w, fs, zs, d))}
      walked.next(n, kl, kh, more, b, r, 1n+t, w, vs, v, zs, d, hr, K.p2.fst({Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}, At(True{}, l, kl, kh, more, b, r, 1n+t, w, fs, zs, d), x),
        note(Size(fs), n, l, kl, kh, more, ho, b, r, 1n+t, w, fs, K.le.refl(Size(fs)), zs, d, ft, K.p2.snd({Me.Code.run(G.Learn.pass(), n, 0, 0, vs, v) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}, At(True{}, l, kl, kh, more, b, r, 1n+t, w, fs, zs, d), x)))

def count.at(gs: Ls.Frames(), +n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +total: Nat, +v0: Mm.Buffers, +all: Ls.Frames(), +ef: {Ls.Forks(all) == total : Nat}, +s0: Ls.Stack(all, kl, kh, r, v0), +ft: Pc.Fits(total), +fs: Ls.Frames(), +eg: {Lw.Drop(4n, fs) == gs : Ls.Frames()}, +j: Nat, +le: Li.Le(Size(fs), 1n+j), +vs: Vals(), +v: Mm.Buffers, +hr: Loops(vs), f: Four(False{}, l, kl, kh, more, b, r, total, v0, gs, n, vs, v),
  next: @+hs: Ls.Frames() -> Li.Le(Size(hs), j) -> @+xs: Vals() -> @+x: Mm.Buffers -> At(False{}, U32.sub(l, 1), kl, kh, more, b, r, total, v0, hs, xs, x) -> Walked(n, kl, kh, more, b, r, total, Lw.All.noted(all, r, v0), xs, x)) -> Walked(n, kl, kh, more, b, r, total, Lw.All.noted(all, r, v0), vs, v):
  match gs f:
    case Nil{} +f0:
      count.over(total, n, l, kl, kh, more, ho, b, r, v0, all, ef, s0, ft, vs, v, hr, f0)
    case Con{Ls.Frame{+p, +h, +fork}, +rest} Tuple{+ws, Tuple{+d, Tuple{+f1, +k}}}:
      deep.if(U32.is_ne(l, 0), False{}, l, kl, kh, more, ho, b, r, total, v0, Lw.All.noted(all, r, v0), Con{Ls.Frame{p, h, fork}, rest}, n, vs, v, ws, d, {==}, (all, {==}), hr, deep.at(n, False{}, l, kl, kh, more, b, r, total, v0, p, h, fork, rest, vs, v, ws, d, f1, k), k,
        +xs => a => next(Con{Ls.Frame{p, h, fork}, rest})(drop.size(3n, fs, j, le, p, h, fork, rest, eg))(xs)(d)(a))

def count(j: Nat, +n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +ho: Loose(more), +b: Nat, +r: Nat, +total: Nat, +v0: Mm.Buffers, +all: Ls.Frames(), +ef: {Ls.Forks(all) == total : Nat}, +s0: Ls.Stack(all, kl, kh, r, v0), +ft: Pc.Fits(total), +fs: Ls.Frames(), +le: Li.Le(Size(fs), j), +vs: Vals(), +v: Mm.Buffers, +k: At(False{}, l, kl, kh, more, b, r, total, v0, fs, vs, v)) -> Walked(n, kl, kh, more, b, r, total, Lw.All.noted(all, r, v0), vs, v):
  match j:
    case 0n:
      count.over(total, n, l, kl, kh, more, ho, b, r, v0, all, ef, s0, ft, vs, v, run.of(False{}, l, kl, kh, more, b, r, total, v0, fs, vs, v, k), (%nil.size(4n, fs, le) : Four(False{}, l, kl, kh, more, b, r, total, v0, _, n, vs, v); four(False{}, l, kl, kh, more, ho, b, r, total, v0, fs, n, vs, v, ft, k)))
    case 1n+(+i):
      count.at(Lw.Drop(4n, fs), n, l, kl, kh, more, ho, b, r, total, v0, all, ef, s0, ft, fs, {==}, i, le, vs, v, run.of(False{}, l, kl, kh, more, b, r, total, v0, fs, vs, v, k), four(False{}, l, kl, kh, more, ho, b, r, total, v0, fs, n, vs, v, ft, k),
        +hs => +ls => +xs => +x => +a => count(i, n, U32.sub(l, 1), kl, kh, more, ho, b, r, total, v0, all, ef, s0, ft, hs, ls, xs, x, a))

# what the first pass of the walk finds, as Learn of ../group.bend leaves it
def Begun(+l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  K.P2(K.P2(Ls.Walking(Keeps(l, kl, kh, more), vs, kl, kh, False{}, 0n, 0n), Loose(more)), K.P2(Ls.Stack(fs, kl, kh, r, v), K.P2(Ls.Ground(b, r, v), Pc.Fits(Ls.Forks(fs)))))

# LEMMA: the passes come to the end of the walk
def walk(+n: U32, +l: U32, +kl: U32, +kh: U32, +more: Le.Sets(), +b: Nat, +r: Nat, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, h: Begun(l, kl, kh, more, b, r, fs, vs, v)) -> Walked(n, kl, kh, more, b, r, Ls.Forks(fs), Lw.All.noted(fs, r, v), vs, v):
  ((+wk, +ho), (+st, (+g, +ft))) = h
  count(Size(fs), n, l, kl, kh, more, ho, b, r, Ls.Forks(fs), v, fs, {==}, st, ft, fs, K.le.refl(Size(fs)), vs, v, (kl, (kh, (0n, (0n, ((wk, st), ((g, K.le.refl(Ls.Forks(fs))), (({==}, {==}), {==}))))))))

# What the walk leaves, and what the entries are
# ----------------------------------------------

# the word i of the buffer y is none of the first 2 * c words of the entries
def Outside(+r: Nat, +c: Nat, +y: U32, +i: U32) -> Data:
  Either<&2, &2, {U32.is_eq(1, y) == False{} : Bool}, Sigma<&2, &2, Nat, x => K.P2({i == Gr.U(x) : U32}, K.P2(Pc.Fits(x), Either<&2, &2, Li.Le(1n+x, r), Li.Le(Ls.Slot(r, c), x)>))>>

def outside.nat(+r: Nat, +c: Nat, +m: Nat, +k: Nat, +x: Nat, +lc: Li.Le(1n+c, m), +lk: Li.Le(k, 1n), h: Either<&2, &2, Li.Le(1n+x, r), Li.Le(Ls.Slot(r, m), x)>) -> {Nat.is_eq(Nat.add(k, Ls.Slot(r, c)), x) == False{} : Bool}:
  match h:
    case Inl{g}:
      Pt.eq.flip(x, Nat.add(k, Ls.Slot(r, c)), Pp.lt.ne(x, Nat.add(k, Ls.Slot(r, c)), Li.lin([x, r, c, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, {==}, (g, {==}))))
    case Inr{g}:
      Pp.lt.ne(Nat.add(k, Ls.Slot(r, c)), x, Li.lin([x, r, c, k, m], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Ex.v{0n}, {==}, (lc, (lk, (g, {==})))))

def outside.same(+r: Nat, +c: Nat, +m: Nat, +k: Nat, +y: U32, +i: U32, +lc: Li.Le(1n+c, m), +lk: Li.Le(k, 1n), +fk: Pc.Fits(Nat.add(k, Ls.Slot(r, c))), h: Outside(r, m, y, i)) -> {St.Same(1, Gr.U(Nat.add(k, Ls.Slot(r, c))), y, i) == False{} : Bool}:
  match h:
    case Inl{e}:
      Pt.buf.no(1, y, U32.is_eq(Gr.U(Nat.add(k, Ls.Slot(r, c))), i), e)
    case Inr{Tuple{+x, Tuple{+ex, Tuple{+fx, g}}}}:
      Pt.word.no(U32.is_eq(1, y), U32.is_eq(Gr.U(Nat.add(k, Ls.Slot(r, c))), i), (%Equal.sym(U32, i, Gr.U(x), ex) : {U32.is_eq(Gr.U(Nat.add(k, Ls.Slot(r, c))), _) == False{} : Bool}; Pp.other.word(Nat.add(k, Ls.Slot(r, c)), x, fk, fx, outside.nat(r, c, m, k, x, lc, lk, g))))

def outside.less(+r: Nat, +c: Nat, +m: Nat, +y: U32, +i: U32, +le: Li.Le(c, m), h: Outside(r, m, y, i)) -> Outside(r, c, y, i):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{x, Tuple{ex, Tuple{fx, Inl{g}}}}}:
      Inr{(x, (ex, (fx, Inl{g})))}
    case Inr{Tuple{+x, Tuple{ex, Tuple{fx, Inr{g}}}}}:
      Inr{(x, (ex, (fx, Inr{K.le.trans(Ls.Slot(r, c), Ls.Slot(r, m), x, Li.lin([r, c, m], [Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, {==}, (le, {==})), g)})))}

def slot.fits(+b: Nat, +r: Nat, +c: Nat, +k: Nat, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +lt: Li.Le(1n+c, 24n), +lk: Li.Le(k, 1n)) -> Pc.Fits(Nat.add(k, Ls.Slot(r, c))):
  N.fits.le(Nu.n32(), Nat.add(k, Ls.Slot(r, c)), Nat.add(r, 48n), Li.lin([r, c, k], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{24n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{48n}}, {==}, (lt, (lk, {==}))), Tw.room.fits(v, 1, Nat.add(r, 48n), Ls.ground.room(b, r, v, g)))

def few.top(q: Bool, +x: Nat, +e: {Nat.is_lt(x, 24n) == q : Bool}) -> Li.Le(Bool.pick(Nat, q, x, 24n), 24n):
  match q:
    case True{}:
      K.lt.weak(x, 24n, e)
    case False{}:
      {==}

def few.over(q: Bool, +c: Nat, +m: Nat, +lt: Li.Le(1n+c, 24n), +e: {Nat.is_lt(1n+c, 24n) == q : Bool}, lm: Li.Le(Bool.pick(Nat, q, 1n+c, 24n), m)) -> Li.Le(1n+c, m):
  match q:
    case True{}:
      lm
    case False{}:
      K.le.trans(1n+c, 24n, m, lt, lm)

def few.next(q: Bool, k: Bool, +c: Nat, +m: Nat, +e: {Nat.is_lt(c, 24n) == q : Bool}, +f: {Nat.is_lt(1n+c, 24n) == k : Bool}, lm: Li.Le(Bool.pick(Nat, k, 1n+c, 24n), m)) -> Li.Le(Bool.pick(Nat, q, c, 24n), m):
  match q k:
    case True{} True{}:
      K.lt.weak(c, m, K.le.lt(c, m, lm))
    case True{} False{}:
      K.le.trans(c, 24n, m, K.lt.weak(c, 24n, e), lm)
    case False{} True{}:
      K.ff(Li.Le(24n, m), Equal.trans(Bool, False{}, Nat.is_lt(1n+c, 24n), True{}, Equal.sym(Bool, Nat.is_lt(1n+c, 24n), False{}, Lw.no.more(c, e)), f))
    case False{} False{}:
      lm

# a fork that is noted. m: at least as many entries as there are then
def note.stays(low: Bool, +b: Nat, +r: Nat, +c: Nat, +m: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +el: {Nat.is_lt(c, 24n) == low : Bool}, +lw: Li.Le(Lw.Few(1n+c), m), +y: U32, +i: U32, +o: Outside(r, m, y, i)) -> K.P2(Ls.Ground(b, r, Lw.Note(low, r, c, p, h, v)), {Me.Read(Lw.Note(low, r, c, p, h, v), y, i) == Me.Read(v, y, i) : MU()}):
  match low:
    case True{}:
      +lt = K.lt.le(c, 24n, el)
      +lm = few.over(Nat.is_lt(1n+c, 24n), c, m, lt, {==}, lw)
      (Ls.ground.noted(b, r, c, Ls.Byte(p), h, v, g, lt), Ls.noted.stays(b, r, c, Ls.Byte(p), h, v, g, lt, y, i, outside.same(r, c, m, 0n, y, i, lm, {==}, slot.fits(b, r, c, 0n, v, g, lt, {==}), o), outside.same(r, c, m, 1n, y, i, lm, {==}, slot.fits(b, r, c, 1n, v, g, lt, {==}), o)))
    case False{}:
      (g, {==})

def stays.join(+b: Nat, +r: Nat, +x: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +y: U32, +i: U32, e: {Me.Read(w, y, i) == Me.Read(v, y, i) : MU()}, h: K.P2(Ls.Ground(b, r, x), {Me.Read(x, y, i) == Me.Read(w, y, i) : MU()})) -> K.P2(Ls.Ground(b, r, x), {Me.Read(x, y, i) == Me.Read(v, y, i) : MU()}):
  (g, f) = h
  (g, Equal.trans(MU(), Me.Read(x, y, i), Me.Read(w, y, i), Me.Read(v, y, i), f, e))

# LEMMA: the walk writes to no other word
def all.stays(fs: Ls.Frames(), +b: Nat, +r: Nat, +m: Nat, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +lm: Li.Le(Lw.Few(Ls.Forks(fs)), m), +y: U32, +i: U32, +o: Outside(r, m, y, i)) -> K.P2(Ls.Ground(b, r, Lw.All.noted(fs, r, v)), {Me.Read(Lw.All.noted(fs, r, v), y, i) == Me.Read(v, y, i) : MU()}):
  match fs:
    case Nil{}:
      (g, {==})
    case Con{Ls.Frame{+p, +h, True{}}, +rest}:
      +c = Ls.Forks(rest)
      +low = Nat.is_lt(c, 24n)
      +w = Lw.Note(low, r, c, p, h, v)
      +x = {note.stays(low, b, r, c, m, p, h, v, g, {==}, lm, y, i, o) : K.P2(Ls.Ground(b, r, w), {Me.Read(w, y, i) == Me.Read(v, y, i) : MU()})}
      stays.join(b, r, Lw.All.noted(rest, r, w), w, v, y, i, K.p2.snd(Ls.Ground(b, r, w), {Me.Read(w, y, i) == Me.Read(v, y, i) : MU()}, x), all.stays(rest, b, r, m, w, K.p2.fst(Ls.Ground(b, r, w), {Me.Read(w, y, i) == Me.Read(v, y, i) : MU()}, x), few.next(low, Nat.is_lt(1n+c, 24n), c, m, {==}, {==}, lm), y, i, o))
    case Con{Ls.Frame{_, _, False{}}, +rest}:
      all.stays(rest, b, r, m, v, g, lm, y, i, o)

# the entries are the forks: the one with c forks below it is the entry c
def Entries(fs: Ls.Frames(), +r: Nat, +w: Mm.Buffers) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Ls.Frame{+p, +h, True{}}, +rest}:
      K.P2(Either<&2, &2, {Nat.is_lt(Ls.Forks(rest), 24n) == False{} : Bool}, K.P2({Me.Read(w, 1, Gr.U(Ls.Slot(r, Ls.Forks(rest)))) == Some{Ls.Byte(p)} : MU()}, {Me.Read(w, 1, Gr.U(1n+Ls.Slot(r, Ls.Forks(rest)))) == Some{h} : MU()})>, Entries(rest, r, w))
    case Con{_, rest}:
      Entries(rest, r, w)

def do.got(+v: Mm.Buffers, +a: U32, +x: U32, +h: W.In(v, 1, a)) -> {Me.Read(St.Do(v, 1, a, x), 1, a) == Some{x} : MU()}:
  Re.do.got(v, 1, a, x, h)

def noted.got(+b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +lt: Li.Le(1n+c, 24n)) -> K.P2({Me.Read(Ls.Noted(r, c, cl, ch, v), 1, Gr.U(Ls.Slot(r, c))) == Some{cl} : MU()}, {Me.Read(Ls.Noted(r, c, cl, ch, v), 1, Gr.U(1n+Ls.Slot(r, c))) == Some{ch} : MU()}):
  +a = Gr.U(Ls.Slot(r, c))
  +a1 = Gr.U(1n+Ls.Slot(r, c))
  +v1 = St.Do(v, 1, a, cl)
  +ii = {Ls.slot.in(b, r, c, v, g, lt) : K.P2(W.In(v, 1, a), W.In(v, 1, a1))}
  +i1 = {K.p2.fst(W.In(v, 1, a), W.In(v, 1, a1), ii) : W.In(v, 1, a)}
  +i2 = {W.in.move(v, v1, 1, a1, St.do.size(v, 1, a, cl, 1, i1), K.p2.snd(W.In(v, 1, a), W.In(v, 1, a1), ii)) : W.In(v1, 1, a1)}
  +f0 = {slot.fits(b, r, c, 0n, v, g, lt, {==}) : Pc.Fits(Ls.Slot(r, c))}
  +f1 = {slot.fits(b, r, c, 1n, v, g, lt, {==}) : Pc.Fits(1n+Ls.Slot(r, c))}
  (Equal.trans(MU(), Me.Read(Ls.Noted(r, c, cl, ch, v), 1, a), Me.Read(v1, 1, a), Some{cl}, Pp.stays(v1, 1, a1, ch, 1, a, i2, Pt.word.no(True{}, U32.is_eq(a1, a), Pp.other.word(1n+Ls.Slot(r, c), Ls.Slot(r, c), f1, f0, Pt.eq.flip(Ls.Slot(r, c), 1n+Ls.Slot(r, c), Pp.lt.ne(Ls.Slot(r, c), 1n+Ls.Slot(r, c), K.le.refl(1n+Ls.Slot(r, c))))))),
    do.got(v, a, cl, i1)), do.got(v1, a1, ch, i2))

def rest.outside(q: Bool, +b: Nat, +r: Nat, +c: Nat, +k: Nat, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +lt: Li.Le(1n+c, 24n), +lk: Li.Le(k, 1n), +e: {Nat.is_lt(c, 24n) == q : Bool}) -> Outside(r, Bool.pick(Nat, q, c, 24n), 1, Gr.U(Nat.add(k, Ls.Slot(r, c)))):
  match q:
    case True{}:
      Inr{(Nat.add(k, Ls.Slot(r, c)), ({==}, (slot.fits(b, r, c, k, v, g, lt, lk), Inr{Li.lin([r, c, k], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, {==}, {==})})))}
    case False{}:
      K.ff(Outside(r, 24n, 1, Gr.U(Nat.add(k, Ls.Slot(r, c)))), Equal.trans(Bool, False{}, Nat.is_lt(c, 24n), True{}, Equal.sym(Bool, Nat.is_lt(c, 24n), False{}, e), K.le.lt(c, 24n, lt)))

def entry.first(low: Bool, +rest: Ls.Frames(), +b: Nat, +r: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +el: {Nat.is_lt(Ls.Forks(rest), 24n) == low : Bool}, +gw: Ls.Ground(b, r, Lw.Note(low, r, Ls.Forks(rest), p, h, v))) ->
  Either<&2, &2, {Nat.is_lt(Ls.Forks(rest), 24n) == False{} : Bool}, K.P2({Me.Read(Lw.All.noted(rest, r, Lw.Note(low, r, Ls.Forks(rest), p, h, v)), 1, Gr.U(Ls.Slot(r, Ls.Forks(rest)))) == Some{Ls.Byte(p)} : MU()}, {Me.Read(Lw.All.noted(rest, r, Lw.Note(low, r, Ls.Forks(rest), p, h, v)), 1, Gr.U(1n+Ls.Slot(r, Ls.Forks(rest)))) == Some{h} : MU()})>:
  match low:
    case False{}:
      Inl{el}
    case True{}:
      +c = Ls.Forks(rest)
      +w = Ls.Noted(r, c, Ls.Byte(p), h, v)
      +x = Lw.All.noted(rest, r, w)
      +lt = K.lt.le(c, 24n, el)
      +a = Gr.U(Ls.Slot(r, c))
      +a1 = Gr.U(1n+Ls.Slot(r, c))
      +gt = {noted.got(b, r, c, Ls.Byte(p), h, v, g, lt) : K.P2({Me.Read(w, 1, a) == Some{Ls.Byte(p)} : MU()}, {Me.Read(w, 1, a1) == Some{h} : MU()})}
      +m = Lw.Few(c)
      Inr{(Equal.trans(MU(), Me.Read(x, 1, a), Me.Read(w, 1, a), Some{Ls.Byte(p)}, K.p2.snd(Ls.Ground(b, r, x), {Me.Read(x, 1, a) == Me.Read(w, 1, a) : MU()}, all.stays(rest, b, r, m, w, gw, K.le.refl(m), 1, a, rest.outside(Nat.is_lt(c, 24n), b, r, c, 0n, v, g, lt, {==}, {==}))), K.p2.fst({Me.Read(w, 1, a) == Some{Ls.Byte(p)} : MU()}, {Me.Read(w, 1, a1) == Some{h} : MU()}, gt)),
        Equal.trans(MU(), Me.Read(x, 1, a1), Me.Read(w, 1, a1), Some{h}, K.p2.snd(Ls.Ground(b, r, x), {Me.Read(x, 1, a1) == Me.Read(w, 1, a1) : MU()}, all.stays(rest, b, r, m, w, gw, K.le.refl(m), 1, a1, rest.outside(Nat.is_lt(c, 24n), b, r, c, 1n, v, g, lt, {==}, {==}))), K.p2.snd({Me.Read(w, 1, a) == Some{Ls.Byte(p)} : MU()}, {Me.Read(w, 1, a1) == Some{h} : MU()}, gt)))}

def note.ground(low: Bool, +b: Nat, +r: Nat, +c: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +el: {Nat.is_lt(c, 24n) == low : Bool}) -> Ls.Ground(b, r, Lw.Note(low, r, c, p, h, v)):
  match low:
    case True{}:
      Ls.ground.noted(b, r, c, Ls.Byte(p), h, v, g, K.lt.le(c, 24n, el))
    case False{}:
      g

# LEMMA: the entries say which frames the lowest forks are
def entries(fs: Ls.Frames(), +b: Nat, +r: Nat, +v: Mm.Buffers, +g: Ls.Ground(b, r, v)) -> Entries(fs, r, Lw.All.noted(fs, r, v)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Ls.Frame{+p, +h, True{}}, +rest}:
      +c = Ls.Forks(rest)
      +low = Nat.is_lt(c, 24n)
      +gw = {note.ground(low, b, r, c, p, h, v, g, {==}) : Ls.Ground(b, r, Lw.Note(low, r, c, p, h, v))}
      (entry.first(low, rest, b, r, p, h, v, g, {==}, gw), entries(rest, b, r, Lw.Note(low, r, c, p, h, v), gw))
    case Con{Ls.Frame{_, _, False{}}, +rest}:
      entries(rest, b, r, v, g)
