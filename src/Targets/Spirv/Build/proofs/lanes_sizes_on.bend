# The buffers keep their sizes over a turn
# ========================================
#
# LAW sizes: after a pass of any kind, and after the lane saved its words, the buffers fit the dispatch as before (M.Fits), and each has its length. The lane knows how many turns a dispatch has, no pass sets that variable, and the
# save writes no word before its slice and not the word 2 (./lanes_run_sizes.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/start_all.bend as Sa
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/floats/mul.bend as Fm
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_known_on.bend as Ko
import ./lanes_stays.bend as Ls
import ./lanes_run_sizes.bend as Ra

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The slice of the lane is in control
# -----------------------------------

def least(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), a):
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      least(p, q)

def mono(a: Nat, b: Nat, +z: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, z), Nat.mul(b, z)):
  match a b:
    case 0n +q:
      K.le.of_zero(Nat.mul(q, z))
    case 1n+(+p) 0n:
      K.ff(Gc.Le(Nat.mul(1n+p, z), Nat.mul(0n, z)), h)
    case 1n+(+p) 1n+(+q):
      K.le.mono(z, Nat.mul(p, z), Nat.mul(q, z), mono(p, q, z, h))

def lane.most(d: M.Disp, +tw: Nat, +w: Nat, +l: Nat, +bs: Mm.Buffers, +le: Gc.Le(1n+l, w), f: M.Fits(d, tw, w, bs)) -> Gc.Le(1n+l, Nw.Lanes.most()):
  match d f:
    case M.Disp{+n, _, _} Tuple{+ew, _}:
      K.le.trans(1n+l, w, Nw.Lanes.most(), le, (%Equal.sym(Nat, w, M.Wide(n), ew) : Gc.Le(_, Nw.Lanes.most()); least(Nw.Lanes.most(), Nat.pow(2n, U32.log2(Gr.U(n))))))

def fits.of(d: M.Disp, +tw: Nat, +w: Nat, +l: Nat, +bs: Mm.Buffers, +le: Gc.Le(1n+l, w), f: M.Fits(d, tw, w, bs)) -> Fn.Fits(Nat.add(Nat.mul(l, Ko.Size(tw)), Ko.Size(tw))):
  match d f:
    case M.Disp{+n, +size, _} Tuple{+ew, Tuple{_, Tuple{Tuple{_, +f30}, Tuple{+room, _}}}}:
      +z = Ko.Size(tw)
      +most = Nw.Lanes.most()
      +lm = {K.le.trans(1n+l, w, most, le, (%Equal.sym(Nat, w, M.Wide(n), ew) : Gc.Le(_, most); least(most, Nat.pow(2n, U32.log2(Gr.U(n)))))) : Gc.Le(1n+l, most)}
      +a1 = {mono(1n+l, most, z, lm) : Gc.Le(Nat.mul(1n+l, z), Nat.mul(most, z))}
      +a2 = {K.le.trans(Nat.mul(1n+l, z), Nat.mul(most, z), U32.to_nat(size), a1, K.le.trans(Nat.mul(most, z), Nat.add(Nat.mul(most, z), most), U32.to_nat(size), K.le.add(Nat.mul(most, z), most), room)) : Gc.Le(Nat.mul(1n+l, z), U32.to_nat(size))}
      %K.add.comm(z, Nat.mul(l, z)) : Fn.Fits(_)
      N.fits.le(Nu.n32(), Nat.mul(1n+l, z), U32.to_nat(size), a2, Fn.small(Nu.n30(), U32.to_nat(size), {==}, f30))

# What the lane has in its variables
# ----------------------------------

def vars.long(d: M.Disp) -> {List.length(&2, U32, M.Vars(d)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  match d:
    case M.Disp{_, _, _}:
      {==}

def room(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, k: L.Knows(h, Me.St{vs, bs})) -> Le.Room(vs):
  ((_, (_, (_, (_, e)))), _) = k
  T.room(vs, Equal.trans(Nat, List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Nat.add(U32.to_nat(G.Vars()), 2n), e, vars.long(L.Here.d(h))))

def fixed(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, k: L.Knows(h, Me.St{vs, bs})) -> L.Holds(L.Fixed.code(), L.Here.n(h), Me.St{vs, bs}):
  ((a, _), _) = k
  a

def Facts(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Ls.Has(L.Fixed.code(), n, vs, bs)

def facts(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +k: L.Knows(h, Me.St{vs, bs})) -> Facts(L.Here.n(h), vs, bs):
  Ls.split(L.Fixed.code(), L.Here.n(h), vs, bs, room(h, vs, bs, k), {==}, fixed(h, vs, bs, k))

def turns(+n: U32, +vs: Vs(), +bs: Mm.Buffers, f: Facts(n, vs, bs)) -> {Me.Read(bs, 0, 2) == Me.At(U32, vs, G.Turns(), 0) : Mu()}:
  match f:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def start(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hl: Fn.Fits(l), +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, e: {Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Gr.U(l), vs, bs) == Me.At(U32, vs, G.Base(), 0) : Mu()}) -> S.Vars.has(vs, G.Base(), Ko.Start(l, two)):
  +x = {U32.mul(Gr.U(l), U32.add(256, O.Left(Gr.U(two), 5n))) : U32}
  +w = {Equal.trans(U32, x, U32.mul(Gr.U(l), Gr.U(Ko.Size(two))), Ko.Start(l, two), Equal.cong(U32, U32, z => U32.mul(Gr.U(l), z), U32.add(256, O.Left(Gr.U(two), 5n)), Gr.U(Ko.Size(two)), Sl.size.word(two)), Fm.u32.mul(l, Ko.Size(two), hl)) : {x == Ko.Start(l, two) : U32}}
  %w : S.Vars.has(vs, G.Base(), _)
  Equal.trans(Mu(), Me.At(U32, vs, G.Base(), 0), Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Gr.U(l), vs, bs), Some{x}, Equal.sym(Mu(), Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Gr.U(l), vs, bs), Me.At(U32, vs, G.Base(), 0), e), Sl.group.offset(Gr.U(l), vs, bs, Gr.U(two), g))

def Rel.exp() -> Sh.Exp:
  Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5))

def rel(+n: U32, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, t: {Me.Read(bs, 3, 4) == Me.At(U32, vs, Ma.Two(), 0) : Mu()}, e: {Me.Exp.eval(Rel.exp(), n, vs, bs) == Me.At(U32, vs, G.Rel(), 0) : Mu()}) -> S.Vars.has(vs, G.Rel(), Ko.Rel(two)):
  +w = {Equal.trans(Mu(), Me.At(U32, vs, Ma.Two(), 0), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Equal.sym(Mu(), Me.Read(bs, 3, 4), Me.At(U32, vs, Ma.Two(), 0), t), g) : S.Vars.has(vs, Ma.Two(), Gr.U(two))}
  +x = {U32.add(128, O.Left(Gr.U(two), 5n)) : U32}
  %Sa.rel.word(two) : S.Vars.has(vs, G.Rel(), _)
  Equal.trans(Mu(), Me.At(U32, vs, G.Rel(), 0), Me.Exp.eval(Rel.exp(), n, vs, bs), Some{x}, Equal.sym(Mu(), Me.Exp.eval(Rel.exp(), n, vs, bs), Me.At(U32, vs, G.Rel(), 0), e),
    Ko.two(Sh.Bin.add{}, G.K(128), Ma.Shl(G.V(Ma.Two()), 5), n, vs, bs, 128, O.Left(Gr.U(two), 5n), x, {==}, Ko.two(Sh.Bin.shl{}, G.V(Ma.Two()), G.K(5), n, vs, bs, Gr.U(two), 5, O.Left(Gr.U(two), 5n), w, {==}, {==}), {==}))

# LEMMA: where the lane finds its words
def finds(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hl: Fn.Fits(l), +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, f: Facts(Gr.U(l), vs, bs)) -> Ra.Known(True{}, l, two, vs):
  match f:
    case Tuple{_, Tuple{b, Tuple{_, Tuple{t, Tuple{r, _}}}}}:
      (start(l, two, vs, bs, hl, g, b), rel(Gr.U(l), two, vs, bs, g, t, r))

# The pass and the save
# ---------------------

def kept(+w: Bool, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, h: Ra.Same(w, vs, bs, ws, cs)) -> Ra.Kept(w, bs, cs):
  (_, k) = h
  k

def passed(+l: Nat, +two: Nat, +f: Ra.Fits(l, two), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, p: L.Pass(Gr.U(l), Me.St{vs, bs}, Me.St{ws, cs})) -> Ra.Same(False{}, vs, bs, ws, cs):
  (_, e) = p
  Ra.run(Pa.Pass(), False{}, l, two, f, Gr.U(l), {==})(0)(0)(vs)(bs)(ws)(cs)(Unit{})(e)

def saved(+l: Nat, +two: Nat, +f: Ra.Fits(l, two), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, k: Ra.Known(True{}, l, two, vs), e: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Ra.Kept(True{}, bs, cs):
  kept(True{}, vs, bs, ws, cs, Ra.run(G.Group.slice(L.Save.code()), True{}, l, two, f, Gr.U(l), {==})(0)(0)(vs)(bs)(ws)(cs)(k)(e))

def size.sym(+bs: Mm.Buffers, +cs: Mm.Buffers, +k: U32, e: {Wr.Size(cs, k) == Wr.Size(bs, k) : Mu()}) -> {Wr.Size(bs, k) == Wr.Size(cs, k) : Mu()}:
  Equal.sym(Mu(), Wr.Size(cs, k), Wr.Size(bs, k), e)

def two.sym(w: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, e: Ra.Two.same(w, bs, cs)) -> Ra.Two.same(w, cs, bs):
  match w:
    case True{}:
      Equal.sym(Mu(), Me.Read(cs, 0, 2), Me.Read(bs, 0, 2), e)
    case False{}:
      Unit{}

def back(+w: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ra.Kept(w, bs, cs)) -> Ra.Kept(w, cs, bs):
  match h:
    case Tuple{Tuple{a0, Tuple{a1, Tuple{a2, a3}}}, Tuple{p, q}}:
      ((size.sym(bs, cs, 0, a0), (size.sym(bs, cs, 1, a1), (size.sym(bs, cs, 2, a2), size.sym(bs, cs, 3, a3)))), (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), p), two.sym(w, bs, cs, q)))

# the word 2 over the pass: both states have it in the variable, and that stays
def counted(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, a: Facts(n, vs, bs), b: Facts(n, ws, cs), h: Ra.Same(False{}, vs, bs, ws, cs)) -> Ra.Kept(True{}, bs, cs):
  match h:
    case Tuple{e, Tuple{s, Tuple{p, _}}}:
      (s, (p, Equal.trans(Mu(), Me.Read(cs, 0, 2), Me.At(U32, ws, G.Turns(), 0), Me.Read(bs, 0, 2), turns(n, ws, cs, b), Equal.trans(Mu(), Me.At(U32, ws, G.Turns(), 0), Me.At(U32, vs, G.Turns(), 0), Me.Read(bs, 0, 2), e, Equal.sym(Mu(), Me.Read(bs, 0, 2), Me.At(U32, vs, G.Turns(), 0), turns(n, vs, bs, a))))))

def framed(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  match d f:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}:
      e

def frames.on(+w: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, k: Ra.Kept(w, bs, cs), e: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}) -> {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  match k:
    case Tuple{_, Tuple{p, _}}:
      Equal.trans(Mu(), Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Sp.reads(cs, bs, 3, 4, p), e)

# the length of a frame before the save, from that after it
def framed.before(+l: Nat, +two: Nat, +f: Ra.Fits(l, two), +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +su: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, e: {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Mu()}) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  frames.on(False{}, two, ds, bs, back(False{}, bs, ds, kept(False{}, vs, bs, us, ds, Ra.run(G.Group.slice(L.Save.code()), False{}, l, two, f, Gr.U(l), {==})(0)(0)(vs)(bs)(us)(ds)(Unit{})(su))), e)

def whole.on(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, s: {Wr.Size(cs, b) == Wr.Size(bs, b) : Mu()}, h: M.Whole(bs, b)) -> M.Whole(cs, b):
  match h:
    case Tuple{+n, Tuple{e, p}}:
      (n, (Equal.trans(Mu(), Wr.Size(cs, b), Wr.Size(bs, b), Some{n}, s, e), p))

# LEMMA
def fits.on(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ra.Kept(True{}, bs, cs), f: M.Fits(d, two, w, bs)) -> M.Fits(d, two, w, cs):
  match d k f:
    case M.Disp{+n, +size, +q} Tuple{Tuple{s0, Tuple{s1, Tuple{s2, _}}}, Tuple{+p, r}} Tuple{ew, Tuple{a, Tuple{Tuple{z, f30}, Tuple{ro, Tuple{e, Tuple{Tuple{+t, Tuple{t1, t2}}, Tuple{w1, w2}}}}}}}:
      (ew, (a, ((Equal.trans(Mu(), Wr.Size(cs, 0), Wr.Size(bs, 0), Some{size}, s0, z), f30), (ro, (Equal.trans(Mu(), Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Sp.reads(cs, bs, 3, 4, p), e),
        ((t, (Equal.trans(Mu(), Me.Read(cs, 0, 2), Me.Read(bs, 0, 2), Some{t}, r, t1), t2)), (whole.on(bs, cs, 1, s1, w1), whole.on(bs, cs, 2, s2, w2))))))))

def all(+d: M.Disp, +l: Nat, +two: Nat, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +zs: Vs(), +es: Mm.Buffers, +le: Gc.Le(1n+l, w), +fx: Facts(Gr.U(l), vs, bs), +fy: Facts(Gr.U(l), ws, cs), +p: L.Pass(Gr.U(l), Me.St{vs, bs}, Me.St{ws, cs}),
  +su: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +sw: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{zs, es}} : Maybe<&2, Me.St>}, +f: M.Fits(d, two, w, ds)) -> Gc.And(M.Fits(d, two, w, es), Bo.Sizes(ds, es)):
  +ft = {fits.of(d, two, w, l, ds, le, f) : Ra.Fits(l, two)}
  +gx = {framed.before(l, two, ft, vs, bs, us, ds, su, framed(d, two, w, ds, f)) : {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}}
  +hl = {N.fits.le(Nu.n32(), l, Nw.Lanes.most(), K.le.trans(l, 1n+l, Nw.Lanes.most(), K.le.succ(l, l, K.le.refl(l)), lane.most(d, two, w, l, ds, le, f)), {==}) : Fn.Fits(l)}
  +k1 = {saved(l, two, ft, vs, bs, us, ds, finds(l, two, vs, bs, hl, gx, fx), su) : Ra.Kept(True{}, bs, ds)}
  +k2 = {counted(Gr.U(l), vs, bs, ws, cs, fx, fy, passed(l, two, ft, vs, bs, ws, cs, p)) : Ra.Kept(True{}, bs, cs)}
  +k3 = {saved(l, two, ft, ws, cs, zs, es, finds(l, two, ws, cs, hl, frames.on(True{}, two, bs, cs, k2, gx), fy), sw) : Ra.Kept(True{}, cs, es)}
  +k = {Ra.kept.then(True{}, ds, bs, es, back(True{}, bs, ds, k1), Ra.kept.then(True{}, bs, cs, es, k2, k3)) : Ra.Kept(True{}, ds, es)}
  (fits.on(d, two, w, ds, es, k, f), K.p2.fst(Bo.Sizes(ds, es), Gc.And(Sc.Buffer.same(es, ds, 3), Ra.Two.same(True{}, ds, es)), k))

# LAW
def sizes(+h: L.Here, x: Me.St, y: Me.St, u: Me.St, z: Me.St, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +kx: L.Knows(h, x), +ky: L.Knows(h, y), +p: L.Pass(L.Here.n(h), x, y), +su: {L.Does(L.Save.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}, +sz: {L.Does(L.Save.code(), L.Here.n(h), y) == Some{z} : Maybe<&2, Me.St>},
  +f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(u))) -> Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(z)), Bo.Sizes(C.St.bs(u), C.St.bs(z))):
  match x y u z kx ky p su sz f:
    case Me.St{+vs, +bs} Me.St{+ws, +cs} Me.St{+us, +ds} Me.St{+zs, +es} +kx1 +ky1 +p1 +su1 +sz1 +f1:
      all(L.Here.d(h), L.Here.l(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), vs, bs, ws, cs, us, ds, zs, es, le, facts(h, vs, bs, kx1), facts(h, ws, cs, ky1), p1, su1, sz1, f1)
