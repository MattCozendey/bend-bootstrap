# roles: a row that goes to the nursery as it is
# ==============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Us
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as St
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as By
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../collect.bend as Co

# Such a row, and the cells of the list of it, end below the end of the room for cells
# ------------------------------------------------------------------------------------

def shr.le(+x: U32) -> Sp.Le(U32.to_nat(U32.shrn(x, 1n)), U32.to_nat(x)):
  +n = U32.to_nat(x)
  +f = Na.to.fits(x)
  %Na.from.to(x) : Sp.Le(U32.to_nat(U32.shrn(_, 1n)), n)
  %Equal.sym(U32, U32.shrn(U32.from_nat(n), 1n), U32.from_nat(Q.half(n)), Uu.shr.half(n, f)) : Sp.Le(U32.to_nat(_), n)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Q.half(n))), Q.half(n), Uu.to.from(Q.half(n), Q.half.fits(n, Nu.n31(), f))) : Sp.Le(_, n)
  Q.half.le(n)

def sub.to(+a: U32, +b: U32, +h: Sp.Le(U32.to_nat(b), U32.to_nat(a))) -> {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  %Na.from.to(a) : {U32.to_nat(U32.sub(_, b)) == Nat.sub(x, y) : Nat}
  %Na.from.to(b) : {U32.to_nat(U32.sub(U32.from_nat(x), _)) == Nat.sub(x, y) : Nat}
  %Equal.sym(U32, U32.sub(U32.from_nat(x), U32.from_nat(y)), U32.from_nat(Nat.sub(x, y)), Us.sub(x, y, h)) : {U32.to_nat(_) == Nat.sub(x, y) : Nat}
  Uu.to.from(Nat.sub(x, y), N.fits.le(Nu.n32(), Nat.sub(x, y), x, K.sub.le(x, y), Na.to.fits(a)))

# s + (n - p) <= (s + n) - p
def sub.sum(+s: Nat, +n: Nat, +p: Nat, +h: Sp.Le(p, n)) -> Sp.Le(Nat.add(s, Nat.sub(n, p)), Nat.sub(Nat.add(s, n), p)):
  +e = K.le.sub(p, n, h)
  +g = K.le.sub(p, Nat.add(s, n), K.le.trans(p, n, Nat.add(s, n), h, L.le.up(s, n)))
  L.lin([s, n, p, Nat.sub(n, p), Nat.sub(Nat.add(s, n), p)], L.P{L.V{0n}, L.V{3n}}, L.V{4n},
    [L.F{L.P{L.V{2n}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{4n}}}],
    ((%Equal.sym(Nat, Nat.add(p, Nat.sub(n, p)), n, e) : Sp.Le(_, n); K.le.refl(n)),
      ((%Equal.sym(Nat, Nat.add(p, Nat.sub(Nat.add(s, n), p)), Nat.add(s, n), g) : Sp.Le(Nat.add(s, n), _); K.le.refl(Nat.add(s, n))), Unit{})), {==})

def half.lim(y: Rt.Layout, h: Sp.Le(Rt.Layout.spare(y), Rt.Layout.nursery(y))) -> Sp.Le(Co.Rows.half(y), Rt.Layout.lim(y)):
  match y h:
    case Rt.Layout{+start, +nursery, +spare, _, _, _, _, _} +le:
      +s = U32.to_nat(start)
      +n = U32.to_nat(nursery)
      +p = U32.to_nat(spare)
      +room = U32.sub(nursery, spare)
      +half = U32.to_nat(U32.shrn(room, 1n))
      +a = {(%sub.to(nursery, spare, le) : Sp.Le(half, _); shr.le(room)) : Sp.Le(half, Nat.sub(n, p))}
      L.tr(Nat.add(s, half), Nat.add(s, Nat.sub(n, p)), Nat.sub(Nat.add(s, n), p), L.le.both(s, s, half, Nat.sub(n, p), K.le.refl(s), a), sub.sum(s, n, p, le))

# where the rows end, when the young cells that live have k words
def Rows.at(+y: Rt.Layout, k: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(k, Co.Rows.few(y)), Co.Rows.half(y), Rt.Layout.lim(y))

def pick.lim(b: Bool, -a: Nat, +l: Nat, h: Sp.Le(a, l)) -> Sp.Le(Bool.pick(Nat, b, a, l), l):
  match b:
    case True{}:
      h
    case False{}:
      K.le.refl(l)

def rows.lim(+y: Rt.Layout, +k: Nat, +h: Sp.Le(Rt.Layout.spare(y), Rt.Layout.nursery(y))) -> Sp.Le(Rows.at(y, k), Rt.Layout.lim(y)):
  pick.lim(Nat.is_lt(k, Co.Rows.few(y)), Co.Rows.half(y), Rt.Layout.lim(y), half.lim(y, h))

# The run
# -------

def pick.run(b: Bool, -a: Nat, -l: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.adr{l}}) == Some{Nt.Wd.adr{Bool.pick(Nat, b, a, l)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def rows.run(+y: Rt.Layout, +u: Nat, +t: Nat, +le: Sp.Le(u, t), +f: {Nt.Nat.fits(Nat.sub(t, u)) == True{} : Bool}) ->
  {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{t}}, Some{Nt.Wd.adr{u}}), Some{Nt.Wd.num{Co.Rows.few(y)}}), Some{Nt.Wd.adr{Co.Rows.half(y)}}, Some{Nt.Wd.adr{Rt.Layout.lim(y)}}) == Some{Nt.Wd.adr{Rows.at(y, Nat.sub(t, u))}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{t}, Nt.Wd.adr{u}), Some{Nt.Wd.num{Nat.sub(t, u)}}, O.span(t, u, le, f)) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.num{Co.Rows.few(y)}}), Some{Nt.Wd.adr{Co.Rows.half(y)}}, Some{Nt.Wd.adr{Rt.Layout.lim(y)}}) == Some{Nt.Wd.adr{Rows.at(y, Nat.sub(t, u))}} : Maybe<&2, Nt.Wd>}
  pick.run(Nat.is_lt(Nat.sub(t, u), Co.Rows.few(y)), Co.Rows.half(y), Rt.Layout.lim(y))

def fits(+n: Nat, +end: Nat, +le: Sp.Le(n, end), +f: {Nt.Nat.fits(end) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.fits.le(n, U32.from_nat(end), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(end)), end, K.eq.nat(U32.to_nat(U32.from_nat(end)), end, f)) : Sp.Le(n, _); le))

# the state with hp at h. The young cells that live are those from u to t
def At(+h: Nat, +u: Nat, +t: Nat, +w1: Nt.Wd, +w2: Nt.Wd, +gs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>) -> Nt.State:
  Nt.State{m, Con{Nt.Wd.adr{h}, Con{w1, Con{Nt.Wd.adr{u}, Con{w2, Con{Nt.Wd.adr{t}, gs}}}}}, pages, max, oks}

# the sum that the code tests
def sum.run(+w: Nat, +b: Nat, +h: Nat, +end: Nat, +f: {Nt.Nat.fits(end) == True{} : Bool}, +le: Sp.Le(Nat.add(Nat.add(w, Nat.add(b, b)), h), end)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{h}}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{b}}), Some{Nt.Wd.num{w}})) == Some{Nt.Wd.adr{Nat.add(Nat.add(w, Nat.add(b, b)), h)}} : Maybe<&2, Nt.Wd>}:
  +two = Nat.add(b, b)
  +all = Nat.add(w, two)
  +l3 = K.le.trans(all, Nat.add(all, h), end, K.le.add(all, h), le)
  +l2 = K.le.trans(two, all, end, L.le.up(w, two), l3)
  +goal = {Some{Nt.Wd.adr{Nat.add(all, h)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b}), Some{Nt.Wd.num{two}}, O.add(b, b, fits(two, end, l2, f))) :
    {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{h}}, Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{w}})) == goal : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{two}, Nt.Wd.num{w}), Some{Nt.Wd.num{all}}, O.add(two, w, fits(all, end, l3, f))) :
    {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{h}}, _) == goal : Maybe<&2, Nt.Wd>}
  O.plus(h, all, fits(Nat.add(all, h), end, le, f))

def test.run(-x: Maybe<&2, Nt.Wd>, -z: Maybe<&2, Nt.Wd>, +sum: Nat, +end: Nat, e: {x == Some{Nt.Wd.adr{sum}} : Maybe<&2, Nt.Wd>}, g: {z == Some{Nt.Wd.adr{end}} : Maybe<&2, Nt.Wd>}, le: Sp.Le(1n+sum, end)) ->
  {Nt.Exp.test.run(Nt.Test.lt{}, x, z) == Some{True{}} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{sum}}, e) : {Nt.Exp.test.run(Nt.Test.lt{}, _, z) == Some{True{}} : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, z, Some{Nt.Wd.adr{end}}, g) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{sum}}, _) == Some{True{}} : Maybe<&2, Bool>}
  O.lt.yes(sum, end, le)

# the row of b bytes goes to hp when it fits. Then hp is past the bytes, and all else is as it was
def row.free(+q: Nat, +b0: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Co.Fun.start(b0, y)} : Maybe<&2, Nt.Fun>}, +b: Nat, +few: Sp.Le(b, Rt.Layout.input(y)),
  +h: Nat, +at: Sp.Le(Rt.Layout.start(y), h), +u: Nat, +t: Nat, +ut: Sp.Le(u, t), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +le: Sp.Le(1n+Nat.add(Sp.Alloc.words(b), h), Rows.at(y, Nat.sub(t, u))), +f: {Nt.Nat.fits(Rows.at(y, Nat.sub(t, u))) == True{} : Bool},
  +w1: Nt.Wd, +w2: Nt.Wd, +gs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>) ->
  {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], At(h, u, t, w1, w2, gs, m, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.adr{h}, At(Nat.add(Nt.Byte.words(b), h), u, t, w1, w2, gs, m, pages, max, oks)} : Nt.Res}:
  +w = Nt.Byte.words(b)
  +end = Rows.at(y, Nat.sub(t, u))
  +sum = Nat.add(Sp.Alloc.words(b), h)
  +ok = K.le.trans(sum, 1n+sum, end, L.le.up(1n, sum), le)
  +past = K.le.trans(Nat.add(w, h), sum, end, L.lin([w, Nat.add(b, b), h], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, Nil{}, Unit{}, {==}), ok)
  +fw = fits(w, end, K.le.trans(w, Nat.add(w, h), end, K.le.add(w, h), past), f)
  +fk = fits(Nat.sub(t, u), t, K.sub.le(t, u), ft)
  +test = test.run(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{h}}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{b}}), Some{Nt.Wd.num{w}})),
    Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{t}}, Some{Nt.Wd.adr{u}}), Some{Nt.Wd.num{Co.Rows.few(y)}}), Some{Nt.Wd.adr{Co.Rows.half(y)}}, Some{Nt.Wd.adr{Rt.Layout.lim(y)}}),
    sum, end, sum.run(w, b, h, end, f, ok), rows.run(y, u, t, ut, fk), le)
  D.fun.run(Co.Fun.start(b0, y), q, [Nt.Wd.num{b}], At(h, u, t, w1, w2, gs, m, pages, max, oks), fs, Nt.Res.ret{Nt.Wd.adr{h}, At(Nat.add(w, h), u, t, w1, w2, gs, m, pages, max, oks)}, found, {==},
    Inr{(O.lt.no(h, Rt.Layout.start(y), at), Inr{(O.less.no(Rt.Layout.input(y), b, few), (Nt.Wd.num{w}, (O.fit.yes(Nt.Wd.num{w}, Nt.Nat.fits(w), fw), (Nt.Wd.adr{h}, ({==},
      Inl{(test, (Nt.Wd.adr{Nat.add(w, h)}, (O.plus(h, w, fits(Nat.add(w, h), end, past, f)), (Nt.Wd.adr{h}, ({==}, {==})))))})))))})})
