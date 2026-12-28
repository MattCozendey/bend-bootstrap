# arrays: Rt.tidy.walk, which makes gaps of the dead blocks
# =========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_steps.bend as Ss
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_state.bend as As
import ./arr_take.bend as Ak
import ./arr_bare.bend as Ab
import ./arr_push.bend as Au
import ./arr_fill.bend as Af
import ./arr_get.bend as Ag
import ./arr_look.bend as Al
import ./arr_gap.bend as Agp
import ./arr_marks.bend as Mk
import ./arr_live.bend as Li

# What stays
# ----------

# the last word of the block x at b
def Last(+b: Nat, +x: A.Blk) -> Nat:
  Nat.sub(Nat.add(A.Blk.size(x), b), 1n)

# the marks past the first one that the block x at b can have
def Span(+b: Nat, +x: A.Blk) -> Nat:
  Nat.sub(Mk.Group(Last(b, x)), Mk.Group(b))

# the block x at b has no mark. The marks are at e
def Dead(+ws: List<&2, Nt.Wd>, +e: Nat, +b: Nat, +x: A.Blk) -> Data:
  Li.Zeros(1n+Span(b, x), ws, Nat.add(Mk.Group(b), e))

# es has the blocks ds that have a mark, with their first versions only
def Keep(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      +b = A.Dir.end(rest)
      Sp.And(Sp.Alt(Dead(ws, e, b, x), A.Dir.has(es, b, Ab.Bare(x))), Keep(rest, es, ws, e))

def keep.con(ds: List<&2, A.Blk>, +z: A.Blk, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, h: Keep(ds, es, ws, e)) -> Keep(ds, Con{z, es}, ws, e):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Inl{d}, more}:
      (Inl{d}, keep.con(rest, z, es, ws, e, more))
    case Con{+x, +rest} Tuple{Inr{k}, more}:
      (Inr{Inr{k}}, keep.con(rest, z, es, ws, e, more))

# One block
# ---------

def Walk.found(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.walk()}) == Some{Rt.Fun.tidy.walk(y, z)} : Maybe<&2, Nt.Fun>}, Sp.And(Agp.Next.found(fs), Li.Live.found(fs)))

def Walk.run(+q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.tidy.walk()}, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}], s, fs)

# the code for a block at b that stays and ends at local 5
def Live.code() -> Nt.Ins:
  +b = Rt.L(0n)
  +g = Rt.L(1n)
  +e = Rt.L(2n)
  +f = Rt.L(3n)
  +k = Rt.L(4n)
  +c = Rt.L(5n)
  Rt.Eq(g, b, Rt.Go(Rt.Rt.tidy.walk(), [c, c, e, f, k]),
    Rt.Put(g, Rt.N(0n), Rt.Put(Rt.Plus(g, Rt.N(1n)), Rt.Span(g, b), Rt.Go(Rt.Rt.tidy.walk(), [c, c, e, Nt.Exp.if{Nt.Test.eq{}, f, Rt.N(0n), Rt.Num(g), f}, Rt.Exp.most(k, Rt.Span(g, b))]))))

# the code for the block at b, which ends at local 5, when local 6 says whether it has a mark
def Step.code() -> Nt.Ins:
  +b = Rt.L(0n)
  +g = Rt.L(1n)
  +e = Rt.L(2n)
  +f = Rt.L(3n)
  +k = Rt.L(4n)
  +c = Rt.L(5n)
  Rt.Eq(Rt.L(6n), Rt.N(0n), Rt.Go(Rt.Rt.tidy.walk(), [c, g, e, f, k]), Rt.Get(b, Rt.Put(b, Nt.Exp.if{Nt.Test.lt{}, Rt.L(7n), Rt.N(2n), Rt.L(7n), Rt.Num(Rt.Plus(b, Rt.N(2n)))}, Live.code())))

def group.at(+x: Maybe<&2, Nt.Wd>, +a: Nat, +h: {Nt.Nat.fits(a) == True{} : Bool}, e: {x == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) -> {Mk.Group.exp(x) == Some{Nt.Wd.num{Mk.Group(a)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{a}}, e) : {Mk.Group.exp(_) == Some{Nt.Wd.num{Mk.Group(a)}} : Maybe<&2, Nt.Wd>}
  Mk.group.exp(a, h)

def sub.one(c: Nat) -> Sp.Le(Nat.sub(c, 1n), c):
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : Sp.Le(_, 1n+p)
      L.le.up(1n, p)

def step.run(s: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +v: Nat, +top: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +cap: Ft.Cap(Sp.Pages.most(), top), +lt: Sp.Le(1n+b, c), +ce: Sp.Le(c, e),
  +fy: Sp.Le(Nat.add(Mk.Group(e), e), top), +nx: {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{v}, s} : Nt.Res},
  h: D.Does(Step.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{v}], s, fs, o)) -> {Walk.run(1n+q, b, g, e, f, k, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +we = {Nt.Wd.adr{e} : Nt.Wd}
      +l = Nat.sub(c, 1n)
      +ls = {sub.one(c) : Sp.Le(l, c)}
      +be = {K.le.trans(b, c, e, K.le.trans(b, 1n+b, c, L.le.up(1n, b), lt), ce) : Sp.Le(b, e)}
      +le = {K.le.trans(l, c, e, ls, ce) : Sp.Le(l, e)}
      +et = {K.le.trans(e, Nat.add(Mk.Group(e), e), top, L.le.up(Mk.Group(e), e), fy) : Sp.Le(e, top)}
      +fb = {Ft.below(b, top, cap, K.le.trans(b, e, top, be, et)) : {Nt.Nat.fits(b) == True{} : Bool}}
      +fl = {Ft.below(l, top, cap, K.le.trans(l, e, top, le, et)) : {Nt.Nat.fits(l) == True{} : Bool}}
      +x = Nat.add(Mk.Group(b), e)
      +zz = Nat.add(Mk.Group(l), e)
      +fx = {Ft.below(x, top, cap, K.le.trans(x, Nat.add(Mk.Group(e), e), top, L.le.right(Mk.Group(b), Mk.Group(e), e, Mk.group.up(b, e, be)), fy)) : {Nt.Nat.fits(x) == True{} : Bool}}
      +fz = {Ft.below(zz, top, cap, K.le.trans(zz, Nat.add(Mk.Group(e), e), top, L.le.right(Mk.Group(l), Mk.Group(e), e, Mk.group.up(l, e, le)), fy)) : {Nt.Nat.fits(zz) == True{} : Bool}}
      +mi = Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{c}, Nt.Wd.num{1n})
      +g1 = Mk.Group.exp(Some{wb})
      +g2 = Mk.Group.exp(mi)
      +a1 = {Ao.op.at(Nt.Op.plus{}, Some{we}, g1, we, Nt.Wd.num{Mk.Group(b)}, Some{Nt.Wd.adr{x}}, {==}, Mk.group.exp(b, fb), Ao.plus(e, Mk.Group(b), x, {==}, fx)) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g1) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}}
      +a2 = {Ao.op.at(Nt.Op.plus{}, Some{we}, g2, we, Nt.Wd.num{Mk.Group(l)}, Some{Nt.Wd.adr{zz}}, {==}, group.at(mi, l, fl, O.minus(c, 1n, K.le.trans(1n, 1n+b, c, K.le.of_zero(b), lt), fl)), Ao.plus(e, Mk.Group(l), zz, {==}, fz)) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g2) == Some{Nt.Wd.adr{zz}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.tidy.walk(y, z), q, [wb, Nt.Wd.adr{g}, we, Nt.Wd.num{f}, Nt.Wd.num{k}], s0, fs, o, code, {==},
        Inr{(Agp.not.end(b, e, K.le.trans(1n+b, c, e, lt, ce)), ([wb], (Nt.Wd.adr{c}, (s0, ({==}, (nx, ([Nt.Wd.adr{x}, Nt.Wd.adr{zz}], (Nt.Wd.num{v}, (s0,
          (Ao.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g1), Nt.Wd.adr{x}, Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g2), Some{Nil{}}), [Nt.Wd.adr{zz}], a1, Ao.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{we}, g2), Nt.Wd.adr{zz}, Some{Nil{}}, Nil{}, a2, {==})),
            (lv, h)))))))))))})

# it has no mark
def step.dead(s: Nt.State, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, h: {Walk.run(q, c, g, e, f, k, s, fs) == o : Nt.Res}) ->
  D.Does(Step.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{0n}], s, fs, o):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, ([Nt.Wd.adr{c}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}], ({==}, h)))}

# it has one: its first word becomes the one of its first version
def step.bare(s: Nt.State, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +x: A.Blk, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +hb: Sp.Le(2n+b, Nat.mul(pg, Nt.Page.words())),
  +top: Agp.Tops(x, b), +hw: A.Is(ws, b, Nt.Wd.num{Ab.Head(x, b)}), h: D.Does(Live.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{1n}, Nt.Wd.num{Ab.Head(x, b)}], Mk.At(s, ws, pg, b, Nt.Wd.num{Ab.Head(Ab.Bare(x), b)}), fs, o)) ->
  D.Does(Step.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{1n}], s, fs, o):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = Nat.mul(pg, Nt.Page.words())
      +f0 = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +w = {Nt.Wd.num{Ab.Head(x, b)} : Nt.Wd}
      +v = {Nt.Wd.num{Ab.Head(Ab.Bare(x), b)} : Nt.Wd}
      +in = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), hb) : Sp.Le(1n+b, end)}
      Inr{({==}, (w, (Ao.fetch(s0, f0, Some{Nt.Wd.adr{b}}, b, w, hf, {==}, in, hw), (v, (Mk.At(s0, ws, pg, b, v), (Ab.first.exp(x, b, Ft.below(2n+b, end, cap, hb), top), (Ao.store(s0, f0, Some{Nt.Wd.adr{b}}, b, v, hf, {==}, in), h)))))))}

# there is nothing dead before it
def step.same(s: Nt.State, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +p: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +eq: {g == b : Nat}, h: {Walk.run(q, c, c, e, f, k, s, fs) == o : Nt.Res}) ->
  D.Does(Live.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{1n}, Nt.Wd.num{p}], s, fs, o):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{(O.some(Bool, Nat.is_eq(g, b), True{}, (%eq : {Nat.is_eq(g, _) == True{} : Bool}; K.eq.refl(g))), ([Nt.Wd.adr{c}, Nt.Wd.adr{c}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}], ({==}, h)))}

# the first gap, and the size of the largest one
def Pick(f: Nat, g: Nat) -> Nat:
  match f:
    case 0n:
      g
    case 1n+p:
      1n+p

def pick.exp(f: Nat, +g: Nat, +h: {Nt.Nat.fits(g) == True{} : Bool}) ->
  {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.num{f}}, Some{Nt.Wd.num{0n}}), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{g}, Nt.Wd.adr{0n}), Some{Nt.Wd.num{f}}) == Some{Nt.Wd.num{Pick(f, g)}} : Maybe<&2, Nt.Wd>}:
  match f:
    case 0n:
      Ao.num.adr(g, h)
    case 1n+_:
      {==}

def Most.exp(+x: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, x, y), y, x)

# Rt.Exp.most
def most.exp(+x: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, +a: Nat, +b: Nat, +top: Nat, +ex: {x == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}, +ey: {y == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}, +la: Sp.Le(a, top), +lb: Sp.Le(b, top), o: Sp.Alt(Sp.Le(b, a), Sp.Le(1n+a, b))) ->
  Hp.Ex(Nat, m => Sp.And({Most.exp(x, y) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}, Sp.Le(m, top))):
  match o:
    case Inl{+l}:
      (a, ((%Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.num{a}}, ex) : {Most.exp(_, y) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Nt.Wd>, y, Some{Nt.Wd.num{b}}, ey) : {Most.exp(Some{Nt.Wd.num{a}}, _) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{a}, Nt.Wd.num{b}), Some{False{}}, O.less.no(a, b, l)) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{a}}) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}; {==}), la))
    case Inr{+l}:
      (b, ((%Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.num{a}}, ex) : {Most.exp(_, y) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Nt.Wd>, y, Some{Nt.Wd.num{b}}, ey) : {Most.exp(Some{Nt.Wd.num{a}}, _) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{a}, Nt.Wd.num{b}), Some{True{}}, O.less.yes(a, b, l)) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{a}}) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}; {==}), lb))

# a gap of 2 + m words at g
def Two(+ws: List<&2, Nt.Wd>, +g: Nat, +m: Nat) -> List<&2, Nt.Wd>:
  Nt.Flat.sets(Nt.Flat.sets(ws, g, Nt.Wd.num{0n}), 1n+g, Nt.Wd.num{2n+m})

def Two.s(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +g: Nat, +m: Nat) -> Nt.State:
  Mk.At(Mk.At(s, ws, pg, g, Nt.Wd.num{0n}), Nt.Flat.sets(ws, g, Nt.Wd.num{0n}), pg, 1n+g, Nt.Wd.num{2n+m})

def span.at(+b: Nat, +g: Nat, +m: Nat, +eb: {2n+Nat.add(m, g) == b : Nat}, +fm: {Nt.Nat.fits(2n+m) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g}) == Some{Nt.Wd.num{2n+m}} : Maybe<&2, Nt.Wd>}:
  %eb : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{_}, Nt.Wd.adr{g}) == Some{Nt.Wd.num{2n+m}} : Maybe<&2, Nt.Wd>}
  +e = {Equal.trans(Nat, Nat.sub(2n+Nat.add(m, g), g), Nat.sub(Nat.add(g, 2n+m), g), 2n+m, Equal.cong(Nat, Nat, z => Nat.sub(z, g), 2n+Nat.add(m, g), Nat.add(g, 2n+m), L.ring([m, g], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, {==}, {==})), K.sub.add(g, 2n+m)) : {Nat.sub(2n+Nat.add(m, g), g) == 2n+m : Nat}}
  %e : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{2n+Nat.add(m, g)}, Nt.Wd.adr{g}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.span(2n+Nat.add(m, g), g, L.le.up(2n+m, g), (%Equal.sym(Nat, Nat.sub(2n+Nat.add(m, g), g), 2n+m, e) : {Nt.Nat.fits(_) == True{} : Bool}; fm))

# it has one, and the words from g on are dead
def step.gap(s: Nt.State, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +k2: Nat, +c: Nat, +p: Nat, +m: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +eb: {2n+Nat.add(m, g) == b : Nat}, +hb: Sp.Le(b, Nat.mul(pg, Nt.Page.words())),
  +ek: {Most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g})) == Some{Nt.Wd.num{k2}} : Maybe<&2, Nt.Wd>}, h: {Walk.run(q, c, c, e, Pick(f, g), k2, Two.s(s, ws, pg, g, m), fs) == o : Nt.Res}) ->
  D.Does(Live.code(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.adr{c}, Nt.Wd.num{1n}, Nt.Wd.num{p}], s, fs, o):
  match s:
    case Nt.State{+m0, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m0, gs, pages, max, oks} : Nt.State}
      +top = Nat.mul(pg, Nt.Page.words())
      +f0 = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +ws1 = Nt.Flat.sets(ws, g, Nt.Wd.num{0n})
      +f1 = {Nt.Wd.flat{ws1, pg} : Nt.Wd}
      +wg = {Nt.Wd.adr{g} : Nt.Wd}
      +gb = {L.lin([g, m, b], L.P{L.C{2n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (L.le.eq(2n+Nat.add(m, g), b, eb), Unit{}), {==}) : Sp.Le(2n+g, b)}
      +in1 = {K.le.trans(2n+g, b, top, gb, hb) : Sp.Le(2n+g, top)}
      +in0 = {K.le.trans(1n+g, 2n+g, top, L.le.up(1n, 1n+g), in1) : Sp.Le(1n+g, top)}
      +fg = {Ft.below(g, top, cap, K.le.trans(g, 1n+g, top, L.le.up(1n, g), in0)) : {Nt.Nat.fits(g) == True{} : Bool}}
      +fm = {Ft.below(2n+m, top, cap, K.le.trans(2n+m, b, top, L.lin([g, m, b], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (L.le.eq(2n+Nat.add(m, g), b, eb), Unit{}), {==}), hb)) : {Nt.Nat.fits(2n+m) == True{} : Bool}}
      +sp = {span.at(b, g, m, eb, fm) : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, wg) == Some{Nt.Wd.num{2n+m}} : Maybe<&2, Nt.Wd>}}
      +ls = {[Nt.Wd.adr{c}, Nt.Wd.adr{c}, Nt.Wd.adr{e}, Nt.Wd.num{Pick(f, g)}, Nt.Wd.num{k2}] : List<&2, Nt.Wd>}
      +xf = Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.num{f}}, Some{Nt.Wd.num{0n}}), Nt.Op.run(Nt.Op.span{}, wg, Nt.Wd.adr{0n}), Some{Nt.Wd.num{f}})
      +xk = Most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, wg))
      Inr{(O.some(Bool, Nat.is_eq(g, b), False{}, M.ne.lt(g, b, K.le.trans(1n+g, 2n+g, b, L.le.up(1n, 1n+g), gb))), (Nt.Wd.num{0n}, (Mk.At(s0, ws, pg, g, Nt.Wd.num{0n}), ({==}, (Ao.store(s0, f0, Some{wg}, g, Nt.Wd.num{0n}, hf, {==}, in0),
        (Nt.Wd.num{2n+m}, (Two.s(s0, ws, pg, g, m), (sp, (Ao.store(Mk.At(s0, ws, pg, g, Nt.Wd.num{0n}), f1, Nt.Op.run(Nt.Op.plus{}, wg, Nt.Wd.num{1n}), 1n+g, Nt.Wd.num{2n+m}, Ao.flat.with(s0, f1), Ao.plus(g, 1n, 1n+g, {==}, Ft.below(1n+g, top, cap, in0)), in1),
          (ls, (Ao.cons(Some{Nt.Wd.adr{c}}, Nt.Wd.adr{c}, Nt.Wds.cons(Some{Nt.Wd.adr{c}}, Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(xf, Nt.Wds.cons(xk, Some{Nil{}})))), [Nt.Wd.adr{c}, Nt.Wd.adr{e}, Nt.Wd.num{Pick(f, g)}, Nt.Wd.num{k2}], {==},
            Ao.cons(Some{Nt.Wd.adr{c}}, Nt.Wd.adr{c}, Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(xf, Nt.Wds.cons(xk, Some{Nil{}}))), [Nt.Wd.adr{e}, Nt.Wd.num{Pick(f, g)}, Nt.Wd.num{k2}], {==},
              Ao.cons(Some{Nt.Wd.adr{e}}, Nt.Wd.adr{e}, Nt.Wds.cons(xf, Nt.Wds.cons(xk, Some{Nil{}})), [Nt.Wd.num{Pick(f, g)}, Nt.Wd.num{k2}], {==},
                Ao.cons(xf, Nt.Wd.num{Pick(f, g)}, Nt.Wds.cons(xk, Some{Nil{}}), [Nt.Wd.num{k2}], pick.exp(f, g, fg), Ao.cons(xk, Nt.Wd.num{k2}, Some{Nil{}}, Nil{}, ek, {==}))))), h)))))))))))}

# The end of the walk
# -------------------

# f is 0, or a gap of ds is there
def First(+ds: List<&2, A.Blk>, +f: Nat) -> Data:
  Sp.Alt({f == 0n : Nat}, Hp.Ex(Nat, n => A.Dir.has(ds, f, A.Gap{n})))

# where the first gap ends, when the word w is after its start
def End.exp(+f: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.num{f}}, Some{Nt.Wd.num{0n}}), Some{Nt.Wd.num{0n}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{f}, w))

# the words 2 and 3 of ds are f and h
def First.end(+ds: List<&2, A.Blk>, +f: Nat, +h: Nat) -> Data:
  Sp.Alt(Sp.And({f == 0n : Nat}, {h == 0n : Nat}), Hp.Ex(Nat, n => Sp.And(A.Dir.has(ds, f, A.Gap{n}), {h == 2n+Nat.add(n, f) : Nat})))

def First.word(+ds: List<&2, A.Blk>, +f: Nat, +ws: List<&2, Nt.Wd>, +top: Nat) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, h => Sp.And(A.Is(ws, 1n+f, w), Sp.And(Sp.Le(2n+f, top), Sp.And({End.exp(f, w) == Some{Nt.Wd.num{h}} : Maybe<&2, Nt.Wd>}, First.end(ds, f, h))))))

def end.gap(+f: Nat, +n: Nat, +z: Nat, +ez: {2n+Nat.add(n, f) == z : Nat}, +low: Sp.Le(1n, f), +fz: {Nt.Nat.fits(z) == True{} : Bool}) -> {End.exp(f, Nt.Wd.num{2n+n}) == Some{Nt.Wd.num{z}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.eq{}, Nt.Wd.num{f}, Nt.Wd.num{0n}), Some{False{}}, O.some(Bool, Nat.is_eq(f, 0n), False{}, M.ne.gt(f, 0n, low))) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{0n}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{f}, Nt.Wd.num{2n+n})) == Some{Nt.Wd.num{z}} : Maybe<&2, Nt.Wd>}
  Ao.add(f, 2n+n, z, ez, fz)

def first.gap(+ds: List<&2, A.Blk>, +f: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +top: Nat, +cap: Ft.Cap(Sp.Pages.most(), top), +le: Sp.Le(A.Dir.end(ds), top), +has: A.Dir.has(ds, f, A.Gap{n}), h: Al.Block.is(A.Gap{n}, f, ws, A.Dir.end(ds))) -> First.word(ds, f, ws, top):
  ((_, (_, i)), (low, hi)) = h
  +hz = {K.le.trans(2n+Nat.add(n, f), A.Dir.end(ds), top, hi, le) : Sp.Le(2n+Nat.add(n, f), top)}
  (Nt.Wd.num{2n+n}, (2n+Nat.add(n, f), (i, (L.lin([f, n, top], L.P{L.C{2n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (hz, Unit{}), {==}),
    (end.gap(f, n, 2n+Nat.add(n, f), {==}, K.le.trans(1n, 8n, f, {==}, low), Ft.below(2n+Nat.add(n, f), top, cap, hz)), Inr{(n, (has, {==}))})))))

def first.gap.of(+ds: List<&2, A.Blk>, +f: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +top: Nat, +cap: Ft.Cap(Sp.Pages.most(), top), +le: Sp.Le(A.Dir.end(ds), top), +in: A.Dir.in(ds, ws), +has: A.Dir.has(ds, f, A.Gap{n})) -> First.word(ds, f, ws, top):
  first.gap(ds, f, n, ws, top, cap, le, has, Al.dir.block(ds, ws, f, A.Gap{n}, in, has))

def first.word(+ds: List<&2, A.Blk>, +f: Nat, +ws: List<&2, Nt.Wd>, +top: Nat, +cap: Ft.Cap(Sp.Pages.most(), top), +two: Sp.Le(8n, top), +le: Sp.Le(A.Dir.end(ds), top), +in: A.Dir.in(ds, ws), h: First(ds, f)) -> First.word(ds, f, ws, top):
  match h:
    case Inl{+z}:
      %Equal.sym(Nat, f, 0n, z) : First.word(ds, _, ws, top)
      (A.At(ws, 1n), (0n, ({==}, (K.le.trans(2n, 8n, top, {==}, two), ({==}, Inl{({==}, {==})})))))
    case Inr{Tuple{+n, has}}:
      first.gap.of(ds, f, n, ws, top, cap, le, in, has)

# the register Reg.top
def Top.is(s: Nt.State, +tp: Nat) -> Data:
  match s:
    case Nt.State{_, gs, _, _, _}:
      {Nt.Wds.get(gs, Nt.Reg.top()) == Some{Nt.Wd.adr{tp}} : Maybe<&2, Nt.Wd>}

def top.with(s: Nt.State, +f: Nt.Wd, +tp: Nat, h: Top.is(s, tp)) -> Top.is(Ao.With(s, f), tp):
  match s:
    case Nt.State{_, _, _, _, _}:
      h

# the words that arrays may take before the next sweep
def Left.exp(+z: Nat, +y: Rt.Layout, +tp: Nat, +g: Nat) -> Maybe<&2, Nt.Wd>:
  Most.exp(Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{z}), Most.exp(Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{tp}, Nt.Wd.adr{Rt.Layout.old(y)}), Mk.Half.exp(Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{g}, Nt.Wd.adr{0n}))))

def Fit.num(+x: Maybe<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nat, m => Sp.And({x == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}, {Nt.Nat.fits(m) == True{} : Bool}))

def most.fit(+x: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, +a: Nat, +b: Nat, +ex: {x == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}, +ey: {y == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fb: {Nt.Nat.fits(b) == True{} : Bool}, o: Sp.Alt(Sp.Le(b, a), Sp.Le(1n+a, b))) -> Fit.num(Most.exp(x, y)):
  match o:
    case Inl{+l}:
      (a, ((%Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.num{a}}, ex) : {Most.exp(_, y) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Nt.Wd>, y, Some{Nt.Wd.num{b}}, ey) : {Most.exp(Some{Nt.Wd.num{a}}, _) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{a}, Nt.Wd.num{b}), Some{False{}}, O.less.no(a, b, l)) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{a}}) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}; {==}), fa))
    case Inr{+l}:
      (b, ((%Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.num{a}}, ex) : {Most.exp(_, y) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Nt.Wd>, y, Some{Nt.Wd.num{b}}, ey) : {Most.exp(Some{Nt.Wd.num{a}}, _) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{a}, Nt.Wd.num{b}), Some{True{}}, O.less.yes(a, b, l)) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{a}}) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}; {==}), fb))

def most.num(+x: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Nt.Wd>, +a: Nat, +ex: {x == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}, +fa: {Nt.Nat.fits(a) == True{} : Bool}, h: Fit.num(y)) -> Fit.num(Most.exp(x, y)):
  (+b, (+ey, +fb)) = h
  most.fit(x, y, a, b, ex, ey, fa, fb, M.le.or(b, a))

def sub.le(+a: Nat, +b: Nat, le: Sp.Le(b, a)) -> Sp.Le(Nat.sub(a, b), a):
  +d = Nat.sub(a, b)
  %K.le.sub(b, a, le) : Sp.Le(d, _)
  L.le.up(b, d)

def left.exp(+z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +y: Rt.Layout, +tp: Nat, +g: Nat, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +fg: {Nt.Nat.fits(g) == True{} : Bool}) -> Fit.num(Left.exp(z, y, tp, g)):
  +o = Rt.Layout.old(y)
  +d = Nat.sub(tp, o)
  +x = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{g}, Nt.Wd.adr{0n})
  +fd = {Ak.fits.less(d, tp, sub.le(tp, o, ot), ft) : {Nt.Nat.fits(d) == True{} : Bool}}
  most.num(Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{z}), Most.exp(Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{tp}, Nt.Wd.adr{o}), Mk.Half.exp(x)), Ft.Words(z), Ao.mul(Nt.Page.words(), z, fz), fz,
    most.num(Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{tp}, Nt.Wd.adr{o}), Mk.Half.exp(x), d, O.span(tp, o, ot, fd), fd, (Nt.Nat.half(g), (Mk.half.exp(x, g, fg, Ao.num.adr(g, fg)), Ak.fits.less(Nt.Nat.half(g), g, Mk.half.le(g), fg)))))

def End.puts(+g: Nat, +f: Nat, +h: Nat, +k: Nat, +m: Nat) -> List<&2, Am.Put>:
  [Am.Put{0n, Nt.Wd.num{g}}, Am.Put{2n, Nt.Wd.num{f}}, Am.Put{3n, Nt.Wd.num{h}}, Am.Put{6n, Nt.Wd.num{k}}, Am.Put{4n, Nt.Wd.num{m}}]

def End.s(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +g: Nat, +f: Nat, +h: Nat, +k: Nat, +m: Nat) -> Nt.State:
  +w1 = Nt.Flat.sets(ws, 0n, Nt.Wd.num{g})
  +w2 = Nt.Flat.sets(w1, 2n, Nt.Wd.num{f})
  +w3 = Nt.Flat.sets(w2, 3n, Nt.Wd.num{h})
  +w4 = Nt.Flat.sets(w3, 6n, Nt.Wd.num{k})
  Mk.At(Mk.At(Mk.At(Mk.At(Mk.At(s, ws, pg, 0n, Nt.Wd.num{g}), w1, pg, 2n, Nt.Wd.num{f}), w2, pg, 3n, Nt.Wd.num{h}), w3, pg, 6n, Nt.Wd.num{k}), w4, pg, 4n, Nt.Wd.num{m})

def walk.end(s: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +w: Nt.Wd, +h: Nat, +m: Nat, +tp: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +be: {b == e : Nat}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +fg: {Nt.Nat.fits(g) == True{} : Bool}, +iw: A.Is(Nt.Flat.sets(Nt.Flat.sets(ws, 0n, Nt.Wd.num{g}), 2n, Nt.Wd.num{f}), 1n+f, w), +hw: Sp.Le(2n+f, Nat.mul(pg, Nt.Page.words())), +eh: {End.exp(f, w) == Some{Nt.Wd.num{h}} : Maybe<&2, Nt.Wd>},
  +tt: Top.is(s, tp), +em: {Left.exp(z, y, tp, g) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}) -> {Walk.run(1n+q, b, g, e, f, k, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, End.s(s, ws, pg, g, f, h, k, m)} : Nt.Res}:
  match s:
    case Nt.State{+m0, +gs, +pages, +max, +oks}:
      (code, _) = found
      +s0 = {Nt.State{m0, gs, pages, max, oks} : Nt.State}
      +top = Nat.mul(pg, Nt.Page.words())
      +w1 = Nt.Flat.sets(ws, 0n, Nt.Wd.num{g})
      +w2 = Nt.Flat.sets(w1, 2n, Nt.Wd.num{f})
      +w3 = Nt.Flat.sets(w2, 3n, Nt.Wd.num{h})
      +w4 = Nt.Flat.sets(w3, 6n, Nt.Wd.num{k})
      +w5 = Nt.Flat.sets(w4, 4n, Nt.Wd.num{m})
      +s1 = Mk.At(s0, ws, pg, 0n, Nt.Wd.num{g})
      +s2 = Mk.At(s1, w1, pg, 2n, Nt.Wd.num{f})
      +s3 = Mk.At(s2, w2, pg, 3n, Nt.Wd.num{h})
      +s4 = Mk.At(s3, w3, pg, 6n, Nt.Wd.num{k})
      +s5 = Mk.At(s4, w4, pg, 4n, Nt.Wd.num{m})
      D.fun.run(Rt.Fun.tidy.walk(y, z), q, [Nt.Wd.adr{b}, Nt.Wd.adr{g}, Nt.Wd.adr{e}, Nt.Wd.num{f}, Nt.Wd.num{k}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s5}, code, {==},
        Inl{(O.some(Bool, Nat.is_eq(b, e), True{}, (%be : {Nat.is_eq(b, _) == True{} : Bool}; K.eq.refl(b))),
          (Nt.Wd.num{g}, (s1, (Ao.num.adr(g, fg), (Ao.store(s0, Nt.Wd.flat{ws, pg}, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{g}, hf, {==}, K.le.trans(1n, 8n, top, {==}, t8)),
            (Nt.Wd.num{f}, (s2, ({==}, (Ao.store(s1, Nt.Wd.flat{w1, pg}, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{f}, Ao.flat.with(s0, Nt.Wd.flat{w1, pg}), {==}, K.le.trans(3n, 8n, top, {==}, t8)),
              (w, (Ao.fetch(s2, Nt.Wd.flat{w2, pg}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{1n}, Nt.Wd.num{f}), 1n+f, w, Ao.flat.with(s1, Nt.Wd.flat{w2, pg}), Ao.plus(1n, f, 1n+f, K.add.comm(f, 1n), Ft.below(1n+f, top, cap, K.le.trans(1n+f, 2n+f, top, L.le.up(1n, 1n+f), hw))), hw, iw),
                (Nt.Wd.num{h}, (s3, (eh, (Ao.store(s2, Nt.Wd.flat{w2, pg}, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{h}, Ao.flat.with(s1, Nt.Wd.flat{w2, pg}), {==}, K.le.trans(4n, 8n, top, {==}, t8)),
                  (Nt.Wd.num{k}, (s4, ({==}, (Ao.store(s3, Nt.Wd.flat{w3, pg}, Some{Nt.Wd.adr{6n}}, 6n, Nt.Wd.num{k}, Ao.flat.with(s2, Nt.Wd.flat{w3, pg}), {==}, K.le.trans(7n, 8n, top, {==}, t8)),
                    (Nt.Wd.num{m}, (s5, ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(gs, 4n), Some{Nt.Wd.adr{tp}}, tt) : {Most.exp(Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{z}), Most.exp(Nt.Exp.op.run(Nt.Op.span{}, _, Some{Nt.Wd.adr{Rt.Layout.old(y)}}), Mk.Half.exp(Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{g}, Nt.Wd.adr{0n})))) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}; em),
                      (Ao.store(s4, Nt.Wd.flat{w4, pg}, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{m}, Ao.flat.with(s3, Nt.Wd.flat{w4, pg}), {==}, K.le.trans(5n, 8n, top, {==}, t8)), (Nt.Wd.num{0n}, ({==}, {==})))))))))))))))))))))))))})

# What stays of the first words
def Low(+ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat) -> Data:
  Sp.And(Sp.Alt(Sp.And(A.Is(ws, 1n, Nt.Wd.num{0n}), {pg == 1n : Nat}), A.Is(ws, 1n, Nt.Wd.num{Nat.mul(pg, Nt.Page.words())})), Sp.And(A.Is(ws, 5n, Nt.Wd.num{0n}), Sp.And(Sp.Le(1n, pg), Sp.Le(pg, max))))

def low.out(+ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +o1: Am.Out(ps, 1n, 2n), +o5: Am.Out(ps, 5n, 6n), h: Low(ws, pg, max)) -> Low(Am.Puts(ps, ws), pg, max):
  (a, (b, c)) = h
  (Af.w.one(pg, Nat.mul(pg, Nt.Page.words()), ws, ps, o1, a), (Am.is.out(ps, ws, 5n, 6n, 5n, Nt.Wd.num{0n}, {==}, {==}, o5, b), c))

def end.gap.at(+es: List<&2, A.Blk>, +f: Nat, +h: Nat, +ws: List<&2, Nt.Wd>, +i2: A.Is(ws, 2n, Nt.Wd.num{f}), +i3: A.Is(ws, 3n, Nt.Wd.num{h}), o: First.end(es, f, h)) -> A.Gap.at(es, ws):
  match o:
    case Inl{Tuple{zf, zh}}:
      Inl{((%zf : A.Is(ws, 2n, Nt.Wd.num{_}); i2), (%zh : A.Is(ws, 3n, Nt.Wd.num{_}); i3))}
    case Inr{Tuple{+n, Tuple{has, eh}}}:
      Inr{(f, (n, (has, (i2, (%eh : A.Is(ws, 3n, Nt.Wd.num{_}); i3)))))}

def end.puts(+x: Nat, +w: Nt.Wd, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +o: Am.Out(ps, x, 1n+x)) -> A.Is(Am.Puts(Con{Am.Put{x, w}, ps}, ws), x, w):
  Am.is.out(ps, Nt.Flat.sets(ws, x, w), x, 1n+x, x, w, K.le.refl(x), K.le.refl(x), o, Am.sets.same(ws, x, w))

def end.flat.of(+es: List<&2, A.Blk>, +g: Nat, +f: Nat, +h: Nat, +k: Nat, +m: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +in: A.Dir.in(es, ws), +eg: {A.Dir.end(es) == g : Nat}, +gt: Sp.Le(g, Nat.mul(pg, Nt.Page.words())), +ff: {Nt.Nat.fits(k) == True{} : Bool}, +fm: {Nt.Nat.fits(m) == True{} : Bool}, +o: First.end(es, f, h), +bs: Ab.Bares(es), low: Low(Am.Puts(End.puts(g, f, h, k, m), ws), pg, max)) ->
  A.Flat.is(Nt.Wd.flat{Am.Puts(End.puts(g, f, h, k, m), ws), pg}, es, max):
  (w1x, (n5, (one, pm))) = low
  +ps = End.puts(g, f, h, k, m)
  +xs = Am.Puts(ps, ws)
  +p4 = {[Am.Put{4n, Nt.Wd.num{m}}] : List<&2, Am.Put>}
  +p3 = {Con{Am.Put{6n, Nt.Wd.num{k}}, p4} : List<&2, Am.Put>}
  +p2 = {Con{Am.Put{3n, Nt.Wd.num{h}}, p3} : List<&2, Am.Put>}
  +p1 = {Con{Am.Put{2n, Nt.Wd.num{f}}, p2} : List<&2, Am.Put>}
  +w1 = Nt.Flat.sets(ws, 0n, Nt.Wd.num{g})
  +w2 = Nt.Flat.sets(w1, 2n, Nt.Wd.num{f})
  +w3 = Nt.Flat.sets(w2, 3n, Nt.Wd.num{h})
  +w4 = Nt.Flat.sets(w3, 6n, Nt.Wd.num{k})
  +i0 = {end.puts(0n, Nt.Wd.num{g}, p1, ws, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))) : A.Is(xs, 0n, Nt.Wd.num{g})}
  +i2 = {end.puts(2n, Nt.Wd.num{f}, p2, w1, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{})))) : A.Is(xs, 2n, Nt.Wd.num{f})}
  +i3 = {end.puts(3n, Nt.Wd.num{h}, p3, w2, (Inr{{==}}, (Inr{{==}}, Unit{}))) : A.Is(xs, 3n, Nt.Wd.num{h})}
  +i6 = {end.puts(6n, Nt.Wd.num{k}, p4, w3, (Inl{{==}}, Unit{})) : A.Is(xs, 6n, Nt.Wd.num{k})}
  +i4 = {end.puts(4n, Nt.Wd.num{m}, Nil{}, w4, Unit{}) : A.Is(xs, 4n, Nt.Wd.num{m})}
  (Am.dir.out(es, ps, ws, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))))), in),
    ((Inr{(%Equal.sym(Nat, A.Dir.end(es), g, eg) : A.Is(xs, 0n, Nt.Wd.num{_}); i0)}, (end.gap.at(es, f, h, xs, i2, i3, o), ((m, (i4, fm)), (Ab.bares.log(es, xs, n5, bs), (k, (i6, ff)))))),
      (w1x, ((%Equal.sym(Nat, A.Dir.end(es), g, eg) : Sp.Le(_, Nat.mul(pg, Nt.Page.words())); gt), (one, pm)))))

def end.flat(+es: List<&2, A.Blk>, +g: Nat, +f: Nat, +h: Nat, +k: Nat, +m: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +in: A.Dir.in(es, ws), +eg: {A.Dir.end(es) == g : Nat}, +gt: Sp.Le(g, Nat.mul(pg, Nt.Page.words())), +ff: {Nt.Nat.fits(k) == True{} : Bool}, +fm: {Nt.Nat.fits(m) == True{} : Bool}, +o: First.end(es, f, h), +bs: Ab.Bares(es), low: Low(ws, pg, max)) ->
  A.Flat.is(Nt.Wd.flat{Am.Puts(End.puts(g, f, h, k, m), ws), pg}, es, max):
  end.flat.of(es, g, f, h, k, m, ws, pg, max, in, eg, gt, ff, fm, o, bs, low.out(End.puts(g, f, h, k, m), ws, pg, max, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))), (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))), low))

# The blocks that are left, the lowest one first
# ----------------------------------------------

def Up.end(xs: List<&2, A.Blk>, +b: Nat) -> Nat:
  match xs:
    case Nil{}:
      b
    case Con{x, rest}:
      Up.end(rest, Nat.add(A.Blk.size(x), b))

def Up.len(xs: List<&2, A.Blk>) -> Nat:
  List.length(&2, A.Blk, xs)

def Up.in(xs: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Sp.And(Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b)), Up.in(rest, ws, Nat.add(A.Blk.size(x), b)))

# es has the blocks xs that have a mark, with their first versions only
def Up.kept(xs: List<&2, A.Blk>, +b: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Sp.And(Sp.Alt(Dead(ws, e, b, x), A.Dir.has(es, b, Ab.Bare(x))), Up.kept(rest, Nat.add(A.Blk.size(x), b), es, ws, e))

def up.end.le(xs: List<&2, A.Blk>, +b: Nat) -> Sp.Le(b, Up.end(xs, b)):
  match xs:
    case Nil{}:
      K.le.refl(b)
    case Con{+x, +rest}:
      +c = Nat.add(A.Blk.size(x), b)
      K.le.trans(b, c, Up.end(rest, c), L.le.up(A.Blk.size(x), b), up.end.le(rest, c))

# words below b change
def out.under(ps: List<&2, Am.Put>, +a: Nat, +b: Nat, +c: Nat, +hi: Nat, +le: Sp.Le(a, b), h: Au.Inside(ps, c, a)) -> Am.Out(ps, b, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, +rest} Tuple{Tuple{_, lt}, more}:
      (Inl{K.le.trans(1n+x, a, b, lt, le)}, out.under(rest, a, b, c, hi, le, more))

def up.out(xs: List<&2, A.Blk>, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +c: Nat, +a: Nat, +b: Nat, +le: Sp.Le(a, b), +i: Au.Inside(ps, c, a), h: Up.in(xs, ws, b)) -> Up.in(xs, Am.Puts(ps, ws), b):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+fine, in}, more}:
      +d = Nat.add(A.Blk.size(x), b)
      ((fine, Am.blk.out(x, ps, ws, b, fine, out.under(ps, a, b, c, d, le, i), in)), up.out(rest, ps, ws, c, a, d, K.le.trans(a, b, d, le, L.le.up(A.Blk.size(x), b)), i, more))

def bits.out(n: Nat, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +c: Nat, +a: Nat, +x: Nat, +le: Sp.Le(a, x), +i: Au.Inside(ps, c, a), h: Mk.Bits(n, ws, x)) -> Mk.Bits(n, Am.Puts(ps, ws), x):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{Inl{z}, more}:
      (Inl{Am.is.out(ps, ws, x, 1n+x, x, Nt.Wd.num{0n}, K.le.refl(x), K.le.refl(x), out.under(ps, a, x, c, 1n+x, le, i), z)}, bits.out(p, ps, ws, c, a, 1n+x, K.le.trans(a, x, 1n+x, le, L.le.up(1n, x)), i, more))
    case 1n+(+p) Tuple{Inr{z}, more}:
      (Inr{Am.is.out(ps, ws, x, 1n+x, x, Nt.Wd.num{1n}, K.le.refl(x), K.le.refl(x), out.under(ps, a, x, c, 1n+x, le, i), z)}, bits.out(p, ps, ws, c, a, 1n+x, K.le.trans(a, x, 1n+x, le, L.le.up(1n, x)), i, more))

# the marks were 0 before the writes
def zeros.back(n: Nat, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +c: Nat, +a: Nat, +x: Nat, +le: Sp.Le(a, x), +i: Au.Inside(ps, c, a), h: Li.Zeros(n, Am.Puts(ps, ws), x)) -> Li.Zeros(n, ws, x):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{z, more}:
      (Equal.trans(Nt.Wd, A.At(ws, x), A.At(Am.Puts(ps, ws), x), Nt.Wd.num{0n}, Equal.sym(Nt.Wd, A.At(Am.Puts(ps, ws), x), A.At(ws, x), Am.puts.out(ps, ws, x, 1n+x, x, K.le.refl(x), K.le.refl(x), out.under(ps, a, x, c, 1n+x, le, i))), z),
        zeros.back(p, ps, ws, c, a, 1n+x, K.le.trans(a, x, 1n+x, le, L.le.up(1n, x)), i, more))

def kept.back(xs: List<&2, A.Blk>, +b: Nat, +es: List<&2, A.Blk>, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +c: Nat, +a: Nat, +e: Nat, +le: Sp.Le(a, e), +i: Au.Inside(ps, c, a), h: Up.kept(xs, b, es, Am.Puts(ps, ws), e)) -> Up.kept(xs, b, es, ws, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Inr{k}, more}:
      (Inr{k}, kept.back(rest, Nat.add(A.Blk.size(x), b), es, ps, ws, c, a, e, le, i, more))
    case Con{+x, +rest} Tuple{Inl{d}, more}:
      (Inl{zeros.back(1n+Span(b, x), ps, ws, c, a, Nat.add(Mk.Group(b), e), K.le.trans(a, e, Nat.add(Mk.Group(b), e), le, L.le.up(Mk.Group(b), e)), i, d)}, kept.back(rest, Nat.add(A.Blk.size(x), b), es, ps, ws, c, a, e, le, i, more))

def bits.take(n: Nat, +m: Nat, +ws: List<&2, Nt.Wd>, +x: Nat, le: Sp.Le(n, m), h: Mk.Bits(m, ws, x)) -> Mk.Bits(n, ws, x):
  match n m le h:
    case 0n _ _ _:
      Unit{}
    case 1n+(+p) 0n no _:
      K.ff(Mk.Bits(1n+p, ws, x), no)
    case 1n+(+p) 1n+(+q) l Tuple{b, more}:
      (b, bits.take(p, q, ws, 1n+x, l, more))

# the n marks from a + x on
def bits.at(a: Nat, m: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +x: Nat, +le: Sp.Le(Nat.add(a, n), m), h: Mk.Bits(m, ws, x)) -> Mk.Bits(n, ws, Nat.add(a, x)):
  match a m h:
    case 0n +m0 h0:
      bits.take(n, m0, ws, x, le, h0)
    case 1n+(+p) 0n _:
      K.ff(Mk.Bits(n, ws, Nat.add(1n+p, x)), le)
    case 1n+(+p) 1n+(+q) Tuple{_, more}:
      %L.ring([p, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}) : Mk.Bits(n, ws, _)
      bits.at(p, q, n, ws, 1n+x, le, more)

# es ends with the blocks es0
def Sub(+es0: List<&2, A.Blk>, es: List<&2, A.Blk>) -> Data:
  match es:
    case Nil{}:
      {es0 == Nil{} : List<&2, A.Blk>}
    case Con{+x, +rest}:
      Sp.Alt({es0 == Con{x, rest} : List<&2, A.Blk>}, Sub(es0, rest))

def sub.refl(es: List<&2, A.Blk>) -> Sub(es, es):
  match es:
    case Nil{}:
      {==}
    case Con{_, _}:
      Inl{{==}}

def rest.of(xs: List<&2, A.Blk>) -> List<&2, A.Blk>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def Is.con(xs: List<&2, A.Blk>) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def sub.down(es: List<&2, A.Blk>, +x: A.Blk, +es0: List<&2, A.Blk>, h: Sub(Con{x, es0}, es)) -> Sub(es0, es):
  match es h:
    case Nil{} e:
      Empty.absurd(Sub(es0, Nil{}), (%e : Is.con(_); Unit{}))
    case Con{+y, +rest} Inl{+e}:
      Inr{(%Equal.sym(List<&2, A.Blk>, es0, rest, Equal.cong(List<&2, A.Blk>, List<&2, A.Blk>, l => rest.of(l), Con{x, es0}, Con{y, rest}, e)) : Sub(_, rest); sub.refl(rest))}
    case Con{+y, +rest} Inr{more}:
      Inr{sub.down(rest, x, es0, more)}

def sub.has(es: List<&2, A.Blk>, +es0: List<&2, A.Blk>, +b: Nat, +x: A.Blk, h: Sub(es0, es), has: A.Dir.has(es0, b, x)) -> A.Dir.has(es, b, x):
  match es h:
    case Nil{} +e:
      %e : A.Dir.has(_, b, x)
      has
    case Con{+y, +rest} Inl{+e}:
      %e : A.Dir.has(_, b, x)
      has
    case Con{+y, +rest} Inr{more}:
      Inr{sub.has(rest, es0, b, x, more, has)}

# The run
# -------

# the words from g to b are dead: there are none, or there is room for a gap
def Space(+g: Nat, +b: Nat) -> Data:
  Sp.Alt({g == b : Nat}, Hp.Ex(Nat, m => {2n+Nat.add(m, g) == b : Nat}))

# the walk stands at b, where the blocks xs start, and es has the ones that stay
def Stand(+xs: List<&2, A.Blk>, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat) -> Data:
  Sp.And(Sp.And(A.Dir.in(es, ws), Sp.And({A.Dir.end(es) == g : Nat}, Space(g, b))), Sp.And(Sp.And(First(es, f), Sp.Le(k, Nat.mul(pg, Nt.Page.words()))),
    Sp.And(Up.in(xs, ws, b), Sp.And(Mk.Bits(1n+Mk.Group(e), ws, e), Sp.And(Low(ws, pg, max), Ab.Bares(es))))))

# the walk made gaps of the blocks with no mark, and of no other one
def Swept(+xs: List<&2, A.Blk>, +b: Nat, +es0: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +max: Nat, +e: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, es => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), es, max), Sp.And(Sub(es0, es), Up.kept(xs, b, es, ws, e)))))))

def Walk.less(+xs: List<&2, A.Blk>, +q: Nat, +b: Nat, +e: Nat, +pg: Nat, +max: Nat, +tp: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+s: Nt.State -> @+ws: List<&2, Nt.Wd> -> @+es: List<&2, A.Blk> -> @+g: Nat -> @+f: Nat -> @+k: Nat -> {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> Top.is(s, tp) -> Stand(xs, b, g, e, f, k, es, ws, pg, max) -> Swept(xs, b, es, ws, max, e, s, Walk.run(q, b, g, e, f, k, s, fs))

def end.word(+g: Nat, +f: Nat, +k: Nat, +b: Nat, +e: Nat, +w: Nt.Wd, +h: Nat, +m: Nat, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +be: {b == e : Nat}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +gt: Sp.Le(g, Nat.mul(pg, Nt.Page.words())), +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +in: A.Dir.in(es, ws), +eg: {A.Dir.end(es) == g : Nat}, +low: Low(ws, pg, max), +bs: Ab.Bares(es),
  +iw: A.Is(Nt.Flat.sets(Nt.Flat.sets(ws, 0n, Nt.Wd.num{g}), 2n, Nt.Wd.num{f}), 1n+f, w), +hw: Sp.Le(2n+f, Nat.mul(pg, Nt.Page.words())), +eh: {End.exp(f, w) == Some{Nt.Wd.num{h}} : Maybe<&2, Nt.Wd>}, +o: First.end(es, f, h), +em: {Left.exp(z, y, tp, g) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}, +fm: {Nt.Nat.fits(m) == True{} : Bool}) ->
  Swept(Nil{}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  +top = Nat.mul(pg, Nt.Page.words())
  +w1 = Nt.Flat.sets(ws, 0n, Nt.Wd.num{g})
  +w2 = Nt.Flat.sets(w1, 2n, Nt.Wd.num{f})
  +w3 = Nt.Flat.sets(w2, 3n, Nt.Wd.num{h})
  +w4 = Nt.Flat.sets(w3, 6n, Nt.Wd.num{k})
  +w5 = Nt.Flat.sets(w4, 4n, Nt.Wd.num{m})
  +s1 = Mk.At(s, ws, pg, 0n, Nt.Wd.num{g})
  +s2 = Mk.At(s1, w1, pg, 2n, Nt.Wd.num{f})
  +s3 = Mk.At(s2, w2, pg, 3n, Nt.Wd.num{h})
  +s4 = Mk.At(s3, w3, pg, 6n, Nt.Wd.num{k})
  +s5 = Mk.At(s4, w4, pg, 4n, Nt.Wd.num{m})
  (s5, (es, (walk.end(s, y, z, q, b, g, e, f, k, w, h, m, tp, ws, pg, fs, found, hf, cap, be, t8, Ft.below(g, top, cap, gt), iw, hw, eh, tt, em),
    (Ak.step.moves(s, s4, Nt.Wd.flat{w5, pg}, Ak.step.moves(s, s3, Nt.Wd.flat{w4, pg}, Ak.step.moves(s, s2, Nt.Wd.flat{w3, pg}, Ak.step.moves(s, s1, Nt.Wd.flat{w2, pg}, As.moves.with(s, Nt.Wd.flat{w1, pg}))))),
      ((%Equal.sym(Nt.Wd, Nt.State.flat(s5), Nt.Wd.flat{w5, pg}, Ao.flat.with(s4, Nt.Wd.flat{w5, pg})) : A.Flat.is(_, es, max); end.flat(es, g, f, h, k, m, ws, pg, max, in, eg, gt, Ft.below(k, top, cap, kt), fm, o, bs, low)), (sub.refl(es), Unit{}))))))

def end.left(+g: Nat, +f: Nat, +k: Nat, +b: Nat, +e: Nat, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +be: {b == e : Nat}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +gt: Sp.Le(g, Nat.mul(pg, Nt.Page.words())), +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +in: A.Dir.in(es, ws), +eg: {A.Dir.end(es) == g : Nat}, +low: Low(ws, pg, max), +bs: Ab.Bares(es),
  h: First.word(es, f, Nt.Flat.sets(Nt.Flat.sets(ws, 0n, Nt.Wd.num{g}), 2n, Nt.Wd.num{f}), Nat.mul(pg, Nt.Page.words())), n: Fit.num(Left.exp(z, y, tp, g))) -> Swept(Nil{}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  (+w, (+h0, (iw, (hw, (eh, o))))) = h
  (+m, (em, fm)) = n
  end.word(g, f, k, b, e, w, h0, m, y, z, q, tp, s, es, ws, pg, max, fs, found, hf, cap, be, t8, gt, kt, tt, in, eg, low, bs, iw, hw, eh, o, em, fm)

def space.le(+g: Nat, +b: Nat, h: Space(g, b)) -> Sp.Le(g, b):
  match h:
    case Inl{e}:
      L.le.eq(g, b, e)
    case Inr{Tuple{+m, e}}:
      L.lin([g, m, b], L.V{0n}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (L.le.eq(2n+Nat.add(m, g), b, e), Unit{}), {==})

# the walk is at the end
def walk.nil(+b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +y: Rt.Layout, +z: Nat, +q: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +be: {b == e : Nat}, +et: Sp.Le(e, Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, h: Stand(Nil{}, b, g, e, f, k, es, ws, pg, max)) -> Swept(Nil{}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  ((+in, (+eg, sp)), ((fst, kt), (_, (_, (low, bs))))) = h
  +top = Nat.mul(pg, Nt.Page.words())
  +gt = {K.le.trans(g, b, top, space.le(g, b, sp), K.le.trans(b, e, top, L.le.eq(b, e, be), et)) : Sp.Le(g, top)}
  +le = {(%Equal.sym(Nat, A.Dir.end(es), g, eg) : Sp.Le(_, top); gt) : Sp.Le(A.Dir.end(es), top)}
  +t8 = {K.le.trans(8n, A.Dir.end(es), top, Am.end.low(es), le) : Sp.Le(8n, top)}
  +ps = {[Am.Put{0n, Nt.Wd.num{g}}, Am.Put{2n, Nt.Wd.num{f}}] : List<&2, Am.Put>}
  end.left(g, f, k, b, e, y, z, q, tp, s, es, ws, pg, max, fs, found, hf, cap, be, t8, gt, kt, tt, in, eg, low, bs,
    first.word(es, f, Am.Puts(ps, ws), top, cap, t8, le, Am.dir.out(es, ps, ws, (Inl{{==}}, (Inl{{==}}, Unit{})), in), fst), left.exp(z, fz, y, tp, g, ot, ft, Ft.below(g, top, cap, gt)))

def swept.dead(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +max: Nat, +e: Nat, +s: Nt.State, +r: Nt.Res, +o: Nt.Res, +d: Dead(ws, e, b, x), up: @+w: Nt.Res -> {r == w : Nt.Res} -> {o == w : Nt.Res}, h: Swept(rest, Nat.add(A.Blk.size(x), b), es, ws, max, e, s, r)) -> Swept(Con{x, rest}, b, es, ws, max, e, s, o):
  (+t, (+fs, (er, (mv, (is0, (sub, kept)))))) = h
  (t, (fs, (up(Nt.Res.ret{Nt.Wd.num{0n}, t}, er), (mv, (is0, (sub, (Inl{d}, kept)))))))

def swept.put(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +es: List<&2, A.Blk>, +es2: List<&2, A.Blk>, +ps: List<&2, Am.Put>, +c: Nat, +a: Nat, +ws: List<&2, Nt.Wd>, +max: Nat, +e: Nat, +s: Nt.State, +s1: Nt.State, +r: Nt.Res, +o: Nt.Res, +i: Au.Inside(ps, c, a), +le: Sp.Le(a, e), +e2: {A.Dir.end(es2) == b : Nat}, mv1: As.Moves(s, s1),
  down: @+fs: List<&2, A.Blk> -> Sub(es2, fs) -> Sub(es, fs), up: @+w: Nt.Res -> {r == w : Nt.Res} -> {o == w : Nt.Res}, h: Swept(rest, Nat.add(A.Blk.size(x), b), Con{Ab.Bare(x), es2}, Am.Puts(ps, ws), max, e, s1, r)) -> Swept(Con{x, rest}, b, es, ws, max, e, s, o):
  (+t, (+fs, (er, (mv, (is0, (+sub, kept)))))) = h
  (t, (fs, (up(Nt.Res.ret{Nt.Wd.num{0n}, t}, er), (As.moves.trans(s, s1, t, mv1, mv), (is0, (down(fs, sub.down(fs, Ab.Bare(x), es2, sub)),
    (Inr{sub.has(fs, Con{Ab.Bare(x), es2}, b, Ab.Bare(x), sub, Inl{(e2, {==})})}, kept.back(rest, Nat.add(A.Blk.size(x), b), fs, ps, ws, c, a, e, le, i, kept))))))))

def first.con(+x: A.Blk, +es: List<&2, A.Blk>, +f: Nat, h: First(es, f)) -> First(Con{x, es}, f):
  match h:
    case Inl{z}:
      Inl{z}
    case Inr{Tuple{+n, has}}:
      Inr{(n, Inr{has})}

def pick.first(f: Nat, +g: Nat, +m: Nat, +es: List<&2, A.Blk>, +eg: {A.Dir.end(es) == g : Nat}, h: First(es, f)) -> First(Con{A.Gap{m}, es}, Pick(f, g)):
  match f:
    case 0n:
      Inr{(m, Inl{(eg, {==})})}
    case 1n+(+p):
      first.con(A.Gap{m}, es, 1n+p, h)

def space.dead(+s: Nat, +g: Nat, +b: Nat, +two: Sp.Le(2n, s), h: Space(g, b)) -> Space(g, Nat.add(s, b)):
  match h:
    case Inl{e}:
      %e : Space(g, Nat.add(s, _))
      +m = Nat.sub(s, 2n)
      Inr{(m, Equal.cong(Nat, Nat, z => Nat.add(z, g), 2n+m, s, K.le.sub(2n, s, two)))}
    case Inr{Tuple{+m, e}}:
      %e : Space(g, Nat.add(s, _))
      Inr{(Nat.add(s, m), L.ring([s, m, g], L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}}, {==}, {==}))}

def stand.dead(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, h: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max)) -> Stand(rest, Nat.add(A.Blk.size(x), b), g, e, f, k, es, ws, pg, max):
  ((in, (eg, sp)), (fk, ((_, up), more))) = h
  ((in, (eg, space.dead(A.Blk.size(x), g, b, Agp.size.two(x), sp))), (fk, (up, more)))

def block.lt(+x: A.Blk, +b: Nat) -> Sp.Le(1n+b, Nat.add(A.Blk.size(x), b)):
  L.lin([A.Blk.size(x), b], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{2n}, L.V{0n}}], (Agp.size.two(x), Unit{}), {==})

# the block x at b stays, and has its first version only
def Stay(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat) -> Data:
  Sp.And(Sp.And(A.Dir.in(es, ws), Sp.And({A.Dir.end(es) == g : Nat}, Space(g, b))), Sp.And(Sp.And(First(es, f), Sp.Le(k, Nat.mul(pg, Nt.Page.words()))),
    Sp.And(Sp.And(Sp.And(A.Blk.fine(Ab.Bare(x), b), A.Blk.in(Ab.Bare(x), ws, b)), Up.in(rest, ws, Nat.add(A.Blk.size(x), b))), Sp.And(Mk.Bits(1n+Mk.Group(e), ws, e), Sp.And(Low(ws, pg, max), Ab.Bares(es))))))

def Head.put(+x: A.Blk, +b: Nat) -> Am.Put:
  Am.Put{b, Nt.Wd.num{Ab.Head(Ab.Bare(x), b)}}

def stand.bare(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +be: Sp.Le(1n+b, e), +b8: Sp.Le(8n, b), h: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max)) -> Stay(x, rest, b, g, e, f, k, es, Am.Puts([Head.put(x, b)], ws), pg, max):
  ((in, (+eg, sp0)), (fk, ((+here, up), (bits, (low, bs))))) = h
  +sp = {sp0 : Space(g, b)}
  +ps = {[Head.put(x, b)] : List<&2, Am.Put>}
  +c = Nat.add(A.Blk.size(x), b)
  +le = {(%Equal.sym(Nat, A.Dir.end(es), g, eg) : Sp.Le(_, b); space.le(g, b, sp)) : Sp.Le(A.Dir.end(es), b)}
  +i = {((K.le.refl(b), K.le.refl(1n+b)), Unit{}) : Au.Inside(ps, b, 1n+b)}
  ((Am.dir.out(es, ps, ws, (Inr{le}, Unit{}), in), (eg, sp)), (fk, ((Ab.bare.in(x, b, ws, L.fst(A.Blk.fine(x, b), A.Blk.in(x, ws, b), here), L.snd(A.Blk.fine(x, b), A.Blk.in(x, ws, b), here)),
    up.out(rest, ps, ws, b, 1n+b, c, block.lt(x, b), i, up)), (bits.out(1n+Mk.Group(e), ps, ws, b, 1n+b, e, be, i, bits),
      (low.out(ps, ws, pg, max, (Inr{K.le.trans(2n, 8n, b, {==}, b8)}, Unit{}), (Inr{K.le.trans(6n, 8n, b, {==}, b8)}, Unit{}), low), bs)))))

# where the bare block x ends
def bare.end(+x: A.Blk, +a: Nat, +b: Nat, e: {a == b : Nat}) -> {Nat.add(A.Blk.size(Ab.Bare(x)), a) == Nat.add(A.Blk.size(x), b) : Nat}:
  %e : {Nat.add(A.Blk.size(Ab.Bare(x)), a) == Nat.add(A.Blk.size(x), _) : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(z, a), A.Blk.size(Ab.Bare(x)), A.Blk.size(x), Ab.bare.size(x))

def stand.same(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +eb: {A.Dir.end(es) == b : Nat}, h: Stay(x, rest, b, g, e, f, k, es, ws, pg, max)) -> Stand(rest, Nat.add(A.Blk.size(x), b), Nat.add(A.Blk.size(x), b), e, f, k, Con{Ab.Bare(x), es}, ws, pg, max):
  ((in, _), ((fst, kt), ((+here, up), (bits, (low, bs))))) = h
  ((((%Equal.sym(Nat, A.Dir.end(es), b, eb) : Sp.And(A.Blk.fine(Ab.Bare(x), _), A.Blk.in(Ab.Bare(x), ws, _)); here), in), (bare.end(x, A.Dir.end(es), b, eb), Inl{{==}})), ((first.con(Ab.Bare(x), es, f, fst), kt), (up, (bits, (low, (Ab.bare.bare(x), bs))))))

def Two.ps(+g: Nat, +m: Nat) -> List<&2, Am.Put>:
  [Am.Put{g, Nt.Wd.num{0n}}, Am.Put{1n+g, Nt.Wd.num{2n+m}}]

def two.in(+g: Nat, +m: Nat, +b: Nat, +eb: {2n+Nat.add(m, g) == b : Nat}) -> Au.Inside(Two.ps(g, m), g, b):
  +gb = {L.lin([g, m, b], L.P{L.C{2n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (L.le.eq(2n+Nat.add(m, g), b, eb), Unit{}), {==}) : Sp.Le(2n+g, b)}
  ((K.le.refl(g), K.le.trans(1n+g, 2n+g, b, L.le.up(1n, 1n+g), gb)), ((L.le.up(1n, g), gb), Unit{}))

def two.gap(+g: Nat, +m: Nat, +ws: List<&2, Nt.Wd>) -> A.Blk.in(A.Gap{m}, Two(ws, g, m), g):
  +w1 = Nt.Flat.sets(ws, g, Nt.Wd.num{0n})
  (Am.is.out([Am.Put{1n+g, Nt.Wd.num{2n+m}}], w1, g, 1n+g, g, Nt.Wd.num{0n}, K.le.refl(g), K.le.refl(g), (Inr{K.le.refl(g)}, Unit{}), Am.sets.same(ws, g, Nt.Wd.num{0n})), Am.sets.same(w1, 1n+g, Nt.Wd.num{2n+m}))

def up.gap(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k2: Nat, +m: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +e2: {2n+Nat.add(m, A.Dir.end(es)) == b : Nat}, +kt: Sp.Le(k2, Nat.mul(pg, Nt.Page.words())),
  gap: Sp.And(Unit, A.Blk.in(A.Gap{m}, Two(ws, g, m), A.Dir.end(es))), in: A.Dir.in(es, Two(ws, g, m)), fst: First(Con{A.Gap{m}, es}, Pick(f, g)), +here: Sp.And(A.Blk.fine(Ab.Bare(x), b), A.Blk.in(Ab.Bare(x), Two(ws, g, m), b)), up: Up.in(rest, Two(ws, g, m), Nat.add(A.Blk.size(x), b)), bits: Mk.Bits(1n+Mk.Group(e), Two(ws, g, m), e), low: Low(Two(ws, g, m), pg, max), bs: Ab.Bares(es)) ->
  Stand(rest, Nat.add(A.Blk.size(x), b), Nat.add(A.Blk.size(x), b), e, Pick(f, g), k2, Con{Ab.Bare(x), Con{A.Gap{m}, es}}, Two(ws, g, m), pg, max):
  ((((%Equal.sym(Nat, 2n+Nat.add(m, A.Dir.end(es)), b, e2) : Sp.And(A.Blk.fine(Ab.Bare(x), _), A.Blk.in(Ab.Bare(x), Two(ws, g, m), _)); here), (gap, in)), (bare.end(x, 2n+Nat.add(m, A.Dir.end(es)), b, e2), Inl{{==}})),
    ((first.con(Ab.Bare(x), Con{A.Gap{m}, es}, Pick(f, g), fst), kt), (up, (bits, (low, (Ab.bare.bare(x), ({==}, bs)))))))

def stand.gap(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +k2: Nat, +m: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +eb: {2n+Nat.add(m, g) == b : Nat}, +eg: {A.Dir.end(es) == g : Nat}, +be: Sp.Le(b, e), +kt: Sp.Le(k2, Nat.mul(pg, Nt.Page.words())), h: Stay(x, rest, b, g, e, f, k, es, ws, pg, max)) ->
  Stand(rest, Nat.add(A.Blk.size(x), b), Nat.add(A.Blk.size(x), b), e, Pick(f, g), k2, Con{Ab.Bare(x), Con{A.Gap{m}, es}}, Two(ws, g, m), pg, max):
  ((in, _), ((fst, _), ((here, up), (bits, (low, bs))))) = h
  +c = Nat.add(A.Blk.size(x), b)
  +ps = Two.ps(g, m)
  +i = two.in(g, m, b, eb)
  +e2 = {Equal.trans(Nat, 2n+Nat.add(m, A.Dir.end(es)), 2n+Nat.add(m, g), b, Equal.cong(Nat, Nat, z => 2n+Nat.add(m, z), A.Dir.end(es), g, eg), eb) : {2n+Nat.add(m, A.Dir.end(es)) == b : Nat}}
  +g8 = {(%eg : Sp.Le(8n, _); Am.end.low(es)) : Sp.Le(8n, g)}
  +g6 = {K.le.trans(6n, 8n, g, {==}, g8) : Sp.Le(6n, g)}
  +g2 = {K.le.trans(2n, 8n, g, {==}, g8) : Sp.Le(2n, g)}
  +le = {L.le.eq(A.Dir.end(es), g, eg) : Sp.Le(A.Dir.end(es), g)}
  up.gap(x, rest, b, g, e, f, k2, m, es, ws, pg, max, e2, kt,
    (Unit{}, (%Equal.sym(Nat, A.Dir.end(es), g, eg) : A.Blk.in(A.Gap{m}, Two(ws, g, m), _); two.gap(g, m, ws))),
    Am.dir.out(es, ps, ws, (Inr{le}, (Inr{K.le.trans(A.Dir.end(es), g, 1n+g, le, L.le.up(1n, g))}, Unit{})), in),
    pick.first(f, g, m, es, eg, fst), L.fst(Sp.And(A.Blk.fine(Ab.Bare(x), b), A.Blk.in(Ab.Bare(x), Two(ws, g, m), b)), Unit, up.out([Ab.Bare(x)], ps, ws, g, b, b, K.le.refl(b), i, (here, Unit{}))), up.out(rest, ps, ws, g, b, c, L.le.up(A.Blk.size(x), b), i, up), bits.out(1n+Mk.Group(e), ps, ws, g, b, e, be, i, bits),
    low.out(ps, ws, pg, max, (Inr{g2}, (Inr{K.le.trans(2n, g, 1n+g, g2, L.le.up(1n, g))}, Unit{})), (Inr{g6}, (Inr{K.le.trans(6n, g, 1n+g, g6, L.le.up(1n, g))}, Unit{})), low), bs)

def walk.dead(+x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +nx: {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}, ih: Walk.less(rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +st: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +d: Dead(ws, e, b, x)) ->
  Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  +two = Agp.size.two(x)
  +lt = {(%ec : Sp.Le(1n+b, _); L.lin([A.Blk.size(x), b], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{2n}, L.V{0n}}], (two, Unit{}), {==})) : Sp.Le(1n+b, c)}
  +top = Nat.mul(pg, Nt.Page.words())
  swept.dead(x, rest, b, es, ws, max, e, s, Walk.run(q, c, g, e, f, k, s, fs), Walk.run(1n+q, b, g, e, f, k, s, fs), d, +w => r => step.run(s, y, z, q, b, g, e, f, k, c, 0n, top, w, fs, found, cap, lt, ce, fy, nx, lv, step.dead(s, q, b, g, e, f, k, c, w, fs, r)),
    (%Equal.sym(Nat, Nat.add(A.Blk.size(x), b), c, ec) : Swept(rest, _, es, ws, max, e, s, Walk.run(q, c, g, e, f, k, s, fs)); ih(s, ws, es, g, f, k, hf, tt, (%ec : Stand(rest, _, g, e, f, k, es, ws, pg, max); stand.dead(x, rest, b, g, e, f, k, es, ws, pg, max, st)))))

def stand.head(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, h: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max)) -> A.Is(ws, b, Nt.Wd.num{Ab.Head(x, b)}):
  (_, (_, (((_, in), _), _))) = h
  Ab.head.is(x, b, ws, in)

def room.two(+x: A.Blk, +b: Nat, +c: Nat, +e: Nat, +top: Nat, +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), top)) -> Sp.Le(2n+b, top):
  L.lin([A.Blk.size(x), b, c, e, top, Mk.Group(e)], L.P{L.C{2n}, L.V{1n}}, L.V{4n}, [L.F{L.C{2n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.P{L.V{5n}, L.V{3n}}, L.V{4n}}], (Agp.size.two(x), (L.le.eq(Nat.add(A.Blk.size(x), b), c, ec), (ce, (fy, Unit{})))), {==})

def inside.up(ps: List<&2, Am.Put>, +c: Nat, +a: Nat, h: Au.Inside(ps, c, a)) -> Au.Inside(ps, c, 1n+a):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, +rest} Tuple{Tuple{l, lt}, more}:
      ((l, K.le.trans(1n+x, a, 1n+a, lt, L.le.up(1n, a))), inside.up(rest, c, a, more))

def walk.same(+x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +nx: {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +st: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +gb: {g == b : Nat}) ->
  Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  +two = Agp.size.two(x)
  +lt = {(%ec : Sp.Le(1n+b, _); L.lin([A.Blk.size(x), b], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{2n}, L.V{0n}}], (two, Unit{}), {==})) : Sp.Le(1n+b, c)}
  +top = Nat.mul(pg, Nt.Page.words())
  +eb = {Equal.trans(Nat, A.Dir.end(es), g, b, eg, gb) : {A.Dir.end(es) == b : Nat}}
  +be = {K.le.trans(1n+b, c, e, lt, ce) : Sp.Le(1n+b, e)}
  +ps = {[Head.put(x, b)] : List<&2, Am.Put>}
  +ws1 = Am.Puts(ps, ws)
  +f1 = {Nt.Wd.flat{ws1, pg} : Nt.Wd}
  +s1 = Ao.With(s, f1)
  +st1 = stand.bare(x, rest, b, g, e, f, k, es, ws, pg, max, be, b8, st)
  swept.put(x, rest, b, es, es, ps, b, 1n+b, ws, max, e, s, s1, Walk.run(q, c, c, e, f, k, s1, fs), Walk.run(1n+q, b, g, e, f, k, s, fs), ((K.le.refl(b), K.le.refl(1n+b)), Unit{}), be, eb, As.moves.with(s, f1), +xs => h => h,
    +w => r => step.run(s, y, z, q, b, g, e, f, k, c, 1n, top, w, fs, found, cap, lt, ce, fy, nx, lv, step.bare(s, q, b, g, e, f, k, c, x, ws, pg, w, fs, hf, cap, room.two(x, b, c, e, top, ec, ce, fy), tb, stand.head(x, rest, b, g, e, f, k, es, ws, pg, max, st), step.same(s1, q, b, g, e, f, k, c, Ab.Head(x, b), w, fs, gb, r))),
    (%Equal.sym(Nat, Nat.add(A.Blk.size(x), b), c, ec) : Swept(rest, _, Con{Ab.Bare(x), es}, ws1, max, e, s1, Walk.run(q, c, c, e, f, k, s1, fs)); ih(s1, ws1, Con{Ab.Bare(x), es}, c, f, k, Ao.flat.with(s, f1), top.with(s, f1, tp, tt), (%ec : Stand(rest, _, _, e, f, k, Con{Ab.Bare(x), es}, ws1, pg, max); stand.same(x, rest, b, g, e, f, k, es, ws1, pg, max, eb, st1)))))

def walk.gap.of(+x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +m: Nat, +k2: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +nx: {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +st: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +eb: {2n+Nat.add(m, g) == b : Nat}, +ek: {Most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g})) == Some{Nt.Wd.num{k2}} : Maybe<&2, Nt.Wd>}, +k2t: Sp.Le(k2, Nat.mul(pg, Nt.Page.words()))) ->
  Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  +two = Agp.size.two(x)
  +lt = {(%ec : Sp.Le(1n+b, _); L.lin([A.Blk.size(x), b], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{2n}, L.V{0n}}], (two, Unit{}), {==})) : Sp.Le(1n+b, c)}
  +top = Nat.mul(pg, Nt.Page.words())
  +be = {K.le.trans(b, c, e, K.le.trans(b, 1n+b, c, L.le.up(1n, b), lt), ce) : Sp.Le(b, e)}
  +bt = {K.le.trans(b, e, top, be, K.le.trans(e, Nat.add(Mk.Group(e), e), top, L.le.up(Mk.Group(e), e), fy)) : Sp.Le(b, top)}
  +hp = {Head.put(x, b) : Am.Put}
  +be1 = {K.le.trans(1n+b, c, e, lt, ce) : Sp.Le(1n+b, e)}
  +ws1 = Am.Puts([hp], ws)
  +f1 = {Nt.Wd.flat{ws1, pg} : Nt.Wd}
  +s0 = Ao.With(s, f1)
  +st1 = stand.bare(x, rest, b, g, e, f, k, es, ws, pg, max, be1, b8, st)
  +w1 = Nt.Flat.sets(ws1, g, Nt.Wd.num{0n})
  +w2 = Two(ws1, g, m)
  +s1 = Mk.At(s0, ws1, pg, g, Nt.Wd.num{0n})
  +s2 = Two.s(s0, ws1, pg, g, m)
  +gb = {L.le.up(2n+m, g) : Sp.Le(g, 2n+Nat.add(m, g))}
  +ins = {((%eb : Sp.Le(g, _); gb), K.le.refl(1n+b)) : Sp.And(Sp.Le(g, b), Sp.Le(1n+b, 1n+b))}
  +e2 = {Equal.trans(Nat, 2n+Nat.add(m, A.Dir.end(es)), 2n+Nat.add(m, g), b, Equal.cong(Nat, Nat, v => 2n+Nat.add(m, v), A.Dir.end(es), g, eg), eb) : {2n+Nat.add(m, A.Dir.end(es)) == b : Nat}}
  +o2 = Walk.run(q, c, c, e, Pick(f, g), k2, s2, fs)
  swept.put(x, rest, b, es, Con{A.Gap{m}, es}, Con{hp, Two.ps(g, m)}, g, 1n+b, ws, max, e, s, s2, o2, Walk.run(1n+q, b, g, e, f, k, s, fs), (ins, inside.up(Two.ps(g, m), g, b, two.in(g, m, b, eb))), be1, e2, Ak.step.moves(s, s1, Nt.Wd.flat{w2, pg}, Ak.step.moves(s, s0, Nt.Wd.flat{w1, pg}, As.moves.with(s, f1))), +xs => h => sub.down(xs, A.Gap{m}, es, h),
    +w => r => step.run(s, y, z, q, b, g, e, f, k, c, 1n, top, w, fs, found, cap, lt, ce, fy, nx, lv, step.bare(s, q, b, g, e, f, k, c, x, ws, pg, w, fs, hf, cap, room.two(x, b, c, e, top, ec, ce, fy), tb, stand.head(x, rest, b, g, e, f, k, es, ws, pg, max, st), step.gap(s0, q, b, g, e, f, k, k2, c, Ab.Head(x, b), m, ws1, pg, w, fs, Ao.flat.with(s, f1), cap, eb, bt, ek, r))),
    (%Equal.sym(Nat, Nat.add(A.Blk.size(x), b), c, ec) : Swept(rest, _, Con{Ab.Bare(x), Con{A.Gap{m}, es}}, w2, max, e, s2, o2); ih(s2, w2, Con{Ab.Bare(x), Con{A.Gap{m}, es}}, c, Pick(f, g), k2, Ao.flat.with(s1, Nt.Wd.flat{w2, pg}), top.with(s1, Nt.Wd.flat{w2, pg}, tp, top.with(s0, Nt.Wd.flat{w1, pg}, tp, top.with(s, f1, tp, tt))),
      (%ec : Stand(rest, _, _, e, Pick(f, g), k2, Con{Ab.Bare(x), Con{A.Gap{m}, es}}, w2, pg, max); stand.gap(x, rest, b, g, e, f, k, k2, m, es, ws1, pg, max, eb, eg, be, k2t, st1)))))

def walk.gap.at(+x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +m: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +nx: {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +st: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +eb: {2n+Nat.add(m, g) == b : Nat}, h: Hp.Ex(Nat, k2 => Sp.And({Most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g})) == Some{Nt.Wd.num{k2}} : Maybe<&2, Nt.Wd>}, Sp.Le(k2, Nat.mul(pg, Nt.Page.words()))))) ->
  Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  (+k2, (ek, k2t)) = h
  walk.gap.of(x, rest, y, z, q, b, g, e, f, k, c, m, k2, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, st, eb, ek, k2t)

def walk.gap(+x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +m: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +nx: {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), +st: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +eb: {2n+Nat.add(m, g) == b : Nat}) ->
  Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  +two = Agp.size.two(x)
  +lt = {(%ec : Sp.Le(1n+b, _); L.lin([A.Blk.size(x), b], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{2n}, L.V{0n}}], (two, Unit{}), {==})) : Sp.Le(1n+b, c)}
  +top = Nat.mul(pg, Nt.Page.words())
  +bt = {K.le.trans(b, e, top, K.le.trans(b, c, e, K.le.trans(b, 1n+b, c, L.le.up(1n, b), lt), ce), K.le.trans(e, Nat.add(Mk.Group(e), e), top, L.le.up(Mk.Group(e), e), fy)) : Sp.Le(b, top)}
  +mt = {K.le.trans(2n+m, b, top, L.lin([g, m, b], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (L.le.eq(2n+Nat.add(m, g), b, eb), Unit{}), {==}), bt) : Sp.Le(2n+m, top)}
  walk.gap.at(x, rest, y, z, q, b, g, e, f, k, c, m, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, st, eb,
    most.exp(Some{Nt.Wd.num{k}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{g}), k, 2n+m, top, {==}, span.at(b, g, m, eb, Ft.below(2n+m, top, cap, mt)), kt, mt, M.le.or(2n+m, k)))

# the block x has a mark
def walk.live(+x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +nx: {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res},
  +lv: {Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}, ih: Walk.less(rest, q, c, e, pg, max, tp, fs), +eg: {A.Dir.end(es) == g : Nat}, +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), +st: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), sp: Space(g, b)) ->
  Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  match sp:
    case Inl{+gb}:
      walk.same(x, rest, y, z, q, b, g, e, f, k, c, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, st, gb)
    case Inr{Tuple{+m, eb}}:
      walk.gap(x, rest, y, z, q, b, g, e, f, k, c, m, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, kt, st, eb)

def walk.of(+x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +c: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +tb: Agp.Tops(x, b), +b8: Sp.Le(8n, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +ec: {Nat.add(A.Blk.size(x), b) == c : Nat}, +ce: Sp.Le(c, e), +fy: Sp.Le(Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), +nx: {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, s} : Nt.Res}, ih: Walk.less(rest, q, c, e, pg, max, tp, fs), +st: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), +eg: {A.Dir.end(es) == g : Nat}, +kt: Sp.Le(k, Nat.mul(pg, Nt.Page.words())), sp: Space(g, b),
  h: Li.Lives(Span(b, x), ws, Nat.add(Mk.Group(b), e), s, Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Nat.sub(c, 1n)), e), s, fs))) ->
  Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  match h:
    case Inl{Tuple{lv, d}}:
      walk.dead(x, rest, y, z, q, b, g, e, f, k, c, tp, s, es, ws, pg, max, fs, found, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, st, d)
    case Inr{lv}:
      walk.live(x, rest, y, z, q, b, g, e, f, k, c, tp, s, es, ws, pg, max, fs, found, tb, b8, hf, cap, ec, ce, fy, tt, nx, lv, ih, eg, kt, st, sp)

def last.ge(+b: Nat, c: Nat, le: Sp.Le(1n+b, c)) -> Sp.Le(b, Nat.sub(c, 1n)):
  match c:
    case 0n:
      K.ff(Sp.Le(b, 0n), le)
    case 1n+(+p):
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : Sp.Le(b, _)
      le

# the marks from gb to gl
def look.at(+n: Nat, +gb: Nat, +gl: Nat, +ge: Nat, +q: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +top: Nat, +et: {top == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}, +fs: List<&2, Nt.Fun>, +found: Li.Live.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +j: Nat, +ej: {Nat.add(n, 1n+j) == q : Nat}, +en: {Nat.add(gb, n) == gl : Nat}, +hl: Sp.Le(gl, ge), +fy: Sp.Le(1n+Nat.add(ge, e), top), bits: Mk.Bits(1n+ge, ws, e)) ->
  Li.Lives(n, ws, Nat.add(gb, e), s, Li.Live.run(q, Nat.add(gb, e), Nat.add(gl, e), s, fs)):
  %ej : Li.Lives(n, ws, Nat.add(gb, e), s, Li.Live.run(_, Nat.add(gb, e), Nat.add(gl, e), s, fs))
  Li.live.run(n, j, Nat.add(gb, e), Nat.add(gl, e), s, Nt.Wd.flat{ws, pg}, fs, found, hf, (%et : Ft.Cap(Sp.Pages.most(), _); cap),
    Equal.trans(Nat, Nat.add(n, Nat.add(gb, e)), Nat.add(Nat.add(gb, n), e), Nat.add(gl, e), L.ring([n, gb, e], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, {==}, {==}), Equal.cong(Nat, Nat, v => Nat.add(v, e), Nat.add(gb, n), gl, en)),
    (%et : Sp.Le(1n+Nat.add(gl, e), _); K.le.trans(1n+Nat.add(gl, e), 1n+Nat.add(ge, e), top, L.le.right(gl, ge, e, hl), fy)),
    bits.at(gb, 1n+ge, 1n+n, ws, e, L.lin([gb, n, gl, ge], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{3n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (L.le.eq(Nat.add(gb, n), gl, en), (hl, Unit{})), {==}), bits))

def look.of(+n: Nat, +gb: Nat, +gl: Nat, +ge: Nat, +q: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +top: Nat, +et: {top == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}, +fs: List<&2, Nt.Fun>, +found: Li.Live.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +en: {Nat.add(gb, n) == gl : Nat}, +hl: Sp.Le(gl, ge), +fy: Sp.Le(1n+Nat.add(ge, e), top), +hq: Sp.Le(1n+ge, q), bits: Mk.Bits(1n+ge, ws, e)) ->
  Li.Lives(n, ws, Nat.add(gb, e), s, Li.Live.run(q, Nat.add(gb, e), Nat.add(gl, e), s, fs)):
  +nl = {L.lin([gb, n, gl, ge], L.V{1n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (L.le.eq(Nat.add(gb, n), gl, en), (hl, Unit{})), {==}) : Sp.Le(n, ge)}
  +j = Nat.sub(q, 1n+n)
  look.at(n, gb, gl, ge, q, e, s, ws, pg, top, et, fs, found, hf, cap, j, Equal.trans(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), q, L.ring([n, j], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), K.le.sub(1n+n, q, K.le.trans(1n+n, 1n+ge, q, nl, hq))), en, hl, fy, bits)

# the marks of the block x at b
def walk.look(+x: A.Blk, +q: Nat, +b: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +top: Nat, +et: {top == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}, +fs: List<&2, Nt.Fun>, +found: Li.Live.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +ce: Sp.Le(Nat.add(A.Blk.size(x), b), e), +fy: Sp.Le(1n+Nat.add(Mk.Group(e), e), top), +hq: Sp.Le(1n+Mk.Group(e), q), bits: Mk.Bits(1n+Mk.Group(e), ws, e)) ->
  Li.Lives(Span(b, x), ws, Nat.add(Mk.Group(b), e), s, Li.Live.run(q, Nat.add(Mk.Group(b), e), Nat.add(Mk.Group(Last(b, x)), e), s, fs)):
  +c = Nat.add(A.Blk.size(x), b)
  +l = Last(b, x)
  look.of(Span(b, x), Mk.Group(b), Mk.Group(l), Mk.Group(e), q, e, s, ws, pg, top, et, fs, found, hf, cap, K.le.sub(Mk.Group(b), Mk.Group(l), Mk.group.up(b, l, last.ge(b, c, block.lt(x, b)))), Mk.group.up(l, e, K.le.trans(l, c, e, sub.one(c), ce)), fy, hq, bits)

def flat.end(+ws: List<&2, Nt.Wd>, +pg: Nat) -> {Nat.mul(pg, Nt.Page.words()) == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}:
  {==}

def next.of(+x: A.Blk, +q: Nat, +b: Nat, +s: Nt.State, +f: Nt.Wd, +top: Nat, +et: {top == A.Flat.end(f) : Nat}, +fs: List<&2, Nt.Fun>, +found: Agp.Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +j: Nat, +hq: {1n+j == q : Nat}, +tp: Agp.Tops(x, b), +is0: Al.Block.is(x, b, Nt.Flat.ws(f), top)) ->
  {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}:
  %hq : {Agp.Next.run(_, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}
  Agp.next.run(j, b, x, s, f, fs, found, hf, (%et : Ft.Cap(Sp.Pages.most(), _); cap), tp, (%et : Al.Block.is(x, b, Nt.Flat.ws(f), _); is0))

def walk.next(+x: A.Blk, +q: Nat, +b: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +top: Nat, +et: {top == A.Flat.end(Nt.Wd.flat{ws, pg}) : Nat}, +fs: List<&2, Nt.Fun>, +found: Agp.Next.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), top), +hq: Sp.Le(1n, q), +tp: Agp.Tops(x, b), +is0: Al.Block.is(x, b, ws, top)) ->
  {Agp.Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}:
  next.of(x, q, b, s, Nt.Wd.flat{ws, pg}, top, et, fs, found, hf, cap, Nat.sub(q, 1n), K.le.sub(1n, q, hq), tp, is0)

def walk.con(+x: A.Blk, +rest: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +q: Nat, +b: Nat, +g: Nat, +e: Nat, +f: Nat, +k: Nat, +tp: Nat, +s: Nt.State, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +fw: Walk.found(y, z, fs), found: Walk.found(y, z, fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())),
  +tb: Agp.Tops(x, b), +low: Sp.Le(8n, b), +ue: {Up.end(rest, Nat.add(A.Blk.size(x), b)) == e : Nat}, +hq: Sp.Le(1n+Mk.Group(e), q), +fy: Sp.Le(1n+Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())), +tt: Top.is(s, tp), ih: Walk.less(rest, q, Nat.add(A.Blk.size(x), b), e, pg, max, tp, fs), +st: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max), h: Stand(Con{x, rest}, b, g, e, f, k, es, ws, pg, max)) ->
  Swept(Con{x, rest}, b, es, ws, max, e, s, Walk.run(1n+q, b, g, e, f, k, s, fs)):
  (_, (fn, fl)) = found
  ((_, (eg, sp)), ((_, kt), ((here, _), (bits, _)))) = h
  +c = Nat.add(A.Blk.size(x), b)
  +top = Nat.mul(pg, Nt.Page.words())
  +ce = {(%ue : Sp.Le(c, _); up.end.le(rest, c)) : Sp.Le(c, e)}
  +fz = {K.le.trans(Nat.add(Mk.Group(e), e), 1n+Nat.add(Mk.Group(e), e), top, L.le.up(1n, Nat.add(Mk.Group(e), e)), fy) : Sp.Le(Nat.add(Mk.Group(e), e), top)}
  +et = {K.le.trans(e, Nat.add(Mk.Group(e), e), top, L.le.up(Mk.Group(e), e), fz) : Sp.Le(e, top)}
  walk.of(x, rest, y, z, q, b, g, e, f, k, c, tp, s, es, ws, pg, max, fs, fw, tb, low, hf, cap, {==}, ce, fz, tt, walk.next(x, q, b, s, ws, pg, top, flat.end(ws, pg), fs, fn, hf, cap, K.le.trans(1n, 1n+Mk.Group(e), q, K.le.of_zero(Mk.Group(e)), hq), tb, (here, (low, K.le.trans(c, e, top, ce, et)))), ih, st, eg, kt, sp,
    walk.look(x, q, b, e, s, ws, pg, top, flat.end(ws, pg), fs, fl, hf, cap, ce, fy, hq, bits))

def Up.tops(xs: List<&2, A.Blk>, +b: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Sp.And(Agp.Tops(x, b), Up.tops(rest, Nat.add(A.Blk.size(x), b)))

# LAW: Rt.tidy.walk makes gaps of blocks from b to e that have no mark, and the directory that
# it leaves has each block with a mark, where it was
def walk.run(xs: List<&2, A.Blk>, +y: Rt.Layout, +z: Nat, +j: Nat, +b: Nat, +e: Nat, +pg: Nat, +max: Nat, +tp: Nat, +fs: List<&2, Nt.Fun>, +found: Walk.found(y, z, fs), +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +low: Sp.Le(8n, b), tops: Up.tops(xs, b), +ue: {Up.end(xs, b) == e : Nat}, +hj: Sp.Le(1n+Mk.Group(e), j), +fy: Sp.Le(1n+Nat.add(Mk.Group(e), e), Nat.mul(pg, Nt.Page.words())),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +s: Nt.State, +ws: List<&2, Nt.Wd>, +es: List<&2, A.Blk>, +g: Nat, +f: Nat, +k: Nat, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +tt: Top.is(s, tp), +st: Stand(xs, b, g, e, f, k, es, ws, pg, max)) ->
  Swept(xs, b, es, ws, max, e, s, Walk.run(Nat.add(Up.len(xs), 1n+j), b, g, e, f, k, s, fs)):
  match xs tops:
    case Nil{} _:
      +top = Nat.mul(pg, Nt.Page.words())
      walk.nil(b, g, e, f, k, y, z, j, tp, s, es, ws, pg, max, fs, found, hf, cap, ue, L.lin([Mk.Group(e), e, top], L.V{1n}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (fy, Unit{}), {==}), tt, fz, ot, ft, st)
    case Con{+x, +rest} Tuple{+tb, +more}:
      +n = Up.len(rest)
      +c = Nat.add(A.Blk.size(x), b)
      walk.con(x, rest, y, z, Nat.add(n, 1n+j), b, g, e, f, k, tp, s, es, ws, pg, max, fs, found, found, hf, cap, tb, low, ue, L.lin([Mk.Group(e), n, j], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (hj, Unit{}), {==}), fy, tt,
        +s1 => +ws1 => +es1 => +g1 => +f1 => +k1 => +hf1 => +tt1 => +st1 => walk.run(rest, y, z, j, c, e, pg, max, tp, fs, found, cap, K.le.trans(8n, b, c, low, L.le.up(A.Blk.size(x), b)), more, ue, hj, fy, fz, ot, ft, s1, ws1, es1, g1, f1, k1, hf1, tt1, st1), st, st)
