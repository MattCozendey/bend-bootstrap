# collector: the law input
# ========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_num.bend as Nm
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_write.bend as Wr
import ./gc_cells.bend as Ce
import ./gc_fits.bend as Ft
import ./gc_ops.bend as O
import ./gc_does.bend as D
import ./gc_ensure.bend as En
import ./gc_funs.bend as Fu
import ./gc_major.bend as Mj
import ./gc_steps.bend as St
import ./gc_collect.bend as Cl
import ./gc_bytes.bend as By
import ./gc_alloc.bend as Al
import ./gc_grow.bend as Gr
import ./gc_enter.bend as Et
import ./gc_kept.bend as Ke
import ./arr_spec.bend as A

# The bytes of the host
# ---------------------

def bytes.len(bs: List<&2, Word(8n)>) -> {List.length(&2, Nt.Wd, Nt.Bytes.words(bs)) == Nt.Byte.words(List.length(&2, Word(8n), bs)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+x1, Nil{}}:
      {==}
    case Con{+x1, Con{+x2, Nil{}}}:
      {==}
    case Con{+x1, Con{+x2, Con{+x3, Nil{}}}}:
      {==}
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}:
      {==}
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}:
      {==}
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}:
      {==}
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Nil{}}}}}}}}:
      {==}
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Con{+x8, +rest}}}}}}}}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, Nt.Bytes.words(rest)), Nt.Byte.words(List.length(&2, Word(8n), rest)), bytes.len(rest))

# they are in the memory after the write
def write.ok(+m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +a: Nat, +bs: List<&2, Word(8n)>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+a, end), +four: Sp.Le(4n, a),
  +le: Sp.Le(Nat.add(Nt.Byte.words(List.length(&2, Word(8n), bs)), a), end)) -> {Nt.State.write(Hp.State.of(m, r, g), a, bs) == Some{Hp.State.of(Nt.Mem.put(Nt.Bytes.words(bs), m, a), r, g)} : Maybe<&2, Nt.State>}:
  +b = List.length(&2, Word(8n), bs)
  +in = {(%pg : Sp.Le(Nat.add(Nt.Byte.words(b), a), _); le) : Sp.Le(Nat.add(Nt.Byte.words(b), a), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))}
  %Equal.sym(Bool, Bool.and(Nat.is_lt(Nt.Flat.at(), a), Nt.Mem.has_bytes(a, b, Hp.Eng.pages(g))), True{}, K.and.i(Nat.is_lt(Nt.Flat.at(), a), Nt.Mem.has_bytes(a, b, Hp.Eng.pages(g)), K.le.lt(Nt.Flat.at(), a, K.le.trans(2n, 4n, a, {==}, four)), K.and.i(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(b), a), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), Ft.eight(a, end, c, lt), in))) :
    {Nt.State.write.if(_, Hp.State.of(Nt.Mem.put(Nt.Bytes.words(bs), m, a), r, g)) == Some{Hp.State.of(Nt.Mem.put(Nt.Bytes.words(bs), m, a), r, g)} : Maybe<&2, Nt.State>}
  {==}

def bytes.at(+m: List<&2, Nt.Wd>, +a: Nat, +bs: List<&2, Word(8n)>) -> {Hp.Mem.words(Nt.Byte.words(List.length(&2, Word(8n), bs)), Nt.Mem.put(Nt.Bytes.words(bs), m, a), a) == Nt.Bytes.words(bs) : List<&2, Nt.Wd>}:
  %bytes.len(bs) : {Hp.Mem.words(_, Nt.Mem.put(Nt.Bytes.words(bs), m, a), a) == Nt.Bytes.words(bs) : List<&2, Nt.Wd>}
  Hp.put.words(Nt.Bytes.words(bs), m, a)

# An input that is too large
# --------------------------

# a run within the bounds of Lim.most has none: twice what it asks for is more than the
# largest memory. The numbers of the layout are variables here
def large.no(+l: Nat, +a0: Nat, +fixed: Nat, +p1: Nat, +p2: Nat, +input: Nat, +b: Nat, +wb: Nat, +need: Sp.Le(Nat.add(Nat.mul(3n, l), Nat.add(Nat.mul(2n, a0), fixed)), p1), +h1: Sp.Le(p1, p2), +h2: Sp.Le(p2, Nat.mul(4n, 1n+input)), +lt: Sp.Le(1n+input, b),
  +asks: Sp.Le(Nat.add(wb, Nat.add(b, b)), a0), +some: Sp.Le(1n, fixed)) -> Sp.Le(1n, 0n):
  +z = {L.C{0n} : L.E}
  +i = {L.P{L.C{1n}, L.V{5n}} : L.E}
  +ask = {L.F{L.P{L.V{7n}, L.P{L.V{6n}, L.V{6n}}}, L.V{1n}} : L.Hy}
  +large = {L.F{i, L.V{6n}} : L.Hy}
  L.le([l, a0, fixed, p1, p2, input, b, wb], [L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, z}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, z}}, L.V{2n}}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}, L.F{L.V{4n}, L.P{i, L.P{i, L.P{i, L.P{i, z}}}}}, large, large, large, large, ask, ask, L.F{L.C{1n}, L.V{2n}}], L.C{1n}, L.C{0n}, (need, (h1, (h2, (lt, (lt, (lt, (lt, (asks, (asks, (some, {==})))))))))))

def fixed.some(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(1n, Sp.Need.fixed(y)):
  +old = Rt.Layout.old(y)
  +rest = Nat.add(Nat.mul(2n, Nat.add(Rt.Layout.slack(y), Nat.add(Rt.Layout.nursery(y), Rt.Layout.spare(y)))), Nat.add(Nat.mul(6n, Sp.Roots.most()), Nat.mul(Rt.Layout.grow(y), Nt.Page.words())))
  K.le.trans(1n, old, Nat.add(old, rest), K.le.trans(1n, Rt.Layout.start(y), old, K.le.trans(1n, 4n, Rt.Layout.start(y), {==}, Mj.fine.start(y, fine)), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))), K.le.add(old, rest))

def fine.input(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(Nat.mul(U32.to_nat(Sp.Pages.most()), Nt.Page.words()), Nat.mul(4n, 1n+Rt.Layout.input(y))):
  (_, (_, (_, (_, (_, (_, (_, (h, _)))))))) = fine
  h

def large.none(+y: Rt.Layout, +fine: Sp.Layout.fine(y), q: Sp.Lim, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +lt: Sp.Le(1n+Rt.Layout.input(y), b), +most: Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())), grants: Sp.Lim.grants(y, q, Hp.Eng.max(g), Hp.Eng.oks(g)),
  asks: Sp.Lim.asks(q, x, Sp.Alloc.words(b))) -> {Hp.Lim.is_none(q) == True{} : Bool}:
  match q grants asks:
    case Sp.Lim.none{} _ _:
      {==}
    case Sp.Lim.most{+l, +a0} Tuple{_, need} Tuple{_, ha}:
      K.ff({False{} == True{} : Bool}, large.no(l, a0, Sp.Need.fixed(y), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Nat.mul(U32.to_nat(Sp.Pages.most()), Nt.Page.words()), Rt.Layout.input(y), b, Nt.Byte.words(b), need,
        Nm.le.mul(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most()), Nt.Page.words(), most), fine.input(y, fine), lt, ha, fixed.some(y, fine)))

# Rt.alloc refuses it
def large.run(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Rt.Fun.alloc(y)} : Maybe<&2, Nt.Fun>}, +b: Nat, +lt: Sp.Le(1n+Rt.Layout.input(y), b), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) ->
  {By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)} : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  Equal.trans(Nt.Res, By.Alloc(1n+p, b, s, fs), Nt.Ins.run(1n+p, D.Fun.body(Rt.Fun.alloc(y)), [Nt.Wd.num{b}], s, fs), Nt.Res.ret{Nt.Wd.none{}, s}, St.fun.code(Rt.Fun.alloc(y), 1n+p, [Nt.Wd.num{b}], s, fs, found, {==}),
    St.if.yes(p, Nt.Test.lt{}, Rt.N(Rt.Layout.input(y)), Rt.L(0n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.let{Rt.Op1(Nt.Op.words{}, Rt.L(0n)), By.Code.reserve(y)}, [Nt.Wd.num{b}], s, fs, O.less.yes(Rt.Layout.input(y), b, lt)))

# The law
# -------

def Inputs(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Hp.Turned, e => Sigma<&1, &1, Nat, a => Sigma<&1, &1, Nt.State, t => Sigma<&1, &1, Ke.Input.is(y, q, max, ds, x, bs, a, e), u => Sigma<&1, &1, Hp.Input.run(e, bs, a, t), v =>
    (@+p: Nat -> Sp.Runs(p, max, By.Alloc(1n+p, List.length(&2, Word(8n), bs), Hp.State.of(m, r, g), fs), Nt.Res.ret{Hp.Input.word(e, a), t}))>>>>>

def hp.at(r: Sp.Regs, +a: Nat) -> Sp.Le(a, Sp.Regs.hp(Hp.Regs.at(r, a))):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      K.le.refl(a)

def next.at(r: Sp.Regs, -a: Nat) -> {Sp.Regs.next(Hp.Regs.at(r, a)) == Sp.Regs.next(r) : Nt.Wd}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# past the bytes there still is the room for the list of them
def room.list(r: Sp.Regs, +wb: Nat, +two: Nat, h: Sp.Regs.room(r, Nat.add(wb, two))) -> Sp.Regs.room(Hp.Regs.at(r, Nat.add(wb, Sp.Regs.hp(r))), two):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} g:
      L.le([wb, two, hp, lim], [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, (g, {==}))

# the bytes lie below the end, with a word to spare
def below.lim(r: Sp.Regs, +wb: Nat, +two: Nat, +spare: Nat, +end: Nat, +some: Sp.Le(1n, spare), h: Sp.Regs.room(r, Nat.add(wb, two)), +most: Sp.Le(Nat.add(spare, Hp.Regs.lim(r)), end)) ->
  Sp.And(Sp.Le(Nat.add(wb, Sp.Regs.hp(r)), Nat.add(spare, Hp.Regs.lim(r))), Sp.And(Sp.Le(1n+Sp.Regs.hp(r), end), Sp.Le(Nat.add(wb, Sp.Regs.hp(r)), end))):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} +g:
      +env = {[wb, two, hp, lim, spare, end] : List<&2, Nat>}
      +f1 = {L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}} : L.Hy}
      +f2 = {L.F{L.P{L.V{4n}, L.V{3n}}, L.V{5n}} : L.Hy}
      (L.le(env, [f1], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}, (g, {==})),
        (L.le(env, [f1, f2, L.F{L.C{1n}, L.V{4n}}], L.P{L.C{1n}, L.V{2n}}, L.V{5n}, (g, (most, (some, {==})))), L.le(env, [f1, f2], L.P{L.V{0n}, L.V{2n}}, L.V{5n}, (g, (most, {==})))))

def state.at(+s: Nt.State, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +a: Nat, e: {s == Hp.State.of(m, r, g) : Nt.State}) -> {Nt.State.set(s, Nt.Reg.hp(), Nt.Wd.adr{a}) == Hp.State.of(m, Hp.Regs.at(r, a), g) : Nt.State}:
  %Equal.sym(Nt.State, s, Hp.State.of(m, r, g), e) : {Nt.State.set(_, Nt.Reg.hp(), Nt.Wd.adr{a}) == Hp.State.of(m, Hp.Regs.at(r, a), g) : Nt.State}
  Hp.set.hp(m, r, g, a)

def kept.one(+f: Nt.Wd, +max: Nat, +ds: List<&2, A.Blk>, +x: Sp.Tree, +z: Sp.Tree, h: Ke.Flat.kept(f, max, ds, Al.One(x), Al.One(z))) -> Ke.Flat.kept(f, max, ds, x, z):
  (+es, (flat, (s, _))) = h
  (es, (flat, s))

def input.parts(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +s2: Nt.State, +r2: Sp.Regs, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>,
  +z: Sp.Tree, +holds: Sp.Holds.all(Al.One(z), Sp.State.mem(s2), new2, old2, ws), +room: Sp.Regs.room(r2, Sp.Alloc.words(List.length(&2, Word(8n), bs))), +mt: {Sp.State.max(s2) == Hp.Eng.max(g) : Nat}, +mf: Ke.Flat.kept(Nt.Mem.get(Sp.State.mem(s2), Nt.Flat.at()), Hp.Eng.max(g), ds, Al.One(x), Al.One(z)), +nx: {ws == [Sp.Regs.next(r2)] : List<&2, Nt.Wd>},
  +g2: Hp.Eng, +parts: Sp.And({s2 == Hp.State.of(Sp.State.mem(s2), r2, g2) : Nt.State}, Hp.Live(y, q, Sp.State.max(s2), r2, g2, new2, old2)),
  runs: @+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), By.Alloc(1n+p, List.length(&2, Word(8n), bs), Hp.State.of(m, r, g), fs), Sp.End.alloced(Sp.End.goes{ws, s2, r2, new2, old2}, List.length(&2, Word(8n), bs)))) ->
  Inputs(y, fs, q, Hp.Eng.max(g), m, r, g, x, bs, ds):
  (et, live0) = parts
  +b = List.length(&2, Word(8n), bs)
  +wb = Nt.Byte.words(b)
  +vs = Nt.Bytes.words(bs)
  +max = Hp.Eng.max(g)
  +m2 = Sp.State.mem(s2)
  +a = Sp.Regs.hp(r2)
  +a2 = Nat.add(wb, a)
  +r3 = Hp.Regs.at(r2, a2)
  +m3 = Nt.Mem.put(vs, m2, a)
  +live2 = {(%mt : Hp.Live(y, q, _, r2, g2, new2, old2); live0) : Hp.Live(y, q, max, r2, g2, new2, old2)}
  +fit = Wr.live.fit(y, q, max, r2, g2, new2, old2, live2)
  +end = Sp.Regs.end(r2)
  +pg = Gr.live.pages(y, q, max, r2, g2, new2, old2, live2)
  +most = K.p2.snd(Sp.Le(4n, end), Sp.Le(Hp.Regs.most(y, r2), end), Ce.end.of(y, fine, r2, new2, old2, fit))
  +bl = below.lim(r2, wb, Nat.add(b, b), Rt.Layout.spare(y), end, Wr.fine.some(y, fine), room, most)
  +b1 = K.p2.fst(Sp.Le(a2, Hp.Regs.most(y, r2)), Sp.And(Sp.Le(1n+a, end), Sp.Le(a2, end)), bl)
  +b2 = K.p2.fst(Sp.Le(1n+a, end), Sp.Le(a2, end), K.p2.snd(Sp.Le(a2, Hp.Regs.most(y, r2)), Sp.And(Sp.Le(1n+a, end), Sp.Le(a2, end)), bl))
  +b3 = K.p2.snd(Sp.Le(1n+a, end), Sp.Le(a2, end), K.p2.snd(Sp.Le(a2, Hp.Regs.most(y, r2)), Sp.And(Sp.Le(1n+a, end), Sp.Le(a2, end)), bl))
  +n = List.length(&2, Nt.Wd, vs)
  +ap = Hp.apart.hp(y, fine, r2, new2, old2, fit, a, n, K.le.refl(a), Inl{(%Equal.sym(Nat, n, wb, bytes.len(bs)) : Sp.Le(Nat.add(_, a), Hp.Regs.most(y, r2)); b1 : Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r2)))})
  +fo = K.p2.fst(Sp.Le(4n, a), Sp.And(Hp.Spots.apart(new2, a, n), Hp.Spots.apart(old2, a, n)), ap)
  +ap2 = K.p2.snd(Sp.Le(4n, a), Sp.And(Hp.Spots.apart(new2, a, n), Hp.Spots.apart(old2, a, n)), ap)
  +keeps = Hp.put(m2, new2, old2, vs, a, K.p2.fst(Sp.Le(4n, a), Sp.And(Hp.Spots.apart(new2, a, n), Hp.Spots.apart(old2, a, n)), ap), K.p2.fst(Hp.Spots.apart(new2, a, n), Hp.Spots.apart(old2, a, n), ap2), K.p2.snd(Hp.Spots.apart(new2, a, n), Hp.Spots.apart(old2, a, n), ap2))
  +hw = {(%nx : Sp.Holds.all(Al.One(z), m2, new2, old2, _); holds) : Sp.Holds.all(Al.One(z), m2, new2, old2, [Sp.Regs.next(r2)])}
  +hx = Hp.keep(z, m2, new2, old2, m3, new2, old2, keeps, Sp.Regs.next(r2), K.p2.fst(Sp.Holds(z, m2, new2, old2, Sp.Regs.next(r2)), Unit, hw))
  +t = Hp.State.of(m2, r3, g2)
  (Hp.Turned.goes{[Nt.Wd.adr{a}], m3, r3, g2, new2, old2}, (a, (t,
    ((z, (Hp.up(y, fine, q, max, r2, g2, new2, old2, live2, a2, L.le.up(wb, a), b1), ((%Equal.sym(Nt.Wd, Sp.Regs.next(r3), Sp.Regs.next(r2), next.at(r2, a2)) : Sp.Holds(z, m3, new2, old2, _); hx : Sp.Holds(z, m3, new2, old2, Sp.Regs.next(r3))),
        ({==}, (bytes.at(m2, a, bs), (room.list(r2, wb, Nat.add(b, b), room), (hp.at(r2, a2), ((%Equal.sym(Nt.Wd, Nt.Mem.get(m3, Nt.Flat.at()), Nt.Mem.get(m2, Nt.Flat.at()), M.get.low(vs, m2, a, Nt.Flat.at(), K.le.trans(2n, 4n, a, {==}, fo))) : Ke.Flat.kept(_, max, ds, x, z); kept.one(Nt.Mem.get(m2, Nt.Flat.at()), max, ds, x, z, mf)), fo)))))))),
      (write.ok(m2, r3, g2, a, bs, end, pg, En.cap.of(g2, end, Gr.live.engine(y, q, max, r2, g2, new2, old2, live2), pg), b2, fo, b3),
        +p => (%state.at(s2, m2, r2, g2, a2, et) : Sp.Runs(p, max, By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Res.ret{Nt.Wd.adr{a}, _}); runs(p) : Sp.Runs(p, max, By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Res.ret{Nt.Wd.adr{a}, t})))))))

def Allocs(+fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +b: Nat, +e: Sp.End) -> Type:
  @+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Sp.End.alloced(e, b))

def input.goes(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +s2: Nt.State, +r2: Sp.Regs, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>,
  +z: Sp.Tree, +holds: Sp.Holds.all(Al.One(z), Sp.State.mem(s2), new2, old2, ws), +room: Sp.Regs.room(r2, Sp.Alloc.words(List.length(&2, Word(8n), bs))), +mt: {Sp.State.max(s2) == Hp.Eng.max(g) : Nat}, +mf: Ke.Flat.kept(Nt.Mem.get(Sp.State.mem(s2), Nt.Flat.at()), Hp.Eng.max(g), ds, Al.One(x), Al.One(z)), +nx: {ws == [Sp.Regs.next(r2)] : List<&2, Nt.Wd>},
  st: &g2: Hp.Eng -> Sp.And({s2 == Hp.State.of(Sp.State.mem(s2), r2, g2) : Nt.State}, Hp.Live(y, q, Sp.State.max(s2), r2, g2, new2, old2)),
  runs: Allocs(fs, m, r, g, List.length(&2, Word(8n), bs), Sp.End.goes{ws, s2, r2, new2, old2})) -> Inputs(y, fs, q, Hp.Eng.max(g), m, r, g, x, bs, ds):
  (+g2, parts) = st
  input.parts(y, fine, fs, q, m, r, g, x, bs, ds, ws, s2, r2, new2, old2, z, holds, room, mt, mf, nx, g2, parts, runs)

def input.two(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +s2: Nt.State, +r2: Sp.Regs, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, +ys: Sp.Tree, +more: Sp.And(Sp.Heap(y, s2, r2, new2, old2), Sp.And(Sp.Holds.all(ys, Sp.State.mem(s2), new2, old2, ws), Sp.And(Sp.Regs.room(r2, Sp.Alloc.words(List.length(&2, Word(8n), bs))),
    Sp.And({Sp.State.max(s2) == Hp.Eng.max(g) : Nat}, Sp.And(Ke.Flat.kept(Nt.Mem.get(Sp.State.mem(s2), Nt.Flat.at()), Hp.Eng.max(g), ds, Al.One(x), ys), Sp.Lim.fits(y, q, s2, r2)))))),
  o: Hp.Ex(Sp.Tree, z => {ys == Al.One(z) : Sp.Tree}), +nx: {ws == [Sp.Regs.next(r2)] : List<&2, Nt.Wd>}, runs: Allocs(fs, m, r, g, List.length(&2, Word(8n), bs), Sp.End.goes{ws, s2, r2, new2, old2})) -> Inputs(y, fs, q, Hp.Eng.max(g), m, r, g, x, bs, ds):
  (heap2, (hold2, (room2, (mt, (mf, fits2))))) = more
  (+z, ey0) = o
  +ey = {ey0 : {ys == Al.One(z) : Sp.Tree}}
  input.goes(y, fine, fs, q, m, r, g, x, bs, ds, ws, s2, r2, new2, old2, z, (%ey : Sp.Holds.all(_, Sp.State.mem(s2), new2, old2, ws); hold2), room2, mt, (%ey : Ke.Flat.kept(Nt.Mem.get(Sp.State.mem(s2), Nt.Flat.at()), Hp.Eng.max(g), ds, Al.One(x), _); mf), nx, Hp.state(y, q, s2, r2, new2, old2, heap2, fits2), runs)

def input.one(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +s2: Nt.State, +r2: Sp.Regs, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, +ys: Sp.Tree, +more: Sp.And(Sp.Heap(y, s2, r2, new2, old2), Sp.And(Sp.Holds.all(ys, Sp.State.mem(s2), new2, old2, ws), Sp.And(Sp.Regs.room(r2, Sp.Alloc.words(List.length(&2, Word(8n), bs))),
    Sp.And({Sp.State.max(s2) == Hp.Eng.max(g) : Nat}, Sp.And(Ke.Flat.kept(Nt.Mem.get(Sp.State.mem(s2), Nt.Flat.at()), Hp.Eng.max(g), ds, Al.One(x), ys), Sp.Lim.fits(y, q, s2, r2)))))),
  +nx: {ws == [Sp.Regs.next(r2)] : List<&2, Nt.Wd>}, runs: Allocs(fs, m, r, g, List.length(&2, Word(8n), bs), Sp.End.goes{ws, s2, r2, new2, old2})) -> Inputs(y, fs, q, Hp.Eng.max(g), m, r, g, x, bs, ds):
  (_, (_, (_, (_, (mf, _))))) = more
  input.two(y, fine, fs, q, m, r, g, x, bs, ds, ws, s2, r2, new2, old2, ys, more, Al.one.of(Nt.Mem.get(Sp.State.mem(s2), Nt.Flat.at()), Hp.Eng.max(g), x, ys, ds, mf), nx, runs)

def input.end(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +ds: List<&2, A.Blk>, e: Sp.End,
  +ends: Ke.End.is(y, e, Al.One(x), Sp.Alloc.words(List.length(&2, Word(8n), bs)), q, Hp.State.of(m, r, g), ds), +nx: Sp.End.next(e), runs: Allocs(fs, m, r, g, List.length(&2, Word(8n), bs), e)) -> Inputs(y, fs, q, Hp.Eng.max(g), m, r, g, x, bs, ds):
  match e ends nx:
    case Sp.End.goes{+ws, +s2, +r2, +new2, +old2} Tuple{+ys, more} +nx0:
      input.one(y, fine, fs, q, m, r, g, x, bs, ds, ws, s2, r2, new2, old2, ys, more, nx0, runs)
    case Sp.End.full{+t} no _:
      (Hp.Turned.full{t}, (0n, (t, (Et.passed.none(y, q, Hp.State.of(m, r, g), t, no), ({==}, runs)))))

def input.after(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +ds: List<&2, A.Blk>,
  h: Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Ke.End.is(y, e, Al.One(x), Sp.Alloc.words(List.length(&2, Word(8n), bs)), q, Hp.State.of(m, r, g), ds), u => Sigma<&1, &1, Sp.End.next(e), v => Allocs(fs, m, r, g, List.length(&2, Word(8n), bs), e)>>>) ->
  Inputs(y, fs, q, Hp.Eng.max(g), m, r, g, x, bs, ds):
  (+e, (ends, (nx, runs))) = h
  input.end(y, fine, fs, q, m, r, g, x, bs, ds, e, ends, nx, runs)

def live.most(+y: Rt.Layout, +q: Sp.Lim, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, q, Hp.Eng.max(g), r, g, new, old)) -> Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())):
  ((_, (_, (_, (_, h)))), _) = live
  Ft.upto.le(Hp.Eng.max(g), Sp.Pages.most(), h)

def input.or(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, Hp.Eng.max(g), r, g, new, old),
  +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +x: Sp.Tree, +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +valid: Ke.Valid(x, ds), +bs: List<&2, Word(8n)>, +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(List.length(&2, Word(8n), bs))),
  o: Sp.Alt(Sp.Le(List.length(&2, Word(8n), bs), Rt.Layout.input(y)), Sp.Le(1n+Rt.Layout.input(y), List.length(&2, Word(8n), bs)))) -> Inputs(y, fs, q, Hp.Eng.max(g), m, r, g, x, bs, ds):
  match o:
    case Inl{le}:
      input.after(y, fine, fs, q, m, r, g, x, bs, ds, Ke.alloc(y, fine, fs, linked, Hp.State.of(m, r, g), r, new, old, Et.live.heap(y, q, m, r, g, new, old, live), ds, flat, x, holds, valid, List.length(&2, Word(8n), bs), le, q, Et.live.lim(y, q, m, r, g, new, old, live), asks))
    case Inr{+lt}:
      +b = List.length(&2, Word(8n), bs)
      +s = Hp.State.of(m, r, g)
      (Hp.Turned.full{s}, (0n, (s, (large.none(y, fine, q, g, x, b, lt, live.most(y, q, r, g, new, old, live), Cl.grants.of(y, q, m, r, g, Et.live.lim(y, q, m, r, g, new, old, live)), asks),
        ({==}, +p => Inl{large.run(p, y, fs, Fu.alloc(y, fs, linked), b, lt, m, r, g)})))))

def Ke.input(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, x, holds, valid, bs, fits, asks):
  +em = Gr.live.max(y, q, max, r, g, new, old, live)
  %em : Inputs(y, fs, q, _, m, r, g, x, bs, ds)
  input.or(y, fine, fs, linked, q, m, r, g, new, old, (%Equal.sym(Nat, Hp.Eng.max(g), max, em) : Hp.Live(y, q, _, r, g, new, old); live : Hp.Live(y, q, Hp.Eng.max(g), r, g, new, old)), ds, (%Equal.sym(Nat, Hp.Eng.max(g), max, em) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), x, holds, valid, bs, asks,
    M.le.or(List.length(&2, Word(8n), bs), Rt.Layout.input(y)))
