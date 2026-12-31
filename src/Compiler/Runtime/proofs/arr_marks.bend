# arrays: the marks of a sweep
# ============================
#
# Rt.tidy.clear makes them 0, and Rt.tidy.scan makes the ones of the arrays that a cell has 1.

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
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_state.bend as As
import ./arr_take.bend as Ak
import ./arr_get.bend as Ag
import ./gc_held.bend as Hd
import ./arr_heap.bend as Ah

# Runs that write
# ---------------

# r ends with 0 in the state t. The memory of arrays had the words ws, and now has the puts ps too
def Ran(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +r: Nt.Res, +t: Nt.State, +ps: List<&2, Am.Put>) -> Data:
  Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(As.Moves(s, t), {Nt.State.flat(t) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd}))

# the state s with the put x, w
def At(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +x: Nat, +w: Nt.Wd) -> Nt.State:
  Ao.With(s, Nt.Wd.flat{Nt.Flat.sets(ws, x, w), pg})

def ran.put(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +x: Nat, +w: Nt.Wd, +r: Nt.Res, +o: Nt.Res, +t: Nt.State, +ps: List<&2, Am.Put>, g: {o == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, h: Ran(At(s, ws, pg, x, w), Nt.Flat.sets(ws, x, w), pg, r, t, ps)) ->
  Ran(s, ws, pg, o, t, Con{Am.Put{x, w}, ps}):
  (_, (mv, fl)) = h
  (g, (As.moves.trans(s, At(s, ws, pg, x, w), t, As.moves.with(s, Nt.Wd.flat{Nt.Flat.sets(ws, x, w), pg}), mv), fl))

# Marks
# -----

# the words ws have n marks from the address x on: 0 or 1
def Bits(n: Nat, +ws: List<&2, Nt.Wd>, +x: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Sp.And(Sp.Alt(A.Is(ws, x, Nt.Wd.num{0n}), A.Is(ws, x, Nt.Wd.num{1n})), Bits(p, ws, 1n+x))

# the puts ps make marks from x to e 1
def Ones(ps: List<&2, Am.Put>, +x: Nat, +e: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Am.Put{+y, w}, rest}:
      Sp.And(Sp.And({w == Nt.Wd.num{1n} : Nt.Wd}, Sp.And(Sp.Le(x, y), Sp.Le(1n+y, e))), Ones(rest, x, e))

def ones.out(ps: List<&2, Am.Put>, +x: Nat, +e: Nat, h: Ones(ps, x, e)) -> Am.Out(ps, 0n, x):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+y, _}, +rest} Tuple{Tuple{_, Tuple{l, _}}, more}:
      (Inr{l}, ones.out(rest, x, e, more))

def one.stay.of(b: Bool, +y: Nat, +ws: List<&2, Nt.Wd>, +i: Nat, +e: {Nat.is_eq(y, i) == b : Bool}, h: A.Is(ws, i, Nt.Wd.num{1n})) -> A.Is(Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), i, Nt.Wd.num{1n}):
  match b:
    case True{}:
      %K.eq.nat(y, i, e) : A.Is(Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), _, Nt.Wd.num{1n})
      Am.sets.same(ws, y, Nt.Wd.num{1n})
    case False{}:
      Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), i), A.At(ws, i), Nt.Wd.num{1n}, Am.sets.other(ws, y, i, Nt.Wd.num{1n}, e), h)

def bit.stay.of(b: Bool, +y: Nat, +ws: List<&2, Nt.Wd>, +i: Nat, +e: {Nat.is_eq(y, i) == b : Bool}, h: Sp.Alt(A.Is(ws, i, Nt.Wd.num{0n}), A.Is(ws, i, Nt.Wd.num{1n}))) ->
  Sp.Alt(A.Is(Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), i, Nt.Wd.num{0n}), A.Is(Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), i, Nt.Wd.num{1n})):
  match b h:
    case True{} _:
      Inr{(%K.eq.nat(y, i, e) : A.Is(Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), _, Nt.Wd.num{1n}); Am.sets.same(ws, y, Nt.Wd.num{1n}))}
    case False{} Inl{z}:
      Inl{Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), i), A.At(ws, i), Nt.Wd.num{0n}, Am.sets.other(ws, y, i, Nt.Wd.num{1n}, e), z)}
    case False{} Inr{z}:
      Inr{Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), i), A.At(ws, i), Nt.Wd.num{1n}, Am.sets.other(ws, y, i, Nt.Wd.num{1n}, e), z)}

def bits.set(n: Nat, +ws: List<&2, Nt.Wd>, +x: Nat, +y: Nat, h: Bits(n, ws, x)) -> Bits(n, Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), x):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (b, more) = h
      (bit.stay.of(Nat.is_eq(y, x), y, ws, x, {==}, b), bits.set(p, ws, 1n+x, y, more))

# a mark that is 1 stays 1
def ones.keep(ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +x: Nat, +e: Nat, +i: Nat, o: Ones(ps, x, e), h: A.Is(ws, i, Nt.Wd.num{1n})) -> A.Is(Am.Puts(ps, ws), i, Nt.Wd.num{1n}):
  match ps o:
    case Nil{} _:
      h
    case Con{Am.Put{+y, +w}, +rest} Tuple{Tuple{ew, _}, more}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.num{1n}, ew) : A.Is(Am.Puts(rest, Nt.Flat.sets(ws, y, _)), i, Nt.Wd.num{1n})
      ones.keep(rest, Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), x, e, i, more, one.stay.of(Nat.is_eq(y, i), y, ws, i, {==}, h))

def ones.bits(ps: List<&2, Am.Put>, +n: Nat, +ws: List<&2, Nt.Wd>, +z: Nat, +x: Nat, +e: Nat, o: Ones(ps, x, e), h: Bits(n, ws, z)) -> Bits(n, Am.Puts(ps, ws), z):
  match ps o:
    case Nil{} _:
      h
    case Con{Am.Put{+y, +w}, +rest} Tuple{Tuple{ew, _}, more}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.num{1n}, ew) : Bits(n, Am.Puts(rest, Nt.Flat.sets(ws, y, _)), z)
      ones.bits(rest, n, Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), z, x, e, more, bits.set(n, ws, z, y, h))

# Rt.tidy.clear
# -------------

def Clear.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.clear()}) == Some{Rt.Fun.tidy.clear()} : Maybe<&2, Nt.Fun>}

def Clear.run(+k: Nat, +x: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy.clear()}, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s, fs)

def Cleared(+n: Nat, +x: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Am.Put>, ps => Hp.Ex(Nt.State, t => Sp.And(Ran(s, ws, pg, r, t, ps), Sp.And(Am.Out(ps, 0n, x), Bits(n, Am.Puts(ps, ws), x)))))

def clear.step(s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +lt: Sp.Le(1n+x, e), +hi: Sp.Le(e, Nat.mul(pg, Nt.Page.words())),
  h: {Clear.run(q, 1n+x, e, At(s, ws, pg, x, Nt.Wd.num{0n}), fs) == o : Nt.Res}) -> {Clear.run(1n+q, x, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +f = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +end = Nat.mul(pg, Nt.Page.words())
      +in = {K.le.trans(1n+x, e, end, lt, hi) : Sp.Le(1n+x, end)}
      D.fun.run(Rt.Fun.tidy.clear(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, e), False{}, M.ne.lt(x, e, lt)), (Nt.Wd.num{0n}, (At(s0, ws, pg, x, Nt.Wd.num{0n}), ({==}, (Ao.store(s0, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{0n}, hf, {==}, in),
          ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{e}], (Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{e}]}, [Nt.Wd.adr{e}], Ao.plus(x, 1n, 1n+x, {==}, Ft.below(1n+x, end, c, in)), {==}), h)))))))})

def clear.end(s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +fs: List<&2, Nt.Fun>, +found: Clear.found(fs), +eq: {x == e : Nat}) -> {Clear.run(1n+q, x, e, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.clear(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(x, e), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))})

def clear.up(+p: Nat, +k: Nat, +x: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +ee: {1n+Nat.add(p, x) == e : Nat}, +hi: Sp.Le(e, Nat.mul(pg, Nt.Page.words())),
  h: Cleared(p, 1n+x, Nt.Flat.sets(ws, x, Nt.Wd.num{0n}), pg, At(s, ws, pg, x, Nt.Wd.num{0n}), Clear.run(k, 1n+x, e, At(s, ws, pg, x, Nt.Wd.num{0n}), fs))) -> Cleared(1n+p, x, ws, pg, s, Clear.run(1n+k, x, e, s, fs)):
  (+ps, (+t, ((+er, more), (+out, bits)))) = h
  +w = {Nt.Wd.num{0n} : Nt.Wd}
  +s1 = At(s, ws, pg, x, w)
  +ws1 = Nt.Flat.sets(ws, x, w)
  +r = {Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}
  (Con{Am.Put{x, w}, ps}, (t, (ran.put(s, ws, pg, x, w, Clear.run(k, 1n+x, e, s1, fs), Clear.run(1n+k, x, e, s, fs), t, ps,
      clear.step(s, k, x, e, ws, pg, r, fs, found, hf, c, L.le.skip(1n, p, x, e, L.le.eq(1n+Nat.add(p, x), e, ee)), hi, er), (er, more)),
    ((Inr{K.le.refl(x)}, Am.out.less(ps, 0n, 1n+x, 0n, x, {==}, L.le.up(1n, x), out)), (Inl{Am.is.out(ps, ws1, 0n, 1n+x, x, w, K.le.of_zero(x), K.le.refl(1n+x), out, Am.sets.same(ws, x, w))}, bits)))))

# LAW: Rt.tidy.clear makes the n words from x on marks, and changes no word before them
def clear.run(n: Nat, +j: Nat, +x: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +ee: {Nat.add(n, x) == e : Nat}, +hi: Sp.Le(e, Nat.mul(pg, Nt.Page.words()))) ->
  Cleared(n, x, ws, pg, s, Clear.run(Nat.add(n, 1n+j), x, e, s, fs)):
  match n:
    case 0n:
      (Nil{}, (s, ((clear.end(s, j, x, e, fs, found, ee), (As.moves.refl(s), hf)), (Unit{}, Unit{}))))
    case 1n+(+p):
      +w = {Nt.Wd.num{0n} : Nt.Wd}
      +ws1 = Nt.Flat.sets(ws, x, w)
      clear.up(p, Nat.add(p, 1n+j), x, e, s, ws, pg, fs, found, hf, c, ee, hi,
        clear.run(p, j, 1n+x, e, At(s, ws, pg, x, w), ws1, pg, fs, found, Ao.flat.with(s, Nt.Wd.flat{ws1, pg}), c, Equal.trans(Nat, Nat.add(p, 1n+x), 1n+Nat.add(p, x), e, L.ring([p, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), ee), hi))

# Groups of 64 words
# ------------------

def half.le(a: Nat) -> Sp.Le(Nt.Nat.half(a), a):
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+p):
      K.le.trans(Nt.Nat.half(p), p, 1n+p, half.le(p), L.le.up(1n, p))

def half.up(a: Nat, b: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nt.Nat.half(a), Nt.Nat.half(b)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nt.Nat.half(b0))
    case 1n +b0:
      K.le.of_zero(Nt.Nat.half(b0))
    case 2n+(+p) 0n:
      K.ff(Sp.Le(1n+Nt.Nat.half(p), 0n), h)
    case 2n+(+p) 1n:
      K.ff(Sp.Le(1n+Nt.Nat.half(p), 0n), h)
    case 2n+(+p) 2n+(+q):
      half.up(p, q, h)

# the number of the group with the address a
def Group(a: Nat) -> Nat:
  Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a))))))

def group.up(+a: Nat, +b: Nat, h: Sp.Le(a, b)) -> Sp.Le(Group(a), Group(b)):
  +h1 = half.up(a, b, h)
  +h2 = half.up(Nt.Nat.half(a), Nt.Nat.half(b), h1)
  +h3 = half.up(Nt.Nat.half(Nt.Nat.half(a)), Nt.Nat.half(Nt.Nat.half(b)), h2)
  +h4 = half.up(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a))), Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(b))), h3)
  +h5 = half.up(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a)))), Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(b)))), h4)
  half.up(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a))))), Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(b))))), h5)

def Half.exp(+x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.half{}, x, Some{Nt.Wd.none{}})

def half.exp(+x: Maybe<&2, Nt.Wd>, +a: Nat, +h: {Nt.Nat.fits(a) == True{} : Bool}, hx: {x == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}) -> {Half.exp(x) == Some{Nt.Wd.num{Nt.Nat.half(a)}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.half{}, x, Some{Nt.Wd.none{}}, Nt.Wd.num{a}, Nt.Wd.none{}, Some{Nt.Wd.num{Nt.Nat.half(a)}}, hx, {==}, O.half(a, Nt.Wd.none{}, Ak.fits.less(Nt.Nat.half(a), a, half.le(a), h)))

def Group.exp(+x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Half.exp(Half.exp(Half.exp(Half.exp(Half.exp(Half.exp(Nt.Exp.op.run(Nt.Op.span{}, x, Some{Nt.Wd.adr{0n}})))))))

# Rt.Exp.group
def group.exp(+a: Nat, +h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Group.exp(Some{Nt.Wd.adr{a}}) == Some{Nt.Wd.num{Group(a)}} : Maybe<&2, Nt.Wd>}:
  +a1 = Nt.Nat.half(a)
  +a2 = Nt.Nat.half(a1)
  +a3 = Nt.Nat.half(a2)
  +a4 = Nt.Nat.half(a3)
  +a5 = Nt.Nat.half(a4)
  +h1 = {Ak.fits.less(a1, a, half.le(a), h) : {Nt.Nat.fits(a1) == True{} : Bool}}
  +h2 = {Ak.fits.less(a2, a1, half.le(a1), h1) : {Nt.Nat.fits(a2) == True{} : Bool}}
  +h3 = {Ak.fits.less(a3, a2, half.le(a2), h2) : {Nt.Nat.fits(a3) == True{} : Bool}}
  +h4 = {Ak.fits.less(a4, a3, half.le(a3), h3) : {Nt.Nat.fits(a4) == True{} : Bool}}
  +h5 = {Ak.fits.less(a5, a4, half.le(a4), h4) : {Nt.Nat.fits(a5) == True{} : Bool}}
  +x0 = {Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.adr{0n}}) : Maybe<&2, Nt.Wd>}
  half.exp(Half.exp(Half.exp(Half.exp(Half.exp(Half.exp(x0))))), a5, h5, half.exp(Half.exp(Half.exp(Half.exp(Half.exp(x0)))), a4, h4, half.exp(Half.exp(Half.exp(Half.exp(x0))), a3, h3, half.exp(Half.exp(Half.exp(x0)), a2, h2, half.exp(Half.exp(x0), a1, h1, half.exp(x0, a, h, Ao.num.adr(a, h)))))))

# Rt.tidy.scan
# ------------

def No.arr(+v: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.arr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}

# the version at a is one of the block at b, before e
def Named(+ws: List<&2, Nt.Wd>, +e: Nat, +a: Nat, +t: A.Sh, +b: Nat) -> Data:
  Sp.And(A.Is(ws, a, A.Sh.wd(t, b)), Sp.And(Sp.Le(1n+a, e), Sp.Le(3n+b, e)))

# the scan can read the word v
def Word.ok(+v: Nt.Wd, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  Sp.Alt(No.arr(v), Hp.Ex(Nat, a => Hp.Ex(Nat, i => Hp.Ex(Nat, k => Hp.Ex(A.Sh, t => Hp.Ex(Nat, b => Hp.Ex(Bool, ua => Sp.And({v == Nt.Wd.arr{a, i, k, ua} : Nt.Wd}, Sp.And({Nt.Flat.fits(i, k) == True{} : Bool}, Named(ws, e, a, t, b))))))))))

def Words.ok(vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Sp.And(Word.ok(v, ws, e), Words.ok(rest, ws, e))

# the word v became w: the first version of the same block, which has a mark at e
def Word.noted(+v: Nt.Wd, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  Sp.Alt(Sp.And(No.arr(v), {w == v : Nt.Wd}), Hp.Ex(Nat, a => Hp.Ex(Nat, i => Hp.Ex(Nat, k => Hp.Ex(A.Sh, t => Hp.Ex(Nat, b => Hp.Ex(Bool, ua => Sp.And({v == Nt.Wd.arr{a, i, k, ua} : Nt.Wd}, Sp.And({w == Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd},
    Sp.And(Named(ws, e, a, t, b), A.Is(ws, Nat.add(Group(b), e), Nt.Wd.num{1n})))))))))))

def Words.noted(vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match vs ns:
    case Nil{} Nil{}:
      Unit
    case Con{+v, rest} Con{+w, more}:
      Sp.And(Word.noted(v, w, ws, e), Words.noted(rest, more, ws, e))
    case _ _:
      Empty

def Scan.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.scan()}) == Some{Rt.Fun.tidy.scan()} : Maybe<&2, Nt.Fun>}

def Scan.run(+k: Nat, +x: Nat, +y: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy.scan()}, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s, fs)

# the words vs after the first q words of cells became ns; there are n marks at e
def Scanned(+vs: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Am.Put>, ps => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(Ah.Shift(q, y, s, t), Sp.And({Nt.State.flat(t) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd},
    Sp.And(Ones(ps, e, Nat.add(n, e)), Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(t), 2n+q) == ns : List<&2, Nt.Wd>}, Words.noted(vs, ns, Am.Puts(ps, ws), e)))))))))

def scan.end(s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +e: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +eq: {x == y : Nat}) -> {Scan.run(1n+j, x, y, e, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.scan(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(x, y), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))})

def next.words(+x: Nat, +y: Nat, +e: Nat, h: {Nt.Nat.fits(1n+x) == True{} : Bool}) -> {Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Some{[Nt.Wd.adr{y}, Nt.Wd.adr{e}]}) == Some{[Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{y}, Nt.Wd.adr{e}]}, [Nt.Wd.adr{y}, Nt.Wd.adr{e}], Ao.plus(x, 1n, 1n+x, {==}, h), {==})

# the word at x is no array
def scan.skip(s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +e: Nat, +v: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +hv: {Nt.Mem.get(Sp.State.mem(s), x) == v : Nt.Wd},
  no: No.arr(v), h: {Scan.run(j, 1n+x, y, e, s, fs) == o : Nt.Res}) -> {Scan.run(1n+j, x, y, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.scan(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah.load(m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv), Inr{(no, ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (next.words(x, y, e, fx), h)))})))})

# the first version of the block of the shape at the word w
def First.exp(+w: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, Hd.any()), Some{Nt.Wd.num{2n}})

def first.exp(+t: A.Sh, +b: Nat, +h: {Nt.Nat.fits(2n+b) == True{} : Bool}) -> {First.exp(A.Sh.wd(t, b)) == Some{Nt.Wd.adr{2n+b}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Hd.any()), Some{Nt.Wd.num{2n}}, Nt.Wd.adr{b}, Nt.Wd.num{2n}, Some{Nt.Wd.adr{2n+b}}, Ag.sh.adr(t, b, Ak.fits.less(b, 2n+b, L.le.up(2n, b), h)), {==}, Ao.plus(b, 2n, 2n+b, {==}, h))

def mark.exp(+t: A.Sh, +b: Nat, +e: Nat, +h: {Nt.Nat.fits(b) == True{} : Bool}, +fz: {Nt.Nat.fits(Nat.add(Group(b), e)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, Group.exp(Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Hd.any()))) == Some{Nt.Wd.adr{Nat.add(Group(b), e)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Hd.any()), Some{Nt.Wd.adr{b}}, Ag.sh.adr(t, b, h)) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, Group.exp(_)) == Some{Nt.Wd.adr{Nat.add(Group(b), e)}} : Maybe<&2, Nt.Wd>}
  Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, Group.exp(Some{Nt.Wd.adr{b}}), Nt.Wd.adr{e}, Nt.Wd.num{Group(b)}, Some{Nt.Wd.adr{Nat.add(Group(b), e)}}, {==}, group.exp(b, h), Ao.plus(e, Group(b), Nat.add(Group(b), e), {==}, fz))

# the state after a word that is an array
def Turned(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +x: Nat, +b: Nat, +i: Nat, +k: Nat, +ua: Bool, +e: Nat) -> Nt.State:
  At(Ah.Write(s, x, Nt.Wd.arr{2n+b, i, k, ua}), ws, pg, Nat.add(Group(b), e), Nt.Wd.num{1n})

def scan.mark(s: Nt.State, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +a: Nat, +i: Nat, +k: Nat, +ua: Bool, +t: A.Sh, +b: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +lt: Sp.Le(3n+q, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(3n+q) == True{} : Bool},
  +hv: {Nt.Mem.get(Sp.State.mem(s), 2n+q) == Nt.Wd.arr{a, i, k, ua} : Nt.Wd}, +ft: {Nt.Flat.fits(i, k) == True{} : Bool}, +named: Named(ws, e, a, t, b), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +hi: Sp.Le(1n+Nat.add(Group(b), e), Nat.mul(pg, Nt.Page.words())),
  h: {Scan.run(j, 3n+q, y, e, Turned(s, ws, pg, 2n+q, b, i, k, ua, e), fs) == o : Nt.Res}) -> {Scan.run(1n+j, 2n+q, y, e, s, fs) == o : Nt.Res}:
  match s named:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{at, Tuple{+la, +lb}}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +x = {2n+q : Nat}
      +v = {Nt.Wd.arr{a, i, k, ua} : Nt.Wd}
      +w = {Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd}
      +f = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +one = {Nt.Wd.num{1n} : Nt.Wd}
      +z = Nat.add(Group(b), e)
      +top = Nat.mul(pg, Nt.Page.words())
      +fz = {Ft.below(z, top, c, L.lin([Group(b), e, top], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (hi, Unit{}), {==})) : {Nt.Nat.fits(z) == True{} : Bool}}
      +fb = {Ft.below(2n+b, top, c, L.lin([Group(b), e, top, b], L.P{L.C{2n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}], (hi, (lb, Unit{})), {==})) : {Nt.Nat.fits(2n+b) == True{} : Bool}}
      +fa = {Ft.below(a, top, c, L.lin([Group(b), e, top, a], L.V{3n}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], (hi, (la, Unit{})), {==})) : {Nt.Nat.fits(a) == True{} : Bool}}
      +s1 = Ah.Write(s0, x, w)
      D.fun.run(Rt.Fun.tidy.scan(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah.load(m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv), Inl{({==}, (A.Sh.wd(t, b),
          (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), a, A.Sh.wd(t, b), hf, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), L.lin([Group(b), e, top, a], L.P{L.C{1n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], (hi, (la, Unit{})), {==}), at),
          (x, (w, (s1, ({==}, (Ao.op.at(Nt.Op.move{}, Some{v}, First.exp(A.Sh.wd(t, b)), v, Nt.Wd.adr{2n+b}, Some{w}, {==}, first.exp(t, b, fb), O.fit.yes(w, Nt.Nat.fits8(2n+b) && Nt.Flat.fits(i, k), K.and.i(Nt.Nat.fits8(2n+b), Nt.Flat.fits(i, k), Ft.eight(2n+b, top, c, L.lin([Group(b), e, top, b], L.P{L.C{3n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}], (hi, (lb, Unit{})), {==})), ft))), (Ah.store(s0, x, w, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), K.le.of_zero(q)),
            (one, (Turned(s0, ws, pg, x, b, i, k, ua, e), ({==}, (Ao.store(s1, f, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, Group.exp(Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Hd.any()))), z, one, Equal.trans(Nt.Wd, Nt.State.flat(s1), Nt.State.flat(s0), f, Ah.write.flat(s0, q, w), hf), mark.exp(t, b, e, Ak.fits.less(b, 2n+b, L.le.up(2n, b), fb), fz), hi),
              ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (next.words(x, y, e, fx), h)))))))))))))))})))})

# a mark is after the versions
def named.set(+ws: List<&2, Nt.Wd>, +e: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +w: Nt.Wd, +le: Sp.Le(e, z), h: Named(ws, e, a, t, b)) -> Named(Nt.Flat.sets(ws, z, w), e, a, t, b):
  (at, (+la, lb)) = h
  (Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(ws, z, w), a), A.At(ws, a), A.Sh.wd(t, b), Am.sets.other(ws, z, a, w, M.ne.gt(z, a, K.le.trans(1n+a, e, z, la, le))), at), (la, lb))

def word.set(+v: Nt.Wd, +ws: List<&2, Nt.Wd>, +e: Nat, +z: Nat, +w: Nt.Wd, +le: Sp.Le(e, z), h: Word.ok(v, ws, e)) -> Word.ok(v, Nt.Flat.sets(ws, z, w), e):
  match h:
    case Inl{+no}:
      Inl{no}
    case Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{+t, Tuple{+b, Tuple{+ua, Tuple{+ev, Tuple{ft, na}}}}}}}}}:
      Inr{(a, (i, (k, (t, (b, (ua, (ev, (ft, named.set(ws, e, a, t, b, z, w, le, na)))))))))}

def words.set(vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +e: Nat, +z: Nat, +w: Nt.Wd, +le: Sp.Le(e, z), h: Words.ok(vs, ws, e)) -> Words.ok(vs, Nt.Flat.sets(ws, z, w), e):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{o, more}:
      (word.set(v, ws, e, z, w, le, o), words.set(rest, ws, e, z, w, le, more))

def named.puts(ps: List<&2, Am.Put>, +n: Nat, +ws: List<&2, Nt.Wd>, +e: Nat, +a: Nat, +t: A.Sh, +b: Nat, o: Ones(ps, e, n), h: Named(ws, e, a, t, b)) -> Named(Am.Puts(ps, ws), e, a, t, b):
  match ps o:
    case Nil{} _:
      h
    case Con{Am.Put{+y, +w}, +rest} Tuple{Tuple{_, Tuple{l, _}}, more}:
      named.puts(rest, n, Nt.Flat.sets(ws, y, w), e, a, t, b, more, named.set(ws, e, a, t, b, y, w, l, h))

# what a scan needs of the words vs from x to y
def Scans(+vs: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +pages: Nat) -> Data:
  Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(s), x) == vs : List<&2, Nt.Wd>}, Sp.And(Words.ok(vs, ws, e), Sp.And({Nat.add(M.len(vs), x) == y : Nat}, {Ah.State.pages(s) == pages : Nat})))

def head(ws: List<&2, Nt.Wd>) -> Nt.Wd:
  match ws:
    case Con{w, _}:
      w
    case Nil{}:
      Nt.Wd.none{}

def tail(ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ws:
    case Con{_, rest}:
      rest
    case Nil{}:
      Nil{}

def scans.word(-v: Nt.Wd, -rest: List<&2, Nt.Wd>, +x: Nat, -y: Nat, -e: Nat, -ws: List<&2, Nt.Wd>, +s: Nt.State, -pages: Nat, h: Scans(Con{v, rest}, x, y, e, ws, s, pages)) -> {Nt.Mem.get(Sp.State.mem(s), x) == v : Nt.Wd}:
  (same, _) = h
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => head(l), Hp.Mem.words(1n+M.len(rest), Sp.State.mem(s), x), Con{v, rest}, same)

def scans.next(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +pages: Nat, h: Scans(Con{v, rest}, x, y, e, ws, s, pages)) -> Scans(rest, 1n+x, y, e, ws, s, pages):
  (same, ((_, ok), (ey, p))) = h
  +n = M.len(rest)
  (Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, l => tail(l), Hp.Mem.words(1n+n, Sp.State.mem(s), x), Con{v, rest}, same), (ok, (Equal.trans(Nat, Nat.add(n, 1n+x), 1n+Nat.add(n, x), y, L.ring([n, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), ey), p)))

def turned.words(+n: Nat, s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +q: Nat, +b: Nat, +i: Nat, +k: Nat, +ua: Bool, +e: Nat) -> {Hp.Mem.words(n, Sp.State.mem(Turned(s, ws, pg, 2n+q, b, i, k, ua, e)), 3n+q) == Hp.Mem.words(n, Sp.State.mem(s), 3n+q) : List<&2, Nt.Wd>}:
  +w = {Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd}
  +s0 = {s : Nt.State}
  +s1 = Ah.Write(s0, 2n+q, w)
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(Turned(s0, ws, pg, 2n+q, b, i, k, ua, e)), 3n+q), Hp.Mem.words(n, Sp.State.mem(s1), 3n+q), Hp.Mem.words(n, Sp.State.mem(s0), 3n+q),
    Ah.with.words(n, s1, Nt.Wd.flat{Nt.Flat.sets(ws, Nat.add(Group(b), e), Nt.Wd.num{1n}), pg}, 1n+q), Ah.write.words(n, s0, 2n+q, w))

def turned.shift(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +q: Nat, +y: Nat, +b: Nat, +i: Nat, +k: Nat, +ua: Bool, +e: Nat, +lt: Sp.Le(3n+q, y)) -> Ah.Shift(q, y, s, Turned(s, ws, pg, 2n+q, b, i, k, ua, e)):
  +w = {Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd}
  +s1 = Ah.Write(s, 2n+q, w)
  +f = {Nt.Wd.flat{Nt.Flat.sets(ws, Nat.add(Group(b), e), Nt.Wd.num{1n}), pg} : Nt.Wd}
  Ah.shift.trans(q, y, s, s1, Ao.With(s1, f), Ah.shift.write(q, y, s, w, lt), Ah.shift.of(q, y, s1, Ao.With(s1, f), As.moves.with(s1, f)))

def turned.word(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +q: Nat, +b: Nat, +i: Nat, +k: Nat, +ua: Bool, +e: Nat) -> {Nt.Mem.get(Sp.State.mem(Turned(s, ws, pg, 2n+q, b, i, k, ua, e)), 2n+q) == Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd}:
  +w = {Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd}
  +s1 = Ah.Write(s, 2n+q, w)
  +f = {Nt.Wd.flat{Nt.Flat.sets(ws, Nat.add(Group(b), e), Nt.Wd.num{1n}), pg} : Nt.Wd}
  Equal.trans(Nt.Wd, Nt.Mem.get(Sp.State.mem(Ao.With(s1, f)), 2n+q), Nt.Mem.get(Sp.State.mem(s1), 2n+q), w, Ah.shift.word(q, 0n, s1, Ao.With(s1, f), Ah.shift.of(1n+q, 0n, s1, Ao.With(s1, f), As.moves.with(s1, f))), Ah.write.word(s, 2n+q, w))

def scans.turned(+rest: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +pages: Nat, +b: Nat, +i: Nat, +k: Nat, +ua: Bool, h: Scans(rest, 3n+q, y, e, ws, s, pages)) ->
  Scans(rest, 3n+q, y, e, Nt.Flat.sets(ws, Nat.add(Group(b), e), Nt.Wd.num{1n}), Turned(s, ws, pg, 2n+q, b, i, k, ua, e), pages):
  (same, (ok, (+ey, p))) = h
  +n = M.len(rest)
  +lt = {L.lin([n, q, y], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (L.le.eq(Nat.add(n, 3n+q), y, ey), Unit{}), {==}) : Sp.Le(3n+q, y)}
  +t = Turned(s, ws, pg, 2n+q, b, i, k, ua, e)
  (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(t), 3n+q), Hp.Mem.words(n, Sp.State.mem(s), 3n+q), rest, turned.words(n, s, ws, pg, q, b, i, k, ua, e), same),
    (words.set(rest, ws, e, Nat.add(Group(b), e), Nt.Wd.num{1n}, L.le.up(Group(b), e), ok), (ey, Equal.trans(Nat, Ah.State.pages(t), Ah.State.pages(s), pages, Ah.shift.pages(q, y, s, t, turned.shift(s, ws, pg, q, y, b, i, k, ua, e, lt)), p))))

def scans.lt(-v: Nt.Wd, +rest: List<&2, Nt.Wd>, +x: Nat, +y: Nat, -e: Nat, -ws: List<&2, Nt.Wd>, -s: Nt.State, -pages: Nat, h: Scans(Con{v, rest}, x, y, e, ws, s, pages)) -> Sp.Le(1n+x, y):
  (_, (_, (+ey, _))) = h
  +n = M.len(rest)
  L.le.skip(1n, n, x, y, L.le.eq(1n+Nat.add(n, x), y, ey))

def scans.pages(-vs: List<&2, Nt.Wd>, -x: Nat, +y: Nat, -e: Nat, -ws: List<&2, Nt.Wd>, +s: Nt.State, +pages: Nat, h: Scans(vs, x, y, e, ws, s, pages), le: Sp.Le(y, Nat.mul(pages, Nt.Page.words()))) -> Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())):
  (_, (_, (_, p))) = h
  %Equal.sym(Nat, Ah.State.pages(s), pages, p) : Sp.Le(y, Nat.mul(_, Nt.Page.words()))
  le

# the words of the two parts
def words.con(+n: Nat, +m: List<&2, Nt.Wd>, +x: Nat, +w: Nt.Wd, +ns: List<&2, Nt.Wd>, e: {Nt.Mem.get(m, x) == w : Nt.Wd}, g: {Hp.Mem.words(n, m, 1n+x) == ns : List<&2, Nt.Wd>}) -> {Hp.Mem.words(1n+n, m, x) == Con{w, ns} : List<&2, Nt.Wd>}:
  M.words.eq(Nt.Mem.get(m, x), w, Hp.Mem.words(n, m, 1n+x), ns, e, g)

# the word v needs no mark
def scanned.same(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +r: Nt.Res, +o: Nt.Res, up: @+t: Nt.State -> {r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res} -> {o == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res},
  no: No.arr(v), hv: {Nt.Mem.get(Sp.State.mem(s), 2n+q) == v : Nt.Wd}, h: Scanned(rest, 1n+q, y, e, n, ws, pg, s, r)) -> Scanned(Con{v, rest}, q, y, e, n, ws, pg, s, o):
  (+ps, (+t, (+ns, (er, (+sh, (fl, (ones, (wd, nd)))))))) = h
  (ps, (t, (Con{v, ns}, (up(t, er), (Ah.shift.drop(1n, q, y, s, t, sh), (fl, (ones, (words.con(M.len(rest), Sp.State.mem(t), 2n+q, v, ns, Equal.trans(Nt.Wd, Nt.Mem.get(Sp.State.mem(t), 2n+q), Nt.Mem.get(Sp.State.mem(s), 2n+q), v, Ah.shift.word(q, y, s, t, sh), hv), wd), (Inl{(no, {==})}, nd)))))))))

def scanned.mark(+a: Nat, +i: Nat, +k: Nat, +ua: Bool, +t: A.Sh, +b: Nat, +rest: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +r: Nt.Res, +o: Nt.Res, +hi: Sp.Le(1n+Nat.add(Group(b), e), Nat.add(n, e)), +named: Named(ws, e, a, t, b), +lt: Sp.Le(3n+q, y),
  up: @+u: Nt.State -> {r == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {o == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, h: Scanned(rest, 1n+q, y, e, n, Nt.Flat.sets(ws, Nat.add(Group(b), e), Nt.Wd.num{1n}), pg, Turned(s, ws, pg, 2n+q, b, i, k, ua, e), r)) -> Scanned(Con{Nt.Wd.arr{a, i, k, ua}, rest}, q, y, e, n, ws, pg, s, o):
  (+ps, (+u, (+ns, (er, (+sh, (fl, (+ones, (wd, nd)))))))) = h
  +one = {Nt.Wd.num{1n} : Nt.Wd}
  +z = Nat.add(Group(b), e)
  +w = {Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd}
  +s1 = Turned(s, ws, pg, 2n+q, b, i, k, ua, e)
  +lz = {L.le.up(Group(b), e) : Sp.Le(e, z)}
  +ws1 = Nt.Flat.sets(ws, z, one)
  +qs = {Con{Am.Put{z, one}, ps} : List<&2, Am.Put>}
  +nd0 = {Inr{(a, (i, (k, (t, (b, (ua, ({==}, ({==}, (named.puts(ps, Nat.add(n, e), ws1, e, a, t, b, ones, named.set(ws, e, a, t, b, z, one, lz, named)), ones.keep(ps, ws1, e, Nat.add(n, e), z, ones, Am.sets.same(ws, z, one)))))))))))} : Word.noted(Nt.Wd.arr{a, i, k, ua}, w, Am.Puts(qs, ws), e)}
  (qs, (u, (Con{w, ns}, (up(u, er), (Ah.shift.trans(q, y, s, s1, u, turned.shift(s, ws, pg, q, y, b, i, k, ua, e, lt), Ah.shift.drop(1n, q, y, s1, u, sh)), (fl, ((({==}, (lz, hi)), ones),
    (words.con(M.len(rest), Sp.State.mem(u), 2n+q, w, ns, Equal.trans(Nt.Wd, Nt.Mem.get(Sp.State.mem(u), 2n+q), Nt.Mem.get(Sp.State.mem(s1), 2n+q), w, Ah.shift.word(q, y, s1, u, sh), turned.word(s, ws, pg, q, b, i, k, ua, e)), wd), (nd0, nd)))))))))

# the scan of the words vs, in a state with other marks
def Scan.less(+vs: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+s: Nt.State -> @+ws: List<&2, Nt.Wd> -> {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> Scans(vs, 2n+q, y, e, ws, s, pages) -> Scanned(vs, q, y, e, n, ws, pg, s, Scan.run(j, 2n+q, y, e, s, fs))

def scan.arr(+a: Nat, +i: Nat, +k: Nat, +ua: Bool, +t: A.Sh, +b: Nat, +rest: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), ih: Scan.less(rest, j, 1n+q, y, e, n, pg, pages, fs),
  +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Scans(Con{Nt.Wd.arr{a, i, k, ua}, rest}, 2n+q, y, e, ws, s, pages), +ft: {Nt.Flat.fits(i, k) == True{} : Bool}, +named: Named(ws, e, a, t, b), +lb: Sp.Le(3n+b, e)) ->
  Scanned(Con{Nt.Wd.arr{a, i, k, ua}, rest}, q, y, e, n, ws, pg, s, Scan.run(1n+j, 2n+q, y, e, s, fs)):
  +v = {Nt.Wd.arr{a, i, k, ua} : Nt.Wd}
  +lt = scans.lt(v, rest, 2n+q, y, e, ws, s, pages, h)
  +fx = {Ft.below(3n+q, Nat.mul(pages, Nt.Page.words()), cy, K.le.trans(3n+q, y, Nat.mul(pages, Nt.Page.words()), lt, hy)) : {Nt.Nat.fits(3n+q) == True{} : Bool}}
  +one = {Nt.Wd.num{1n} : Nt.Wd}
  +z = Nat.add(Group(b), e)
  +zn = {L.lin([Group(b), Group(e), n, e], L.P{L.C{1n}, L.P{L.V{0n}, L.V{3n}}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], (group.up(b, e, K.le.trans(b, 3n+b, e, L.le.up(3n, b), lb)), (hn, Unit{})), {==}) : Sp.Le(1n+z, Nat.add(n, e))}
  +ws1 = Nt.Flat.sets(ws, z, one)
  +s1 = Turned(s, ws, pg, 2n+q, b, i, k, ua, e)
  scanned.mark(a, i, k, ua, t, b, rest, q, y, e, n, ws, pg, s, Scan.run(j, 3n+q, y, e, s1, fs), Scan.run(1n+j, 2n+q, y, e, s, fs), zn, named, lt,
    +u => r => scan.mark(s, j, q, y, e, a, i, k, ua, t, b, ws, pg, Nt.Res.ret{Nt.Wd.num{0n}, u}, fs, found, lt, scans.pages(Con{v, rest}, 2n+q, y, e, ws, s, pages, h, hy), fx, scans.word(v, rest, 2n+q, y, e, ws, s, pages, h), ft, named, hf, c, K.le.trans(1n+z, Nat.add(n, e), Nat.mul(pg, Nt.Page.words()), zn, hi), r),
    ih(s1, ws1, Ao.flat.with(Ah.Write(s, 2n+q, Nt.Wd.arr{2n+b, i, k, ua}), Nt.Wd.flat{ws1, pg}), scans.turned(rest, q, y, e, ws, pg, s, pages, b, i, k, ua, scans.next(v, rest, 2n+q, y, e, ws, s, pages, h))))

def named.low(-ws: List<&2, Nt.Wd>, -e: Nat, -a: Nat, -t: A.Sh, -b: Nat, h: Named(ws, e, a, t, b)) -> Sp.Le(3n+b, e):
  (_, (_, l)) = h
  l

def scan.word(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), ih: Scan.less(rest, j, 1n+q, y, e, n, pg, pages, fs),
  +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Scans(Con{v, rest}, 2n+q, y, e, ws, s, pages), o: Word.ok(v, ws, e)) -> Scanned(Con{v, rest}, q, y, e, n, ws, pg, s, Scan.run(1n+j, 2n+q, y, e, s, fs)):
  match o:
    case Inl{+no}:
      +lt = scans.lt(v, rest, 2n+q, y, e, ws, s, pages, h)
      +fx = {Ft.below(3n+q, Nat.mul(pages, Nt.Page.words()), cy, K.le.trans(3n+q, y, Nat.mul(pages, Nt.Page.words()), lt, hy)) : {Nt.Nat.fits(3n+q) == True{} : Bool}}
      +hv = scans.word(v, rest, 2n+q, y, e, ws, s, pages, h)
      scanned.same(v, rest, q, y, e, n, ws, pg, s, Scan.run(j, 3n+q, y, e, s, fs), Scan.run(1n+j, 2n+q, y, e, s, fs),
        +t => r => scan.skip(s, j, 2n+q, y, e, v, Nt.Res.ret{Nt.Wd.num{0n}, t}, fs, found, lt, scans.pages(Con{v, rest}, 2n+q, y, e, ws, s, pages, h, hy), fx, hv, no, r), no, hv, ih(s, ws, hf, scans.next(v, rest, 2n+q, y, e, ws, s, pages, h)))
    case Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{+t, Tuple{+b, Tuple{+ua, Tuple{+ev, Tuple{+ft, na0}}}}}}}}}:
      +na = {na0 : Named(ws, e, a, t, b)}
      %Equal.sym(Nt.Wd, v, Nt.Wd.arr{a, i, k, ua}, ev) : Scanned(Con{_, rest}, q, y, e, n, ws, pg, s, Scan.run(1n+j, 2n+q, y, e, s, fs))
      scan.arr(a, i, k, ua, t, b, rest, j, q, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, ih, s, ws, hf, (%ev : Scans(Con{_, rest}, 2n+q, y, e, ws, s, pages); h), ft, na, named.low(ws, e, a, t, b, na))

def scans.ok(-v: Nt.Wd, -rest: List<&2, Nt.Wd>, -x: Nat, -y: Nat, -e: Nat, -ws: List<&2, Nt.Wd>, -s: Nt.State, -pages: Nat, h: Scans(Con{v, rest}, x, y, e, ws, s, pages)) -> Word.ok(v, ws, e):
  (_, ((ok, _), _)) = h
  ok

def scans.end(-x: Nat, -y: Nat, -e: Nat, -ws: List<&2, Nt.Wd>, -s: Nt.State, -pages: Nat, h: Scans(Nil{}, x, y, e, ws, s, pages)) -> {x == y : Nat}:
  (_, (_, (ey, _))) = h
  ey

# LAW: Rt.tidy.scan marks the block of each array that the words vs have, and gives the array the
# first version of the block
def scan.run(vs: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Scans(vs, 2n+q, y, e, ws, s, pages)) ->
  Scanned(vs, q, y, e, n, ws, pg, s, Scan.run(Nat.add(M.len(vs), 1n+j), 2n+q, y, e, s, fs)):
  match vs:
    case Nil{}:
      (Nil{}, (s, (Nil{}, (scan.end(s, j, 2n+q, y, e, fs, found, scans.end(2n+q, y, e, ws, s, pages, h)), (Ah.shift.of(q, y, s, s, As.moves.refl(s)), (hf, (Unit{}, ({==}, Unit{}))))))))
    case Con{+v, +rest}:
      scan.word(v, rest, Nat.add(M.len(rest), 1n+j), q, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, +s1 => +ws1 => +hf1 => +h1 => scan.run(rest, j, 1n+q, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, s1, ws1, hf1, h1), s, ws, hf, h, scans.ok(v, rest, 2n+q, y, e, ws, s, pages, h))
