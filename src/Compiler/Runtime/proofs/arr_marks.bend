# arrays: the marks of a sweep
# ============================
#
# Rt.tidy.clear makes them 0, and Rt.tidy.scan makes the ones of the arrays that a cell has 1.

import Base
import ../../shared/wasm/kit.bend as K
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
import ./arr_seal.bend as Ase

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
      clear.step(s, k, x, e, ws, pg, r, fs, found, hf, c, L.lin([p, x, e], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (L.le.eq(1n+Nat.add(p, x), e, ee), Unit{}), {==}), hi, er), (er, more)),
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
  Ao.op.at(Nt.Op.half{}, x, Some{Nt.Wd.none{}}, Nt.Wd.num{a}, Nt.Wd.none{}, Some{Nt.Wd.num{Nt.Nat.half(a)}}, hx, {==}, O.half(a, Nt.Wd.none{}, Ase.fits.less(Nt.Nat.half(a), a, half.le(a), h)))

def Group.exp(+x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Half.exp(Half.exp(Half.exp(Half.exp(Half.exp(Half.exp(Nt.Exp.op.run(Nt.Op.span{}, x, Some{Nt.Wd.adr{0n}})))))))

# Rt.Exp.group
def group.exp(+a: Nat, +h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Group.exp(Some{Nt.Wd.adr{a}}) == Some{Nt.Wd.num{Group(a)}} : Maybe<&2, Nt.Wd>}:
  +a1 = Nt.Nat.half(a)
  +a2 = Nt.Nat.half(a1)
  +a3 = Nt.Nat.half(a2)
  +a4 = Nt.Nat.half(a3)
  +a5 = Nt.Nat.half(a4)
  +h1 = {Ase.fits.less(a1, a, half.le(a), h) : {Nt.Nat.fits(a1) == True{} : Bool}}
  +h2 = {Ase.fits.less(a2, a1, half.le(a1), h1) : {Nt.Nat.fits(a2) == True{} : Bool}}
  +h3 = {Ase.fits.less(a3, a2, half.le(a2), h2) : {Nt.Nat.fits(a3) == True{} : Bool}}
  +h4 = {Ase.fits.less(a4, a3, half.le(a3), h3) : {Nt.Nat.fits(a4) == True{} : Bool}}
  +h5 = {Ase.fits.less(a5, a4, half.le(a4), h4) : {Nt.Nat.fits(a5) == True{} : Bool}}
  +x0 = {Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.adr{0n}}) : Maybe<&2, Nt.Wd>}
  half.exp(Half.exp(Half.exp(Half.exp(Half.exp(Half.exp(x0))))), a5, h5, half.exp(Half.exp(Half.exp(Half.exp(Half.exp(x0)))), a4, h4, half.exp(Half.exp(Half.exp(Half.exp(x0))), a3, h3, half.exp(Half.exp(Half.exp(x0)), a2, h2, half.exp(Half.exp(x0), a1, h1, half.exp(x0, a, h, Ao.num.adr(a, h)))))))

# Rt.tidy.scan
# ------------

def No.arr(+v: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.arr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}

# the scan can test the word v
def Word.ok(+v: Nt.Wd) -> Data:
  Sp.Alt(No.arr(v), Hp.Ex(Nat, a => Hp.Ex(Nat, i => Hp.Ex(Nat, k => Sp.And({v == Nt.Wd.arr{a, i, k} : Nt.Wd}, {Nt.Nat.fits8(a) == True{} : Bool})))))

def Words.ok(vs: List<&2, Nt.Wd>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Sp.And(Word.ok(v), Words.ok(rest))

# the marks at e have the array v
def Word.noted(+v: Nt.Wd, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  Sp.Alt(No.arr(v), Hp.Ex(Nat, a => Hp.Ex(Nat, i => Hp.Ex(Nat, k => Sp.And({v == Nt.Wd.arr{a, i, k} : Nt.Wd}, Sp.Alt(Sp.Le(e, a), A.Is(ws, Nat.add(Group(a), e), Nt.Wd.num{1n})))))))

def Words.noted(vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Sp.And(Word.noted(v, ws, e), Words.noted(rest, ws, e))

def Scan.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.scan()}) == Some{Rt.Fun.tidy.scan()} : Maybe<&2, Nt.Fun>}

def Scan.run(+k: Nat, +x: Nat, +y: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy.scan()}, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s, fs)

# the n marks at e
def Scanned(+vs: List<&2, Nt.Wd>, +e: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Am.Put>, ps => Hp.Ex(Nt.State, t => Sp.And(Ran(s, ws, pg, r, t, ps), Sp.And(Ones(ps, e, Nat.add(n, e)), Words.noted(vs, Am.Puts(ps, ws), e)))))

def State.pages(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, _, pages, _, _}:
      pages

def double.le(a: Nat) -> Sp.Le(a, Nat.double(a)):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.trans(p, Nat.double(p), 1n+Nat.double(p), double.le(p), L.le.up(1n, Nat.double(p)))

def fits.of8(+a: Nat, h: {Nt.Nat.fits8(a) == True{} : Bool}) -> {Nt.Nat.fits(a) == True{} : Bool}:
  +b = Nat.double(a)
  +c = Nat.double(b)
  Ase.fits.less(a, Nat.double(c), K.le.trans(a, b, Nat.double(c), double.le(a), K.le.trans(b, c, Nat.double(c), double.le(b), double.le(c))), h)

def scan.end(s: Nt.State, +q: Nat, +x: Nat, +y: Nat, +e: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +eq: {x == y : Nat}) -> {Scan.run(1n+q, x, y, e, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.scan(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(x, y), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))})

def next.words(+x: Nat, +y: Nat, +e: Nat, h: {Nt.Nat.fits(1n+x) == True{} : Bool}) -> {Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Some{[Nt.Wd.adr{y}, Nt.Wd.adr{e}]}) == Some{[Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{y}, Nt.Wd.adr{e}]}, [Nt.Wd.adr{y}, Nt.Wd.adr{e}], Ao.plus(x, 1n, 1n+x, {==}, h), {==})

# the word at x is no array
def scan.skip(s: Nt.State, +q: Nat, +x: Nat, +y: Nat, +e: Nat, +v: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +hv: {Nt.Mem.get(Sp.State.mem(s), x) == v : Nt.Wd},
  no: {Nt.Test.run(Nt.Test.arr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h: {Scan.run(q, 1n+x, y, e, s, fs) == o : Nt.Res}) -> {Scan.run(1n+q, x, y, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = Nat.mul(pages, Nt.Page.words())
      +ld = {Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, pages, Nt.Wd.adr{x}, 0n), Some{Nt.Mem.get(m, x)}, Some{v}, O.load(m, pages, end, x, 0n, {==}, K.le.trans(1n+x, y, end, lt, hy)), O.some(Nt.Wd, Nt.Mem.get(m, x), v, hv)) : {Nt.Mem.load(m, pages, Nt.Wd.adr{x}, 0n) == Some{v} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.tidy.scan(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (ld, Inr{(no, ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (next.words(x, y, e, fx), h)))})))})

# it is an array past e
def scan.past(s: Nt.State, +q: Nat, +x: Nat, +y: Nat, +e: Nat, +a: Nat, +i: Nat, +k: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +hv: {Nt.Mem.get(Sp.State.mem(s), x) == Nt.Wd.arr{a, i, k} : Nt.Wd},
  +fa: {Nt.Nat.fits(a) == True{} : Bool}, +past: Sp.Le(e, a), h: {Scan.run(q, 1n+x, y, e, s, fs) == o : Nt.Res}) -> {Scan.run(1n+q, x, y, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +v = {Nt.Wd.arr{a, i, k} : Nt.Wd}
      +end = Nat.mul(pages, Nt.Page.words())
      +ld = {Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, pages, Nt.Wd.adr{x}, 0n), Some{Nt.Mem.get(m, x)}, Some{v}, O.load(m, pages, end, x, 0n, {==}, K.le.trans(1n+x, y, end, lt, hy)), O.some(Nt.Wd, Nt.Mem.get(m, x), v, hv)) : {Nt.Mem.load(m, pages, Nt.Wd.adr{x}, 0n) == Some{v} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.tidy.scan(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (ld, Inl{({==}, (Nt.Wd.adr{a}, (O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa),
          Inr{(O.lt.no(a, e, past), ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (next.words(x, y, e, fx), h)))})))})))})

# it is an array of the directory
def scan.mark(s: Nt.State, +q: Nat, +x: Nat, +y: Nat, +e: Nat, +a: Nat, +i: Nat, +k: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +hv: {Nt.Mem.get(Sp.State.mem(s), x) == Nt.Wd.arr{a, i, k} : Nt.Wd},
  +fa: {Nt.Nat.fits(a) == True{} : Bool}, +low: Sp.Le(1n+a, e), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +hi: Sp.Le(1n+Nat.add(Group(a), e), Nat.mul(pg, Nt.Page.words())),
  h: {Scan.run(q, 1n+x, y, e, At(s, ws, pg, Nat.add(Group(a), e), Nt.Wd.num{1n}), fs) == o : Nt.Res}) -> {Scan.run(1n+q, x, y, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +v = {Nt.Wd.arr{a, i, k} : Nt.Wd}
      +f = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +one = {Nt.Wd.num{1n} : Nt.Wd}
      +z = Nat.add(Group(a), e)
      +end = Nat.mul(pages, Nt.Page.words())
      +top = Nat.mul(pg, Nt.Page.words())
      +fz = {Ft.below(z, top, c, K.le.trans(z, 1n+z, top, L.le.up(1n, z), hi)) : {Nt.Nat.fits(z) == True{} : Bool}}
      +ld = {Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, pages, Nt.Wd.adr{x}, 0n), Some{Nt.Mem.get(m, x)}, Some{v}, O.load(m, pages, end, x, 0n, {==}, K.le.trans(1n+x, y, end, lt, hy)), O.some(Nt.Wd, Nt.Mem.get(m, x), v, hv)) : {Nt.Mem.load(m, pages, Nt.Wd.adr{x}, 0n) == Some{v} : Maybe<&2, Nt.Wd>}}
      +g = Group.exp(Some{Nt.Wd.adr{a}})
      +at = {Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, g, Nt.Wd.adr{e}, Nt.Wd.num{Group(a)}, Some{Nt.Wd.adr{z}}, {==}, group.exp(a, fa), Ao.plus(e, Group(a), z, {==}, fz)) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, g) == Some{Nt.Wd.adr{z}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.tidy.scan(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (ld, Inl{({==}, (Nt.Wd.adr{a}, (O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa),
          Inl{(O.lt.yes(a, e, low), (one, (At(s0, ws, pg, z, one), ({==}, (Ao.store(s0, f, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, g), z, one, hf, at, hi),
            ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (next.words(x, y, e, fx), h)))))))})))})))})

def at.words(+k: Nat, s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat, +w: Nt.Wd, +x: Nat, +two: Sp.Le(2n, x)) -> {Hp.Mem.words(k, Sp.State.mem(At(s, ws, pg, z, w)), x) == Hp.Mem.words(k, Sp.State.mem(s), x) : List<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, _, _, _, _}:
      M.words.high(k, m, 1n, Nt.Wd.flat{Nt.Flat.sets(ws, z, w), pg}, x, two)

def at.pages(s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat, +w: Nt.Wd) -> {State.pages(s) == State.pages(At(s, ws, pg, z, w)) : Nat}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

# what a scan needs of the words vs from x to y
def Scans(+vs: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +s: Nt.State, +pages: Nat) -> Data:
  Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(s), x) == vs : List<&2, Nt.Wd>}, Sp.And(Words.ok(vs), Sp.And({Nat.add(M.len(vs), x) == y : Nat}, Sp.And(Sp.Le(2n, x), {State.pages(s) == pages : Nat}))))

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

def scans.word(-v: Nt.Wd, -rest: List<&2, Nt.Wd>, +x: Nat, -y: Nat, +s: Nt.State, -pages: Nat, h: Scans(Con{v, rest}, x, y, s, pages)) -> {Nt.Mem.get(Sp.State.mem(s), x) == v : Nt.Wd}:
  (same, _) = h
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => head(l), Hp.Mem.words(1n+M.len(rest), Sp.State.mem(s), x), Con{v, rest}, same)

def scans.next(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +s: Nt.State, +pages: Nat, h: Scans(Con{v, rest}, x, y, s, pages)) -> Scans(rest, 1n+x, y, s, pages):
  (same, ((_, ok), (e, (+two, p)))) = h
  +n = M.len(rest)
  (Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, l => tail(l), Hp.Mem.words(1n+n, Sp.State.mem(s), x), Con{v, rest}, same), (ok, (Equal.trans(Nat, Nat.add(n, 1n+x), 1n+Nat.add(n, x), y, L.ring([n, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), e),
    (K.le.trans(2n, x, 1n+x, two, L.le.up(1n, x)), p))))

def scans.at(+vs: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +s: Nt.State, +pages: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat, +w: Nt.Wd, h: Scans(vs, x, y, s, pages)) -> Scans(vs, x, y, At(s, ws, pg, z, w), pages):
  (same, (ok, (e, (+two, p)))) = h
  +n = M.len(vs)
  (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(At(s, ws, pg, z, w)), x), Hp.Mem.words(n, Sp.State.mem(s), x), vs, at.words(n, s, ws, pg, z, w, x, two), same), (ok, (e, (two,
    Equal.trans(Nat, State.pages(At(s, ws, pg, z, w)), State.pages(s), pages, Equal.sym(Nat, State.pages(s), State.pages(At(s, ws, pg, z, w)), at.pages(s, ws, pg, z, w)), p)))))

def scans.lt(-v: Nt.Wd, +rest: List<&2, Nt.Wd>, +x: Nat, +y: Nat, -s: Nt.State, -pages: Nat, h: Scans(Con{v, rest}, x, y, s, pages)) -> Sp.Le(1n+x, y):
  (_, (_, (+e, _))) = h
  +n = M.len(rest)
  L.lin([n, x, y], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (L.le.eq(1n+Nat.add(n, x), y, e), Unit{}), {==})

def scans.pages(-vs: List<&2, Nt.Wd>, -x: Nat, +y: Nat, +s: Nt.State, +pages: Nat, h: Scans(vs, x, y, s, pages), le: Sp.Le(y, Nat.mul(pages, Nt.Page.words()))) -> Sp.Le(y, Nat.mul(State.pages(s), Nt.Page.words())):
  (_, (_, (_, (_, p)))) = h
  %Equal.sym(Nat, State.pages(s), pages, p) : Sp.Le(y, Nat.mul(_, Nt.Page.words()))
  le

# the word v needs no mark
def scanned.same(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +e: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +r: Nt.Res, +o: Nt.Res, up: @+t: Nt.State -> {r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res} -> {o == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res},
  noted: @+xs: List<&2, Nt.Wd> -> Word.noted(v, xs, e), h: Scanned(rest, e, n, ws, pg, s, r)) -> Scanned(Con{v, rest}, e, n, ws, pg, s, o):
  (+ps, (+t, ((er, more), (ones, nd)))) = h
  (ps, (t, ((up(t, er), more), (ones, (noted(Am.Puts(ps, ws)), nd)))))

def scanned.mark(+a: Nat, +i: Nat, +k: Nat, +rest: List<&2, Nt.Wd>, +e: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +r: Nt.Res, +o: Nt.Res, +z: Nat, +ez: {z == Nat.add(Group(a), e) : Nat}, +lo: Sp.Le(e, z), +hi: Sp.Le(1n+z, Nat.add(n, e)),
  up: @+t: Nt.State -> {r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res} -> {o == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, h: Scanned(rest, e, n, Nt.Flat.sets(ws, z, Nt.Wd.num{1n}), pg, At(s, ws, pg, z, Nt.Wd.num{1n}), r)) -> Scanned(Con{Nt.Wd.arr{a, i, k}, rest}, e, n, ws, pg, s, o):
  (+ps, (+t, ((+er, more), (+ones, nd)))) = h
  +w = {Nt.Wd.num{1n} : Nt.Wd}
  +qs = {Con{Am.Put{z, w}, ps} : List<&2, Am.Put>}
  +m = {ones.keep(ps, Nt.Flat.sets(ws, z, w), e, Nat.add(n, e), z, ones, Am.sets.same(ws, z, w)) : A.Is(Am.Puts(qs, ws), z, w)}
  (qs, (t, (ran.put(s, ws, pg, z, w, r, o, t, ps, up(t, er), (er, more)), ((({==}, (lo, hi)), ones), (Inr{(a, (i, (k, ({==}, Inr{(%ez : A.Is(Am.Puts(qs, ws), _, w); m)}))))}, nd)))))

# the scan of the words vs, in a state with other marks
def Scan.less(+vs: List<&2, Nt.Wd>, +q: Nat, +x: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+s: Nt.State -> @+ws: List<&2, Nt.Wd> -> {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> Scans(vs, x, y, s, pages) -> Scanned(vs, e, n, ws, pg, s, Scan.run(q, x, y, e, s, fs))

def scan.arr(+a: Nat, +i: Nat, +k: Nat, +rest: List<&2, Nt.Wd>, +q: Nat, +x: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), ih: Scan.less(rest, q, 1n+x, y, e, n, pg, pages, fs),
  +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Scans(Con{Nt.Wd.arr{a, i, k}, rest}, x, y, s, pages), +fa: {Nt.Nat.fits(a) == True{} : Bool}, o: Sp.Alt(Sp.Le(e, a), Sp.Le(1n+a, e))) ->
  Scanned(Con{Nt.Wd.arr{a, i, k}, rest}, e, n, ws, pg, s, Scan.run(1n+q, x, y, e, s, fs)):
  match o:
    case Inl{+past}:
      +v = {Nt.Wd.arr{a, i, k} : Nt.Wd}
      +lt = scans.lt(v, rest, x, y, s, pages, h)
      +fx = {Ft.below(1n+x, Nat.mul(pages, Nt.Page.words()), cy, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy)) : {Nt.Nat.fits(1n+x) == True{} : Bool}}
      +hv = scans.word(v, rest, x, y, s, pages, h)
      +py = scans.pages(Con{v, rest}, x, y, s, pages, h, hy)
      scanned.same(v, rest, e, n, ws, pg, s, Scan.run(q, 1n+x, y, e, s, fs), Scan.run(1n+q, x, y, e, s, fs), +t => r => scan.past(s, q, x, y, e, a, i, k, Nt.Res.ret{Nt.Wd.num{0n}, t}, fs, found, lt, py, fx, hv, fa, past, r),
        +xs => Inr{(a, (i, (k, ({==}, Inl{past}))))}, ih(s, ws, hf, scans.next(v, rest, x, y, s, pages, h)))
    case Inr{+low}:
      +v = {Nt.Wd.arr{a, i, k} : Nt.Wd}
      +lt = scans.lt(v, rest, x, y, s, pages, h)
      +fx = {Ft.below(1n+x, Nat.mul(pages, Nt.Page.words()), cy, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy)) : {Nt.Nat.fits(1n+x) == True{} : Bool}}
      +hv = scans.word(v, rest, x, y, s, pages, h)
      +py = scans.pages(Con{v, rest}, x, y, s, pages, h, hy)
      +w = {Nt.Wd.num{1n} : Nt.Wd}
      +z = Nat.add(Group(a), e)
      +zn = {L.lin([Group(a), Group(e), n, e], L.P{L.C{1n}, L.P{L.V{0n}, L.V{3n}}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], (group.up(a, e, K.le.trans(a, 1n+a, e, L.le.up(1n, a), low)), (hn, Unit{})), {==}) : Sp.Le(1n+z, Nat.add(n, e))}
      +ws1 = Nt.Flat.sets(ws, z, w)
      scanned.mark(a, i, k, rest, e, n, ws, pg, s, Scan.run(q, 1n+x, y, e, At(s, ws, pg, z, w), fs), Scan.run(1n+q, x, y, e, s, fs), z, {==}, L.le.up(Group(a), e), zn,
        +t => r => scan.mark(s, q, x, y, e, a, i, k, ws, pg, Nt.Res.ret{Nt.Wd.num{0n}, t}, fs, found, lt, py, fx, hv, fa, low, hf, c, K.le.trans(1n+z, Nat.add(n, e), Nat.mul(pg, Nt.Page.words()), zn, hi), r),
        ih(At(s, ws, pg, z, w), ws1, Ao.flat.with(s, Nt.Wd.flat{ws1, pg}), scans.at(rest, 1n+x, y, s, pages, ws, pg, z, w, scans.next(v, rest, x, y, s, pages, h))))

def scan.word(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +q: Nat, +x: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), ih: Scan.less(rest, q, 1n+x, y, e, n, pg, pages, fs),
  +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Scans(Con{v, rest}, x, y, s, pages), o: Word.ok(v)) -> Scanned(Con{v, rest}, e, n, ws, pg, s, Scan.run(1n+q, x, y, e, s, fs)):
  match o:
    case Inl{+no}:
      +lt = scans.lt(v, rest, x, y, s, pages, h)
      +fx = {Ft.below(1n+x, Nat.mul(pages, Nt.Page.words()), cy, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy)) : {Nt.Nat.fits(1n+x) == True{} : Bool}}
      scanned.same(v, rest, e, n, ws, pg, s, Scan.run(q, 1n+x, y, e, s, fs), Scan.run(1n+q, x, y, e, s, fs),
        +t => r => scan.skip(s, q, x, y, e, v, Nt.Res.ret{Nt.Wd.num{0n}, t}, fs, found, lt, scans.pages(Con{v, rest}, x, y, s, pages, h, hy), fx, scans.word(v, rest, x, y, s, pages, h), no, r),
        +xs => Inl{no}, ih(s, ws, hf, scans.next(v, rest, x, y, s, pages, h)))
    case Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{+ev, f}}}}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.arr{a, i, k}, ev) : Scanned(Con{_, rest}, e, n, ws, pg, s, Scan.run(1n+q, x, y, e, s, fs))
      scan.arr(a, i, k, rest, q, x, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, ih, s, ws, hf, (%ev : Scans(Con{_, rest}, x, y, s, pages); h), fits.of8(a, f), M.le.or(e, a))

def scans.ok(-v: Nt.Wd, -rest: List<&2, Nt.Wd>, -x: Nat, -y: Nat, -s: Nt.State, -pages: Nat, h: Scans(Con{v, rest}, x, y, s, pages)) -> Word.ok(v):
  (_, ((ok, _), _)) = h
  ok

def scans.end(-x: Nat, -y: Nat, -s: Nt.State, -pages: Nat, h: Scans(Nil{}, x, y, s, pages)) -> {x == y : Nat}:
  (_, (_, (e, _))) = h
  e

# LAW: Rt.tidy.scan marks each array that the words vs have, and changes no word but a mark
def scan.run(vs: List<&2, Nt.Wd>, +j: Nat, +x: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hn: Sp.Le(1n+Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Scans(vs, x, y, s, pages)) ->
  Scanned(vs, e, n, ws, pg, s, Scan.run(Nat.add(M.len(vs), 1n+j), x, y, e, s, fs)):
  match vs:
    case Nil{}:
      (Nil{}, (s, ((scan.end(s, j, x, y, e, fs, found, scans.end(x, y, s, pages, h)), (As.moves.refl(s), hf)), (Unit{}, Unit{}))))
    case Con{+v, +rest}:
      scan.word(v, rest, Nat.add(M.len(rest), 1n+j), x, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, +s1 => +ws1 => +hf1 => +h1 => scan.run(rest, j, 1n+x, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, s1, ws1, hf1, h1), s, ws, hf, h, scans.ok(v, rest, x, y, s, pages, h))
