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
import ../../../Shared/proofs/lin.bend as L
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
import ../../../Shared/proofs/split.bend as By
import ./gc_need.bend as Sgc_nee
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2

# Runs that write
# ---------------

# r ends with 0 in the state t. The memory of arrays had the words ws, and now has the puts ps too
def Ran(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +r: Nt.Res, +t: Nt.State, +ps: List<&2, Am.Put>) -> Data:
  Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(As.Moves(s, t), {Nt.State.flat(t) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd}))

# the state s with the put x, w
def At(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +x: Nat, +w: Nt.Wd) -> Nt.State:
  Ao.With(s, Nt.Wd.flat{Nt.Flat.sets(ws, x, w), pg})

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
    case Con{Am.Put{_, _}, +rest} Tuple{Tuple{_, Tuple{l, _}}, more}:
      (Inr{l}, ones.out(rest, x, e, more))

def bits.set(n: Nat, +ws: List<&2, Nt.Wd>, +x: Nat, +y: Nat, h: Bits(n, ws, x)) -> Bits(n, Nt.Flat.sets(ws, y, Nt.Wd.num{1n}), x):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (b, more) = h
      -t1 = Nt.Flat.sets(ws, y, Nt.Wd.num{1n})
      ({\{True: e2 => _ => Inr{(%K.eq.nat(y, x, e2) : A.Is(t1, _, Nt.Wd.num{1n}); Am.sets.same(ws, y, Nt.Wd.num{1n}))}; \{False: +e2 => (+t2 = Am.sets.other(ws, y, x, Nt.Wd.num{1n}, e2); \{Inl: z => Inl{Equal.trans(Nt.Wd, A.At(t1, x), A.At(ws, x), Nt.Wd.num{0n}, t2, z)}; \{Inr: z => Inr{Equal.trans(Nt.Wd, A.At(t1, x), A.At(ws, x), Nt.Wd.num{1n}, t2, z)}; \{}}}); \{}}} : @b2: Bool -> @+e2: {Nat.is_eq(y, x) == b2 : Bool} -> @h2: Sp.Alt(A.Is(ws, x, Nt.Wd.num{0n}), A.Is(ws, x, Nt.Wd.num{1n})) -> Sp.Alt(A.Is(t1, x, Nt.Wd.num{0n}), A.Is(t1, x, Nt.Wd.num{1n}))}(Nat.is_eq(y, x), {==}, b), bits.set(p, ws, 1n+x, y, more))

# a mark that is 1 stays 1
def ones.keep(ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +x: Nat, +e: Nat, +i: Nat, o: Ones(ps, x, e), h: A.Is(ws, i, Nt.Wd.num{1n})) -> A.Is(Am.Puts(ps, ws), i, Nt.Wd.num{1n}):
  match ps o:
    case Nil{} _:
      h
    case Con{Am.Put{+y, +w}, +rest} Tuple{Tuple{ew, _}, more}:
      +t1 = Nt.Flat.sets(ws, y, Nt.Wd.num{1n})
      %Equal.sym(Nt.Wd, w, Nt.Wd.num{1n}, ew) : A.Is(Am.Puts(rest, Nt.Flat.sets(ws, y, _)), i, Nt.Wd.num{1n})
      ones.keep(rest, t1, x, e, i, more, By.bool.of(Nat.is_eq(y, i), b => A.Is(t1, i, Nt.Wd.num{1n}), +e2 => (%K.eq.nat(y, i, e2) : A.Is(t1, _, Nt.Wd.num{1n}); Am.sets.same(ws, y, Nt.Wd.num{1n})), e2 => (%h : {A.At(t1, i) == _ : Nt.Wd}; Am.sets.other(ws, y, i, Nt.Wd.num{1n}, e2))))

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

# LAW: Rt.tidy.clear makes the n words from x on marks, and changes no word before them
def clear.run(n: Nat, +j: Nat, +x: Nat, +e: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap.most(pg), +ee: {Nat.add(n, x) == e : Nat}, +hi: Sp.le.words(e, pg)) ->
  Cleared(n, x, ws, pg, s, Clear.run(Nat.add(n, 1n+j), x, e, s, fs)):
  match n:
    case 0n:
      (Nil{}, (s, (({\{Nt.State: m => gs => pages => max => oks => (+s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}; D.fun.run(Rt.Fun.tidy.clear(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==}, Inl{(K.some.eq(Bool, Nat.is_eq(x, e), True{}, (%ee : K.Yes(Nat.is_eq(x, _)); K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))})); \{}} : @s2: Nt.State -> {Clear.run(1n+j, x, e, s2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s2} : Nt.Res}}(s), (As.moves.refl(s), hf)), (Unit{}, Unit{}))))
    case 1n+(+p):
      +t1 = L.le([p, x, e], [L.F{L.p.C(), L.V{2n}}], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, (L.eq.le(1n+Nat.add(p, x), e, ee), {==}))
      +w = {Nt.Wd.num{0n} : Nt.Wd}
      +ws1 = Nt.Flat.sets(ws, x, w)
      {\{Tuple: +ps => \{Tuple: +t => \{Tuple: \{Tuple: +er => more => \{Tuple: +out => bits => (+w2 = {Nt.Wd.num{0n} : Nt.Wd}; +t2 = Nt.Flat.sets(ws, x, w2); +s1 = At(s, ws, pg, x, w2); +ws12 = t2; +r = {Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}; (Con{Am.Put{x, w2}, ps}, (t, ({\{Tuple: _ => \{Tuple: mv => fl => ({\{Nt.State: m2 => gs2 => pages2 => max2 => oks2 => hf2 => h3 => (+s02 = {Nt.State{m2, gs2, pages2, max2, oks2} : Nt.State}; +f = {Nt.Wd.flat{ws, pg} : Nt.Wd}; +end = Nat.mul(pg, Nt.Page.words()); +in = {K.le.trans(1n+x, e, end, t1, hi) : Sp.Le(1n+x, end)}; D.fun.run(Rt.Fun.tidy.clear(), Nat.add(p, 1n+j), [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s02, fs, r, found, {==}, Inr{(K.some.eq(Bool, Nat.is_eq(x, e), False{}, M.ne.lt(x, e, t1)), (Nt.Wd.num{0n}, (At(s02, ws, pg, x, Nt.Wd.num{0n}), ({==}, (Ao.store(s02, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{0n}, hf2, {==}, in), ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{e}], (Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{e}]}, [Nt.Wd.adr{e}], Ao.plus(x, 1n, 1n+x, {==}, Ft.below(1n+x, end, c, in)), {==}), h3)))))))})); \{}} : @s22: Nt.State -> @+hf2: {Nt.State.flat(s22) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> @h3: {Clear.run(Nat.add(p, 1n+j), 1n+x, e, At(s22, ws, pg, x, Nt.Wd.num{0n}), fs) == r : Nt.Res} -> {Clear.run(1n+Nat.add(p, 1n+j), x, e, s22, fs) == r : Nt.Res}}(s, hf, er), (As.moves.trans(s, At(s, ws, pg, x, w2), t, As.moves.with(s, Nt.Wd.flat{t2, pg}), mv), fl)); \{}}; \{}} : @h2: Ran(At(s, ws, pg, x, w2), t2, pg, Clear.run(Nat.add(p, 1n+j), 1n+x, e, s1, fs), t, ps) -> Ran(s, ws, pg, Clear.run(1n+Nat.add(p, 1n+j), x, e, s, fs), t, Con{Am.Put{x, w2}, ps})}((er, more)), ((Inr{K.le.refl(x)}, Am.out.less(ps, 0n, 1n+x, 0n, x, {==}, L.le.up(1n, x), out)), (Inl{Am.is.out(ps, ws12, 0n, 1n+x, x, w2, K.le.of_zero(x), K.le.refl(1n+x), out, Am.sets.same(ws, x, w2))}, bits)))))); \{}}; \{}}; \{}}; \{}}; \{}} : @h4: Cleared(p, 1n+x, Nt.Flat.sets(ws, x, Nt.Wd.num{0n}), pg, At(s, ws, pg, x, Nt.Wd.num{0n}), Clear.run(Nat.add(p, 1n+j), 1n+x, e, At(s, ws, pg, x, Nt.Wd.num{0n}), fs)) -> Cleared(1n+p, x, ws, pg, s, Clear.run(1n+Nat.add(p, 1n+j), x, e, s, fs))}(clear.run(p, j, 1n+x, e, At(s, ws, pg, x, w), ws1, pg, fs, found, Ao.flat.with(s, Nt.Wd.flat{ws1, pg}), c, (%ee : {Nat.add(p, 1n+x) == _ : Nat}; L.eq([p, x], [], L.p.P(), L.p.C(), {==})), hi))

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

# the number of the group with the address a
def Group(a: Nat) -> Nat:
  Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a))))))

def group.up(+a: Nat, +b: Nat, h: Sp.Le(a, b)) -> Sp.Le(Group(a), Group(b)):
  +h1 = Sgc_nee.half.mono(a, b, h)
  +h2 = Sgc_nee.half.mono(Nt.Nat.half(a), Nt.Nat.half(b), h1)
  +h3 = Sgc_nee.half.mono(Nt.Nat.half(Nt.Nat.half(a)), Nt.Nat.half(Nt.Nat.half(b)), h2)
  +h4 = Sgc_nee.half.mono(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a))), Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(b))), h3)
  +h5 = Sgc_nee.half.mono(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a)))), Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(b)))), h4)
  Sgc_nee.half.mono(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a))))), Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(b))))), h5)

def Half.exp(+x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.half{}, x, Some{Nt.Wd.none{}})

def half.exp(+x: Maybe<&2, Nt.Wd>, +a: Nat, +h: K.Yes(Nt.Nat.fits(a)), hx: {x == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}) -> {Half.exp(x) == Some{Nt.Wd.num{Nt.Nat.half(a)}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.half{}, x, Some{Nt.Wd.none{}}, Nt.Wd.num{a}, Nt.Wd.none{}, Some{Nt.Wd.num{Nt.Nat.half(a)}}, hx, {==}, O.half(a, Nt.Wd.none{}, Ak.fits.less(Nt.Nat.half(a), a, half.le(a), h)))

def Group.exp(+x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Half.exp(Half.exp(Half.exp(Half.exp(Half.exp(Half.exp(Nt.Exp.op.run(Nt.Op.span{}, x, Some{Nt.Wd.adr{0n}})))))))

# Rt.Exp.group
def group.exp(+a: Nat, +h: K.Yes(Nt.Nat.fits(a))) -> {Group.exp(Some{Nt.Wd.adr{a}}) == Some{Nt.Wd.num{Group(a)}} : Maybe<&2, Nt.Wd>}:
  +a1 = Nt.Nat.half(a)
  +a2 = Nt.Nat.half(a1)
  +a3 = Nt.Nat.half(a2)
  +a4 = Nt.Nat.half(a3)
  +a5 = Nt.Nat.half(a4)
  +h1 = {Ak.fits.less(a1, a, half.le(a), h) : K.Yes(Nt.Nat.fits(a1))}
  +h2 = {Ak.fits.less(a2, a1, half.le(a1), h1) : K.Yes(Nt.Nat.fits(a2))}
  +h3 = {Ak.fits.less(a3, a2, half.le(a2), h2) : K.Yes(Nt.Nat.fits(a3))}
  +h4 = {Ak.fits.less(a4, a3, half.le(a3), h3) : K.Yes(Nt.Nat.fits(a4))}
  +h5 = {Ak.fits.less(a5, a4, half.le(a4), h4) : K.Yes(Nt.Nat.fits(a5))}
  +x0 = {Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.adr{0n}}) : Maybe<&2, Nt.Wd>}
  +t1 = Half.exp(Half.exp(Half.exp(x0)))
  half.exp(Half.exp(Half.exp(t1)), a5, h5, half.exp(Half.exp(t1), a4, h4, half.exp(t1, a3, h3, half.exp(Half.exp(Half.exp(x0)), a2, h2, half.exp(Half.exp(x0), a1, h1, half.exp(x0, a, h, Ao.num.adr(a, h)))))))

# Rt.tidy.scan
# ------------

def No.arr(+v: Nt.Wd) -> Data:
  {Te.run.arr(v) == Some{False{}} : Maybe<&2, Bool>}

# the version at a is one of the block at b, before e
def Named(+ws: List<&2, Nt.Wd>, +e: Nat, +a: Nat, +t: A.Sh, +b: Nat) -> Data:
  Sp.And(A.Is(ws, a, A.Sh.wd(t, b)), Sp.And(Sp.Le(1n+a, e), Sp.Le(3n+b, e)))

# the scan can read the word v
def Word.ok(+v: Nt.Wd, +ws: List<&2, Nt.Wd>, +e: Nat) -> Data:
  Sp.Alt(No.arr(v), Hp.Ex(Nat, a => Hp.Ex(Nat, i => Hp.Ex(Nat, k => Hp.Ex(A.Sh, t => Hp.Ex(Nat, b => Hp.Ex(Bool, ua => Sp.And({v == Nt.Wd.arr{a, i, k, ua} : Nt.Wd}, Sp.And(K.Yes(Nt.Flat.fits(i, k)), Named(ws, e, a, t, b))))))))))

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
def Scanned(+vs: List<&2, Nt.Wd>, +q: Nat, +e: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Am.Put>, ps => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(Ah.Shift(q, s, t), Sp.And({Nt.State.flat(t) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd},
    Sp.And(Ones(ps, e, Nat.add(n, e)), Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(t), 2n+q) == ns : List<&2, Nt.Wd>}, Words.noted(vs, ns, Am.Puts(ps, ws), e)))))))))

def next.words(+x: Nat, +y: Nat, +e: Nat, h: K.Yes(Nt.Nat.fits(1n+x))) -> {Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Some{[Nt.Wd.adr{y}, Nt.Wd.adr{e}]}) == Some{[Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{y}, Nt.Wd.adr{e}]}, [Nt.Wd.adr{y}, Nt.Wd.adr{e}], Ao.plus(x, 1n, 1n+x, {==}, h), {==})

# the state after a word that is an array
def Turned(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +x: Nat, +b: Nat, +i: Nat, +k: Nat, +ua: Bool, +e: Nat) -> Nt.State:
  At(Ah.Write(s, x, Nt.Wd.arr{2n+b, i, k, ua}), ws, pg, Nat.add(Group(b), e), Nt.Wd.num{1n})

# a mark is after the versions
def named.set(+ws: List<&2, Nt.Wd>, +e: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +w: Nt.Wd, +le: Sp.Le(e, z), h: Named(ws, e, a, t, b)) -> Named(Nt.Flat.sets(ws, z, w), e, a, t, b):
  (at, (+la, lb)) = h
  (Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(ws, z, w), a), A.At(ws, a), A.Sh.wd(t, b), Am.sets.other(ws, z, a, w, M.ne.gt(z, a, K.le.trans(1n+a, e, z, la, le))), at), (la, lb))

def words.set(vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +e: Nat, +z: Nat, +w: Nt.Wd, +le: Sp.Le(e, z), h: Words.ok(vs, ws, e)) -> Words.ok(vs, Nt.Flat.sets(ws, z, w), e):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{o, more}:
      ({\{Inl: no => Inl{no}; \{Inr: \{Tuple: +a => \{Tuple: i => \{Tuple: k => \{Tuple: +t => \{Tuple: +b => \{Tuple: ua => \{Tuple: ev => \{Tuple: ft => na => Inr{(a, (i, (k, (t, (b, (ua, (ev, (ft, named.set(ws, e, a, t, b, z, w, le, na)))))))))}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Word.ok(v, ws, e) -> Word.ok(v, Nt.Flat.sets(ws, z, w), e)}(o), words.set(rest, ws, e, z, w, le, more))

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
      ws

def scans.word(-v: Nt.Wd, -rest: List<&2, Nt.Wd>, +x: Nat, -y: Nat, -e: Nat, -ws: List<&2, Nt.Wd>, +s: Nt.State, -pages: Nat, h: Scans(Con{v, rest}, x, y, e, ws, s, pages)) -> {Nt.Mem.get(Sp.State.mem(s), x) == v : Nt.Wd}:
  (same, _) = h
  %same : {head(Hp.Mem.words(1n+M.len(rest), Sp.State.mem(s), x)) == head(_) : Nt.Wd}
  {==}

def scans.next(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +pages: Nat, h: Scans(Con{v, rest}, x, y, e, ws, s, pages)) -> Scans(rest, 1n+x, y, e, ws, s, pages):
  (same, ((_, ok), (ey, p))) = h
  +n = M.len(rest)
  (Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, l => tail(l), Hp.Mem.words(1n+n, Sp.State.mem(s), x), Con{v, rest}, same), (ok, (Equal.trans(Nat, Nat.add(n, 1n+x), 1n+Nat.add(n, x), y, L.eq([n, x], [], L.p.P(), L.p.C(), {==}), ey), p)))

def turned.shift(+s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +q: Nat, +b: Nat, +i: Nat, +k: Nat, +ua: Bool, +e: Nat) -> Ah.Shift(q, s, Turned(s, ws, pg, 2n+q, b, i, k, ua, e)):
  +w = {Nt.Wd.arr{2n+b, i, k, ua} : Nt.Wd}
  +s1 = Ah.Write(s, 2n+q, w)
  +f = {Nt.Wd.flat{Nt.Flat.sets(ws, Nat.add(Group(b), e), Nt.Wd.num{1n}), pg} : Nt.Wd}
  Ah.shift.trans(q, s, s1, Ao.With(s1, f), Ah.shift.write(q, s, 2n+q, w, K.le.refl(q)), Ah.shift.of(q, s1, Ao.With(s1, f), As.moves.with(s1, f)))

def scans.lt(-v: Nt.Wd, +rest: List<&2, Nt.Wd>, +x: Nat, +y: Nat, -e: Nat, -ws: List<&2, Nt.Wd>, -s: Nt.State, -pages: Nat, h: Scans(Con{v, rest}, x, y, e, ws, s, pages)) -> Sp.Le(1n+x, y):
  (_, (_, (+ey, _))) = h
  +n = M.len(rest)
  L.le([n, x, y], [L.F{L.p.C(), L.V{2n}}], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, (L.eq.le(1n+Nat.add(n, x), y, ey), {==}))

def scans.pages(-vs: List<&2, Nt.Wd>, -x: Nat, +y: Nat, -e: Nat, -ws: List<&2, Nt.Wd>, +s: Nt.State, +pages: Nat, h: Scans(vs, x, y, e, ws, s, pages), le: Sp.le.words(y, pages)) -> Sp.Le(y, Ah.mul.words(s)):
  (_, (_, (_, p))) = h
  %Equal.sym(Nat, Ah.State.pages(s), pages, p) : Sp.Le(y, Nat.mul(_, Nt.Page.words()))
  le

# the words of the two parts
def words.con(+n: Nat, +m: List<&2, Nt.Wd>, +x: Nat, +w: Nt.Wd, +ns: List<&2, Nt.Wd>, e: {Nt.Mem.get(m, x) == w : Nt.Wd}, g: {Hp.Mem.words(n, m, 1n+x) == ns : List<&2, Nt.Wd>}) -> {Hp.Mem.words(1n+n, m, x) == Con{w, ns} : List<&2, Nt.Wd>}:
  M.words.eq(Nt.Mem.get(m, x), w, Hp.Mem.words(n, m, 1n+x), ns, e, g)

# LAW: Rt.tidy.scan marks the block of each array that the words vs have, and gives the array the
# first version of the block
def scan.run(vs: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +y: Nat, +e: Nat, +n: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Scan.found(fs), +c: Ft.Cap.most(pg), +cy: Ft.Cap.most(pages),
  +hy: Sp.le.words(y, pages), +hn: Sp.Le(1n+Group(e), n), +hi: Sp.Le(Nat.add(n, e), Nat.mul(pg, Nt.Page.words())), +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Scans(vs, 2n+q, y, e, ws, s, pages)) ->
  Scanned(vs, q, e, n, ws, pg, s, Scan.run(Nat.add(M.len(vs), 1n+j), 2n+q, y, e, s, fs)):
  match vs:
    case Nil{}:
      (vs, (s, (vs, ({\{Nt.State: m => gs => pages2 => max => oks => (+s0 = {Nt.State{m, gs, pages2, max, oks} : Nt.State}; D.fun.run(Rt.Fun.tidy.scan(), j, [Nt.Wd.adr{(2n+q)}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==}, Inl{(K.some.eq(Bool, Nat.is_eq(2n+q, y), True{}, (%{\{Tuple: _ => \{Tuple: _ => \{Tuple: ey2 => _ => ey2; \{}}; \{}}; \{}} : @h7: Scans(Nil{}, 2n+q, y, e, ws, s, pages) -> {(2n+q) == y : Nat}}(h) : K.Yes(Nat.is_eq(2n+q, _)); K.eq.refl(2n+q))), (Nt.Wd.num{0n}, ({==}, {==})))})); \{}} : @s2: Nt.State -> {Scan.run(1n+j, 2n+q, y, e, s2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s2} : Nt.Res}}(s), (Ah.shift.of(q, s, s, As.moves.refl(s)), (hf, (Unit{}, ({==}, Unit{}))))))))
    case Con{+v, +rest}:
      +t10: L.Hy = L.F{L.p.C(), L.V{2n}}
      -t3 = Scan.run(1n+Nat.add(M.len(rest), 1n+j), 2n+q, y, e, s, fs)
      -t13 = Scanned(Con{v, rest}, q, e, n, ws, pg, s, t3)
      {\{Inl: +no => (+lt = scans.lt(v, rest, 2n+q, y, e, ws, s, pages, h); +fx = {Ft.below(3n+q, Te2.mul.of2(pages), cy, K.le.trans(3n+q, y, Te2.mul.of2(pages), lt, hy)) : K.Yes(Nt.Nat.fits(3n+q))}; +hv = scans.word(v, rest, 2n+q, y, e, ws, s, pages, h); {\{Tuple: ps => \{Tuple: +t2 => (+t12: Nt.Res = Nt.Res.ret{Nt.Wd.num{0n}, t2}; \{Tuple: +ns => \{Tuple: er => \{Tuple: +sh => \{Tuple: fl => \{Tuple: ones => \{Tuple: wd => nd => (ps, (t2, (Con{v, ns}, ({\{Nt.State: +m3 => gs3 => +pages23 => max3 => oks3 => hy2 => hv2 => h2 => (+s04 = {Nt.State{m3, gs3, pages23, max3, oks3} : Nt.State}; D.fun.run(Rt.Fun.tidy.scan(), Nat.add(M.len(rest), 1n+j), [Nt.Wd.adr{(2n+q)}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s04, fs, t12, found, {==}, Inr{(K.some.eq(Bool, Nat.is_eq(2n+q, y), False{}, M.ne.lt(2n+q, y, lt)), (v, (Ah.load(m3, pages23, 2n+q, v, K.le.trans(1n+(2n+q), y, Te2.mul.of2(pages23), lt, hy2), hv2), Inr{(no, ([Nt.Wd.adr{1n+(2n+q)}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (next.words(2n+q, y, e, fx), h2)))})))})); \{}} : @s23: Nt.State -> @+hy2: Sp.Le(y, Ah.mul.words(s23)) -> @+hv2: {Nt.Mem.get(Sp.State.mem(s23), 2n+q) == v : Nt.Wd} -> @h2: {Scan.run(Nat.add(M.len(rest), 1n+j), 1n+(2n+q), y, e, s23, fs) == t12 : Nt.Res} -> {Scan.run(1n+Nat.add(M.len(rest), 1n+j), 2n+q, y, e, s23, fs) == t12 : Nt.Res}}(s, scans.pages(Con{v, rest}, 2n+q, y, e, ws, s, pages, h, hy), hv, er), (Ah.shift.drop(1n, q, s, t2, sh), (fl, (ones, (words.con(M.len(rest), Sp.State.mem(t2), 2n+q, v, ns, (%hv : {Nt.Mem.get(Sp.State.mem(t2), 2n+q) == _ : Nt.Wd}; Ah.shift.word(q, s, t2, sh)), wd), (Inl{(no, {==})}, nd))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}} : @h3: Scanned(rest, 1n+q, e, n, ws, pg, s, Scan.run(Nat.add(M.len(rest), 1n+j), 3n+q, y, e, s, fs)) -> t13}(scan.run(rest, j, 1n+q, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, s, ws, hf, scans.next(v, rest, 2n+q, y, e, ws, s, pages, h)))); \{Inr: \{Tuple: +a => \{Tuple: +i => \{Tuple: +k => \{Tuple: +t => \{Tuple: +b => (-t16 = Named(ws, e, a, t, b); (-t6 = Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Hd.any()); (+t4 = Nt.Flat.sets(ws, Nat.add(Group(b), e), Nt.Wd.num{1n}); \{Tuple: +ua => (+t15 = turned.shift(s, ws, pg, q, b, i, k, ua, e); (+t8: Nt.Wd = Nt.Wd.arr{2n+b, i, k, ua}; (+t7: Nt.Wd = Nt.Wd.arr{a, i, k, ua}; (+t5 = Turned(s, ws, pg, 2n+q, b, i, k, ua, e); \{Tuple: +ev => \{Tuple: ft => na0 => (+na = {na0 : t16}; %Equal.sym(Nt.Wd, v, t7, ev) : Scanned(Con{_, rest}, q, e, n, ws, pg, s, t3); +v3 = {t7 : Nt.Wd}; +lt2 = scans.lt(v3, rest, 2n+q, y, e, ws, s, pages, (%ev : Scans(Con{_, rest}, 2n+q, y, e, ws, s, pages); h)); +fx2 = {Ft.below(3n+q, Te2.mul.of2(pages), cy, K.le.trans(3n+q, y, Te2.mul.of2(pages), lt2, hy)) : K.Yes(Nt.Nat.fits(3n+q))}; +one = {Nt.Wd.num{1n} : Nt.Wd}; +z = Nat.add(Group(b), e); +zn = {L.le([Group(b), Group(e), n, e], [L.F{L.V{0n}, L.V{1n}}, L.f.P6()], L.P{L.C{1n}, L.P{L.V{0n}, L.V{3n}}}, L.P{L.V{2n}, L.V{3n}}, (group.up(b, e, K.le.trans(b, 3n+b, e, L.le.up(3n, b), {\{Tuple: _ => \{Tuple: _ => l => l; \{}}; \{}} : @h5: t16 -> Sp.Le(3n+b, e)}(na))), (hn, {==}))) : Sp.Le(1n+z, Nat.add(n, e))}; +t1 = K.le.trans(1n+z, Nat.add(n, e), Nat.mul(pg, Nt.Page.words()), zn, hi); +ws13 = Nt.Flat.sets(ws, z, one); +s15 = t5; {\{Tuple: +ps2 => \{Tuple: +u2 => (+t14: Nt.Res = Nt.Res.ret{Nt.Wd.num{0n}, u2}; \{Tuple: +ns2 => \{Tuple: er2 => \{Tuple: +sh2 => \{Tuple: fl2 => \{Tuple: +ones2 => \{Tuple: wd2 => nd2 => (+one3 = {Nt.Wd.num{1n} : Nt.Wd}; +z3 = Nat.add(Group(b), e); +w3 = {t8 : Nt.Wd}; +s14 = t5; +lz = {L.le.up(Group(b), e) : Sp.Le(e, z3)}; +ws12 = Nt.Flat.sets(ws, z3, one3); +qs = {Con{Am.Put{z3, one3}, ps2} : List<&2, Am.Put>}; +nd0 = {Inr{(a, (i, (k, (t, (b, (ua, ({==}, ({==}, (named.puts(ps2, Nat.add(n, e), ws12, e, a, t, b, ones2, named.set(ws, e, a, t, b, z3, one3, lz, na)), ones.keep(ps2, ws12, e, Nat.add(n, e), z3, ones2, Am.sets.same(ws, z3, one3)))))))))))} : Word.noted(t7, w3, Am.Puts(qs, ws), e)}; (qs, (u2, (Con{w3, ns2}, ({\{Nt.State: +m2 => gs2 => +pages22 => max2 => oks2 => +hy22 => hv22 => \{Tuple: at => \{Tuple: +la => +lb2 => +hf2 => h22 => (+s03 = {Nt.State{m2, gs2, pages22, max2, oks2} : Nt.State}; +x = {2n+q : Nat}; +t11 = K.le.trans(1n+x, y, Te2.mul.of2(pages22), lt2, hy22); +v2 = {t7 : Nt.Wd}; +w = {t8 : Nt.Wd}; +f = {Nt.Wd.flat{ws, pg} : Nt.Wd}; +one2 = {Nt.Wd.num{1n} : Nt.Wd}; +z2 = Nat.add(Group(b), e); +top = Nat.mul(pg, Nt.Page.words()); +fz = {Ft.below(z2, top, c, L.le([Group(b), e, top], [t10], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (t1, {==}))) : K.Yes(Nt.Nat.fits(z2))}; +fb = {Ft.below(2n+b, top, c, L.le([Group(b), e, top, b], [t10, L.F{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}], L.P{L.C{2n}, L.V{3n}}, L.V{2n}, (t1, (lb2, {==})))) : K.Yes(Nt.Nat.fits(2n+b))}; +t9 = Ak.fits.less(b, 2n+b, L.le.up(2n, b), fb); +fa = {Ft.below(a, top, c, L.le([Group(b), e, top, a], [t10, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], L.V{3n}, L.V{2n}, (t1, (la, {==})))) : K.Yes(Nt.Nat.fits(a))}; +s12 = Ah.Write(s03, x, w); D.fun.run(Rt.Fun.tidy.scan(), Nat.add(M.len(rest), 1n+j), [Nt.Wd.adr{x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], s03, fs, t14, found, {==}, Inr{(K.some.eq(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt2)), (v2, (Ah.load(m2, pages22, x, v2, t11, hv22), Inl{({==}, (A.Sh.wd(t, b), (Ao.fetch(s03, f, Hd.run.adr(v2), a, A.Sh.wd(t, b), hf2, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), L.le([Group(b), e, top, a], [t10, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], L.P{L.C{1n}, L.V{3n}}, L.V{2n}, (t1, (la, {==}))), at), (x, (w, (s12, ({==}, (Ao.op.at(Nt.Op.move{}, Some{v2}, Nt.Exp.op.run(Nt.Op.plus{}, t6, Some{Nt.Wd.num{2n}}), v2, Nt.Wd.adr{2n+b}, Some{w}, {==}, Ao.op.at(Nt.Op.plus{}, t6, Some{Nt.Wd.num{2n}}, Nt.Wd.adr{b}, Nt.Wd.num{2n}, Some{Nt.Wd.adr{2n+b}}, Ag.sh.adr(t, b, t9), {==}, Ao.plus(b, 2n, 2n+b, {==}, fb)), O.fit.yes(w, Nt.Nat.fits8(2n+b) && Nt.Flat.fits(i, k), K.and.i(Nt.Nat.fits8(2n+b), Nt.Flat.fits(i, k), Ft.eight(2n+b, top, c, L.le([Group(b), e, top, b], [t10, L.F{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}], L.P{L.C{3n}, L.V{3n}}, L.V{2n}, (t1, (lb2, {==})))), ft))), (Ah.store(s03, x, w, t11, K.le.of_zero(q)), (one2, (Turned(s03, ws, pg, x, b, i, k, ua, e), ({==}, (Ao.store(s12, f, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, Group.exp(t6)), z2, one2, (%hf2 : {Nt.State.flat(s12) == _ : Nt.Wd}; Ah.write.flat(s03, q, w)), (%Equal.sym(Maybe<&2, Nt.Wd>, t6, Some{Nt.Wd.adr{b}}, Ag.sh.adr(t, b, t9)) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, Group.exp(_)) == Some{Nt.Wd.adr{Nat.add(Group(b), e)}} : Maybe<&2, Nt.Wd>}; Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{e}}, Group.exp(Some{Nt.Wd.adr{b}}), Nt.Wd.adr{e}, Nt.Wd.num{Group(b)}, Some{Nt.Wd.adr{Nat.add(Group(b), e)}}, {==}, group.exp(b, t9), Ao.plus(e, Group(b), Nat.add(Group(b), e), {==}, fz))), t1), ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}, Nt.Wd.adr{e}], (next.words(x, y, e, fx2), h22)))))))))))))))})))})); \{}}; \{}}; \{}} : @s22: Nt.State -> @+hy22: Sp.Le(y, Ah.mul.words(s22)) -> @+hv22: {Nt.Mem.get(Sp.State.mem(s22), 2n+q) == t7 : Nt.Wd} -> @+named2: t16 -> @+hf2: {Nt.State.flat(s22) == Nt.Wd.flat{ws, pg} : Nt.Wd} -> @h22: {Scan.run(Nat.add(M.len(rest), 1n+j), 3n+q, y, e, Turned(s22, ws, pg, 2n+q, b, i, k, ua, e), fs) == t14 : Nt.Res} -> {Scan.run(1n+Nat.add(M.len(rest), 1n+j), 2n+q, y, e, s22, fs) == t14 : Nt.Res}}(s, scans.pages(Con{v3, rest}, 2n+q, y, e, ws, s, pages, (%ev : Scans(Con{_, rest}, 2n+q, y, e, ws, s, pages); h), hy), scans.word(v3, rest, 2n+q, y, e, ws, s, pages, (%ev : Scans(Con{_, rest}, 2n+q, y, e, ws, s, pages); h)), na, hf, er2), (Ah.shift.trans(q, s, s14, u2, t15, Ah.shift.drop(1n, q, s14, u2, sh2)), (fl2, ((({==}, (lz, zn)), ones2), (words.con(M.len(rest), Sp.State.mem(u2), 2n+q, w3, ns2, Equal.trans(Nt.Wd, Nt.Mem.get(Sp.State.mem(u2), 2n+q), Nt.Mem.get(Sp.State.mem(s14), 2n+q), w3, Ah.shift.word(q, s14, u2, sh2), (+w22 = {t8 : Nt.Wd}; +s122 = Ah.Write(s, 2n+q, w22); +f2 = {Nt.Wd.flat{t4, pg} : Nt.Wd}; (%Ah.write.word(s, 2n+q, w22) : {Nt.Mem.get(Sp.State.mem(Ao.With(s122, f2)), 2n+q) == _ : Nt.Wd}; Ah.shift.word(q, s122, Ao.With(s122, f2), Ah.shift.of(1n+q, s122, Ao.With(s122, f2), As.moves.with(s122, f2)))))), wd2), (nd0, nd2)))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}} : @h4: Scanned(rest, 1n+q, e, n, t4, pg, t5, Scan.run(Nat.add(M.len(rest), 1n+j), 3n+q, y, e, s15, fs)) -> Scanned(Con{t7, rest}, q, e, n, ws, pg, s, t3)}(scan.run(rest, j, 1n+q, y, e, n, pg, pages, fs, found, c, cy, hy, hn, hi, s15, ws13, Ao.flat.with(Ah.Write(s, 2n+q, t8), Nt.Wd.flat{ws13, pg}), {\{Tuple: same => \{Tuple: ok => \{Tuple: ey => p => (+n2 = M.len(rest); +t22 = t5; (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n2, Sp.State.mem(t22), 3n+q), Hp.Mem.words(n2, Sp.State.mem(s), 3n+q), rest, (+w2 = {t8 : Nt.Wd}; +s02 = {s : Nt.State}; +s13 = Ah.Write(s02, 2n+q, w2); (%Ah.write.words(n2, s02, 2n+q, w2) : {Hp.Mem.words(n2, Sp.State.mem(Turned(s02, ws, pg, 2n+q, b, i, k, ua, e)), 3n+q) == _ : List<&2, Nt.Wd>}; Ah.with.words(n2, s13, Nt.Wd.flat{t4, pg}, 1n+q))), same), (words.set(rest, ws, e, Nat.add(Group(b), e), Nt.Wd.num{1n}, L.le.up(Group(b), e), ok), (ey, (%p : {Ah.State.pages(t22) == _ : Nat}; Ah.shift.pages(q, s, t22, t15)))))); \{}}; \{}}; \{}} : @h32: Scans(rest, 3n+q, y, e, ws, s, pages) -> Scans(rest, 3n+q, y, e, t4, t5, pages)}(scans.next(v3, rest, 2n+q, y, e, ws, s, pages, (%ev : Scans(Con{_, rest}, 2n+q, y, e, ws, s, pages); h)))))); \{}}; \{}})))); \{}}))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @o2: Word.ok(v, ws, e) -> t13}({\{Tuple: _ => \{Tuple: \{Tuple: ok2 => _ => _ => ok2; \{}}; \{}}; \{}} : @h6: Scans(Con{v, rest}, 2n+q, y, e, ws, s, pages) -> Word.ok(v, ws, e)}(h))
