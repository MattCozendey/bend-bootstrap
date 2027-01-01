# arrays: Rt.tidy.heal, which gives a block of its own to each array that is an older version
# ===========================================================================================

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
import ./gc_held.bend as Hd
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_ops.bend as Ao
import ./arr_dir.bend as Ad
import ./arr_state.bend as As
import ./arr_seal.bend as Ase
import ./arr_get.bend as Ag
import ./arr_look.bend as Al
import ./arr_num.bend as An
import ./arr_els.bend as Ae
import ./arr_cell.bend as Ace
import ./arr_ver.bend as Av
import ./arr_set.bend as Ast
import ./arr_made.bend as Ad2
import ./arr_copy.bend as Ac
import ./arr_half.bend as Afh
import ./arr_marks.bend as Mk
import ./arr_heap.bend as Ah

# Words before and after
# ----------------------

# an array of the word v is in ds
def Fine(+ds: List<&2, A.Blk>, +v: Nt.Wd) -> Data:
  Sp.Alt(Mk.No.arr(v), Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => Hp.Ex(Sp.Tree, z => Sp.And({v == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, A.Arr(ds, a, s, k, z))))))))

def Fines(+ds: List<&2, A.Blk>, vs: List<&2, Nt.Wd>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Sp.And(Fine(ds, v), Fines(ds, rest))

# the word v of ds became w of es, which stands for the same
def Same(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd) -> Data:
  Sp.Alt(Sp.And(Mk.No.arr(v), {w == v : Nt.Wd}), Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Nat, c => Hp.Ex(Nat, j => Hp.Ex(Bool, u => Hp.Ex(Bool, u2 => Hp.Ex(Sp.Tree, z => Sp.And({v == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, Sp.And({w == Nt.Wd.arr{c, j, k, u2} : Nt.Wd}, Sp.And(A.Arr(ds, a, s, k, z), A.Arr(es, c, j, k, z)))))))))))))

def Sames(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>) -> Data:
  match vs ns:
    case Nil{} Nil{}:
      Unit
    case Con{+v, rest} Con{+w, more}:
      Sp.And(Same(ds, es, v, w), Sames(ds, es, rest, more))
    case _ _:
      Empty

# z is a part of the newest version c of a block
def Newest(+es: List<&2, A.Blk>, +c: Nat, +j: Nat, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(A.Sh, t => Hp.Ex(Nat, m => Hp.Ex(List<&2, A.Row()>, eb => Hp.Ex(List<&2, A.Old>, us => Sp.And({c == A.Olds.top(us, 2n+b) : Nat}, Sp.And(A.Dir.has(es, b, A.Blk{t, m, eb, us}),
    Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), j), A.Els.len(eb)), Sp.And({Nt.Flat.is_at(k, j) == True{} : Bool}, {z == A.Els.tree(t, k, j, eb) : Sp.Tree})))))))))

# as Same, and w is a newest version
def Top(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd) -> Data:
  Sp.Alt(Sp.And(Mk.No.arr(v), {w == v : Nt.Wd}), Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Nat, c => Hp.Ex(Nat, j => Hp.Ex(Bool, u => Hp.Ex(Bool, u2 => Hp.Ex(Sp.Tree, z => Sp.And({v == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, Sp.And({w == Nt.Wd.arr{c, j, k, u2} : Nt.Wd}, Sp.And(A.Arr(ds, a, s, k, z), Newest(es, c, j, k, z)))))))))))))

def Tops(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, vs: List<&2, Nt.Wd>, ns: List<&2, Nt.Wd>) -> Data:
  match vs ns:
    case Nil{} Nil{}:
      Unit
    case Con{+v, rest} Con{+w, more}:
      Sp.And(Top(ds, es, v, w), Tops(ds, es, rest, more))
    case _ _:
      Empty

def arr.after(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, +after: A.Dir.after(ds, es), h: A.Arr(ds, a, s, k, z)) -> A.Arr(es, a, s, k, z):
  (+t, (+ea, (sees, rest))) = h
  (t, (ea, (Ad.dir.sees(ds, es, a, t, ea, after, sees), rest)))

def newest.arr(+es: List<&2, A.Blk>, +c: Nat, +j: Nat, +k: Nat, +z: Sp.Tree, h: Newest(es, c, j, k, z)) -> A.Arr(es, c, j, k, z):
  (+b, (+t, (+m, (+eb, (+us, (+e, (has, more))))))) = h
  (t, (eb, ((b, (A.Blk{t, m, eb, us}, (has, ({==}, (%Equal.sym(Nat, c, A.Olds.top(us, 2n+b), e) : {A.Vers.at(us, eb, 2n+b, _) == Some{eb} : Maybe<&2, List<&2, A.Row()>>}; Ag.at.top(us, eb, 2n+b)))))), more)))

def newest.stay(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +c: Nat, +j: Nat, +k: Nat, +z: Sp.Tree, +st: Ad.Stay(ds, es), h: Newest(ds, c, j, k, z)) -> Newest(es, c, j, k, z):
  (+b, (+t, (+m, (+eb, (+us, (e, (has, more))))))) = h
  (b, (t, (m, (eb, (us, (e, (Ad.stay.has(ds, es, b, A.Blk{t, m, eb, us}, {==}, st, has), more)))))))

def top.same(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, h: Top(ds, es, v, w)) -> Same(ds, es, v, w):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{+u, Tuple{+u2, Tuple{+z, Tuple{ev, Tuple{ew, Tuple{x, y}}}}}}}}}}}}:
      Inr{(a, (s, (k, (c, (j, (u, (u2, (z, (ev, (ew, (x, newest.arr(es, c, j, k, z, y))))))))))))}

def top.stay(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +st: Ad.Stay(ds, es), h: Top(d0, ds, v, w)) -> Top(d0, es, v, w):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{+u, Tuple{+u2, Tuple{+z, Tuple{ev, Tuple{ew, Tuple{x, y}}}}}}}}}}}}:
      Inr{(a, (s, (k, (c, (j, (u, (u2, (z, (ev, (ew, (x, newest.stay(ds, es, c, j, k, z, st, y))))))))))))}

def fine.same(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +af: A.Dir.after(ds, es), h: Fine(ds, v)) -> Same(ds, es, v, v):
  match h:
    case Inl{x}:
      Inl{(x, {==})}
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+z, Tuple{+ev, +x}}}}}}}:
      Inr{(a, (s, (k, (a, (s, (u, (u, (z, (ev, (ev, (x, arr.after(ds, es, a, s, k, z, af, x))))))))))))}

def fines.same(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, vs: List<&2, Nt.Wd>, +af: A.Dir.after(ds, es), h: Fines(ds, vs)) -> Sames(ds, es, vs, vs):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{x, more}:
      (fine.same(ds, es, v, af, x), fines.same(ds, es, rest, af, more))

def stay.one(+x: A.Blk, +end: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, b: Bool, e: {A.Blk.is_gap(x) == b : Bool}, +st: Ad.Stay(ds, es), h: Sp.Alt({A.Blk.is_gap(x) == True{} : Bool}, A.Dir.has(ds, end, x))) -> Sp.Alt({A.Blk.is_gap(x) == True{} : Bool}, A.Dir.has(es, end, x)):
  match b e h:
    case True{} e1 _:
      Inl{e1}
    case _ _ Inl{g}:
      Inl{g}
    case False{} e1 Inr{has}:
      Inr{Ad.stay.has(ds, es, end, x, e1, st, has)}

def stay.trans(xs: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, h: Ad.Stay(xs, ds), +st: Ad.Stay(ds, es)) -> Ad.Stay(xs, es):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, more}:
      (stay.one(x, A.Dir.end(rest), ds, es, A.Blk.is_gap(x), {==}, st, a), stay.trans(rest, ds, es, more, st))

# The code
# --------

def Heal.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.heal()}) == Some{Rt.Fun.tidy.heal()} : Maybe<&2, Nt.Fun>}, Ac.Copy.found(fs))

def Heal.run(+k: Nat, +x: Nat, +y: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy.heal()}, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s, fs)

def heal.end(s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +fs: List<&2, Nt.Fun>, found: Heal.found(fs), +eq: {x == y : Nat}) -> {Heal.run(1n+j, x, y, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, code, {==},
        Inl{(O.some(Bool, Nat.is_eq(x, y), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))})

def next.words(+x: Nat, +y: Nat, h: {Nt.Nat.fits(1n+x) == True{} : Bool}) -> {Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Some{[Nt.Wd.adr{y}]}) == Some{[Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{y}]}, [Nt.Wd.adr{y}], Ao.plus(x, 1n, 1n+x, {==}, h), {==})

# the word at x is no array
def heal.skip(s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +v: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Heal.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +hv: {Nt.Mem.get(Sp.State.mem(s), x) == v : Nt.Wd},
  no: Mk.No.arr(v), h: {Heal.run(j, 1n+x, y, s, fs) == o : Nt.Res}) -> {Heal.run(1n+j, x, y, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, o, code, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah.load(m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv), Inr{(no, ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}], (next.words(x, y, fx), h)))})))})

# what the memory f has for the version a: the shape t of the block at b, whose newest version is c
def Read(+f: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +c: Nat) -> Data:
  Sp.And(Sp.And(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.And(Ao.In(f, a), {Nt.Nat.fits(a) == True{} : Bool})), Sp.And(Sp.And(A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{c}), Sp.And(Ao.In(f, b), {Nt.Nat.fits(b) == True{} : Bool})), {Nt.Nat.fits(c) == True{} : Bool}))

def adr.exp(+a: Nat, +i: Nat, +k: Nat, +uv: Bool, h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.adr{}, Nt.Wd.arr{a, i, k, uv}, Hd.any()) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), h)

def newest.exp(+a: Nat, +i: Nat, +k: Nat, +uv: Bool, +c: Nat, +r: Bool, fa: {Nt.Nat.fits(a) == True{} : Bool}, fc: {Nt.Nat.fits(c) == True{} : Bool}, e: {Nat.is_eq(c, a) == r : Bool}) ->
  {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{c}), Nt.Op.run(Nt.Op.adr{}, Nt.Wd.arr{a, i, k, uv}, Hd.any())) == Some{r} : Maybe<&2, Bool>}:
  Ao.test.at(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{c}), Nt.Op.run(Nt.Op.adr{}, Nt.Wd.arr{a, i, k, uv}, Hd.any()), Nt.Wd.adr{c}, Nt.Wd.adr{a}, Some{r}, Ao.plus(0n, c, c, K.add.zero(c), fc), adr.exp(a, i, k, uv, fa), O.some(Bool, Nat.is_eq(c, a), r, e))

# the word at x is a newest version
def heal.newest(s: Nt.State, +j: Nat, +x: Nat, +y: Nat, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +t: A.Sh, +b: Nat, +c: Nat, +f: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Heal.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool},
  +hv: {Nt.Mem.get(Sp.State.mem(s), x) == Nt.Wd.arr{a, i, k, uv} : Nt.Wd}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, rd: Read(f, a, t, b, c), e: {Nat.is_eq(c, a) == True{} : Bool}, h: {Heal.run(j, 1n+x, y, s, fs) == o : Nt.Res}) -> {Heal.run(1n+j, x, y, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (code, _) = found
      ((ia, (na, fa0)), ((ib, (nb, fb)), fc)) = rd
      +fa = {fa0 : {Nt.Nat.fits(a) == True{} : Bool}}
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      D.fun.run(Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, o, code, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah.load(m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv), Inl{({==},
          (tw, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), a, tw, hf, adr.exp(a, i, k, uv, fa), na, ia),
            (Nt.Wd.num{c}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{c}, hf, Ag.sh.adr(t, b, fb), nb, ib),
              Inl{(newest.exp(a, i, k, uv, c, True{}, fa, fc, e), ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}], (next.words(x, y, fx), h)))})))))})))})

# the word at x is an older version, and there is no memory for a copy
def heal.full(s: Nt.State, u: Nt.State, +j: Nat, +x: Nat, +y: Nat, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +t: A.Sh, +b: Nat, +c: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, found: Heal.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())),
  +hv: {Nt.Mem.get(Sp.State.mem(s), x) == Nt.Wd.arr{a, i, k, uv} : Nt.Wd}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, rd: Read(f, a, t, b, c), e: {Nat.is_eq(c, a) == False{} : Bool}, run: {Ac.Copy.run(j, Nt.Wd.arr{a, i, k, uv}, 0n, Nt.Wd.none{}, A.Sh.wd(t, b), s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}) ->
  {Heal.run(1n+j, x, y, s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}:
  match s u:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      (code, _) = found
      ((ia, (na, fa0)), ((ib, (nb, fb)), fc)) = rd
      +fa = {fa0 : {Nt.Nat.fits(a) == True{} : Bool}}
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +u0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      D.fun.run(Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, Nt.Res.ret{Nt.Wd.none{}, u0}, code, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah.load(m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv), Inl{({==},
          (tw, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), a, tw, hf, adr.exp(a, i, k, uv, fa), na, ia),
            (Nt.Wd.num{c}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{c}, hf, Ag.sh.adr(t, b, fb), nb, ib),
              Inr{(newest.exp(a, i, k, uv, c, False{}, fa, fc, e), ([v, Nt.Wd.num{0n}, Nt.Wd.none{}, tw], (Nt.Wd.none{}, (u0, ({==}, (run, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))})))))})))})

# the word at x is an older version, and it becomes the array at d
def heal.copied(s: Nt.State, u: Nt.State, +j: Nat, +x: Nat, +y: Nat, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +d: Nat, +t: A.Sh, +b: Nat, +c: Nat, +f: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Heal.found(fs), +lt: Sp.Le(1n+x, y), +hy: Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), +hu: Sp.Le(y, Nat.mul(Ah.State.pages(u), Nt.Page.words())), +two: Sp.Le(2n, x), +fx: {Nt.Nat.fits(1n+x) == True{} : Bool},
  +hv: {Nt.Mem.get(Sp.State.mem(s), x) == Nt.Wd.arr{a, i, k, uv} : Nt.Wd}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, rd: Read(f, a, t, b, c), e: {Nat.is_eq(c, a) == False{} : Bool}, run: {Ac.Copy.run(j, Nt.Wd.arr{a, i, k, uv}, 0n, Nt.Wd.none{}, A.Sh.wd(t, b), s, fs) == Nt.Res.ret{Nt.Wd.arr{d, 0n, k, True{}}, u} : Nt.Res},
  h: {Heal.run(j, 1n+x, y, Ah.Write(u, x, Nt.Wd.arr{d, 0n, k, True{}}), fs) == o : Nt.Res}) -> {Heal.run(1n+j, x, y, s, fs) == o : Nt.Res}:
  match s u:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      (code, _) = found
      ((ia, (na, fa0)), ((ib, (nb, fb)), fc)) = rd
      +fa = {fa0 : {Nt.Nat.fits(a) == True{} : Bool}}
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +u0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +w = {Nt.Wd.arr{d, 0n, k, True{}} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      D.fun.run(Rt.Fun.tidy.heal(), j, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], s0, fs, o, code, {==},
        Inr{(O.some(Bool, Nat.is_eq(x, y), False{}, M.ne.lt(x, y, lt)), (v, (Ah.load(m, pages, x, v, K.le.trans(1n+x, y, Nat.mul(pages, Nt.Page.words()), lt, hy), hv), Inl{({==},
          (tw, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), a, tw, hf, adr.exp(a, i, k, uv, fa), na, ia),
            (Nt.Wd.num{c}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.adr{}, tw, Hd.any()), b, Nt.Wd.num{c}, hf, Ag.sh.adr(t, b, fb), nb, ib),
              Inr{(newest.exp(a, i, k, uv, c, False{}, fa, fc, e), ([v, Nt.Wd.num{0n}, Nt.Wd.none{}, tw], (w, (u0, ({==}, (run, Inr{({==},
                (x, (w, (Ah.Write(u0, x, w), ({==}, ({==}, (Ah.store(u0, x, w, K.le.trans(1n+x, y, Nat.mul(pages1, Nt.Page.words()), lt, hu), two),
                  ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{y}], (next.words(x, y, fx), h)))))))))}))))))})))))})))})

# One word
# --------

# what a run knows of the words vs from 2+q on, in the state s, whose arrays are ds
def Heaps(+vs: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +s: Nt.State) -> Data:
  Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(s), 2n+q) == vs : List<&2, Nt.Wd>}, Sp.And({Nat.add(M.len(vs), 2n+q) == y : Nat}, Sp.And({Ah.State.pages(s) == pages : Nat}, Sp.And({Sp.State.max(s) == max : Nat}, A.Flat.is(Nt.State.flat(s), ds, max)))))

# there is a block in es
def Some.blk(+es: List<&2, A.Blk>) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(A.Blk, x => Sp.And({A.Blk.is_gap(x) == False{} : Bool}, A.Dir.has(es, b, x))))

# from s to t the memory of arrays is the same, or it has a block
def Grew(+s: Nt.State, +t: Nt.State, +es: List<&2, A.Blk>) -> Data:
  Sp.Alt({Nt.State.flat(t) == Nt.State.flat(s) : Nt.Wd}, Some.blk(es))

def grew.trans(+s: Nt.State, +u: Nt.State, +t: Nt.State, +xs: List<&2, A.Blk>, +es: List<&2, A.Blk>, +st: Ad.Stay(xs, es), a: Grew(s, u, xs), b: Grew(u, t, es)) -> Grew(s, t, es):
  match a b:
    case _ Inr{x}:
      Inr{x}
    case Inl{e} Inl{g}:
      Inl{Equal.trans(Nt.Wd, Nt.State.flat(t), Nt.State.flat(u), Nt.State.flat(s), g, e)}
    case Inr{Tuple{+b0, Tuple{+x, Tuple{+no, has}}}} Inl{_}:
      Inr{(b0, (x, (no, Ad.stay.has(xs, es, b0, x, no, st, has))))}

# the words vs of d0 became ns, and the arrays ds became es. A run that found no memory gives none, and
# then some words are older versions still
def Healed(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +max: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, es => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And(Sp.And(Ah.Shift(q, y, s, t), Sp.And(A.Flat.is(Nt.State.flat(t), es, max), Ad.Stay(ds, es))), Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(t), 2n+q) == ns : List<&2, Nt.Wd>},
    Sp.Alt(Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(Tops(d0, es, vs, ns), Grew(s, t, es))), Sp.And({r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Sames(d0, es, vs, ns))))))))

def ended.con(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +rest: List<&2, Nt.Wd>, +ns: List<&2, Nt.Wd>, +s: Nt.State, +u: Nt.State, +t: Nt.State, +r: Nt.Res, +o: Nt.Res, +gr: Grew(s, u, ds), +st: Ad.Stay(ds, es), +top: Top(d0, ds, v, w), up: @+x: Nt.Res -> {r == x : Nt.Res} -> {o == x : Nt.Res},
  h: Sp.Alt(Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(Tops(d0, es, rest, ns), Grew(u, t, es))), Sp.And({r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Sames(d0, es, rest, ns)))) ->
  Sp.Alt(Sp.And({o == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(Tops(d0, es, Con{v, rest}, Con{w, ns}), Grew(s, t, es))), Sp.And({o == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Sames(d0, es, Con{v, rest}, Con{w, ns}))):
  match h:
    case Inl{Tuple{e, Tuple{more, g2}}}:
      Inl{(up(Nt.Res.ret{Nt.Wd.num{0n}, t}, e), ((top.stay(d0, ds, es, v, w, st, top), more), grew.trans(s, u, t, ds, es, st, gr, g2)))}
    case Inr{Tuple{e, more}}:
      Inr{(up(Nt.Res.ret{Nt.Wd.none{}, t}, e), (top.same(d0, es, v, w, top.stay(d0, ds, es, v, w, st, top)), more))}

# the word v became w in the state u, whose arrays are xs, and the run went on from there
def healed.con(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +rest: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +max: Nat, +s: Nt.State, +u: Nt.State, +r: Nt.Res, +o: Nt.Res, +sh: Ah.Shift(q, y, s, u), +st: Ad.Stay(ds, xs), +gr: Grew(s, u, xs), +top: Top(d0, xs, v, w), +hw: {Nt.Mem.get(Sp.State.mem(u), 2n+q) == w : Nt.Wd},
  up: @+x: Nt.Res -> {r == x : Nt.Res} -> {o == x : Nt.Res}, h: Healed(d0, xs, rest, 1n+q, y, max, u, r)) -> Healed(d0, ds, Con{v, rest}, q, y, max, s, o):
  (+t, (+es, (+ns, ((+sh2, (is0, st0)), (wd, more))))) = h
  +st2 = {st0 : Ad.Stay(xs, es)}
  (t, (es, (Con{w, ns}, ((Ah.shift.trans(q, y, s, u, t, sh, Ah.shift.drop(1n, q, y, u, t, sh2)), (is0, stay.trans(ds, xs, es, st, st2))),
    (Mk.words.con(M.len(rest), Sp.State.mem(t), 2n+q, w, ns, Equal.trans(Nt.Wd, Nt.Mem.get(Sp.State.mem(t), 2n+q), Nt.Mem.get(Sp.State.mem(u), 2n+q), w, Ah.shift.word(q, y, u, t, sh2), hw), wd), ended.con(d0, xs, es, v, w, rest, ns, s, u, t, r, o, gr, st2, top, up, more))))))

def Heal.less(+d0: List<&2, A.Blk>, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+s: Nt.State -> @+ds: List<&2, A.Blk> -> A.Dir.after(d0, ds) -> Heaps(rest, 1n+q, y, pages, max, ds, s) -> Healed(d0, ds, rest, 1n+q, y, max, s, Heal.run(p, 3n+q, y, s, fs))

def heaps.next(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +s: Nt.State, h: Heaps(Con{v, rest}, q, y, pages, max, ds, s)) -> Heaps(rest, 1n+q, y, pages, max, ds, s):
  (same, (ey, more)) = h
  +n = M.len(rest)
  (Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, l => Mk.tail(l), Hp.Mem.words(1n+n, Sp.State.mem(s), 2n+q), Con{v, rest}, same), (Equal.trans(Nat, Nat.add(n, 3n+q), 1n+Nat.add(n, 2n+q), y, L.ring([n, q], L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, {==}, {==}), ey), more))

def heaps.word(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +q: Nat, -y: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, +s: Nt.State, h: Heaps(Con{v, rest}, q, y, pages, max, ds, s)) -> {Nt.Mem.get(Sp.State.mem(s), 2n+q) == v : Nt.Wd}:
  (same, _) = h
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => Mk.head(l), Hp.Mem.words(1n+M.len(rest), Sp.State.mem(s), 2n+q), Con{v, rest}, same)

# the state u after a move from s, whose arrays are es, with the word w
def heaps.write(+rest: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +s: Nt.State, +u: Nt.State, +w: Nt.Wd, +mv: As.Moves(s, u), is0: A.Flat.is(Nt.State.flat(u), es, max), h: Heaps(rest, 1n+q, y, pages, max, ds, s)) -> Heaps(rest, 1n+q, y, pages, max, es, Ah.Write(u, 2n+q, w)):
  (same, (+ey, (ep, (em, _)))) = h
  +n = M.len(rest)
  +s2 = Ah.Write(u, 2n+q, w)
  +lt = {L.lin([n, q, y], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}], (L.le.eq(Nat.add(n, 3n+q), y, ey), Unit{}), {==}) : Sp.Le(3n+q, y)}
  +sh = {Ah.shift.trans(q, y, s, u, s2, Ah.shift.of(q, y, s, u, mv), Ah.shift.write(q, y, u, w, lt)) : Ah.Shift(q, y, s, s2)}
  (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(s2), 3n+q), Hp.Mem.words(n, Sp.State.mem(u), 3n+q), rest, Ah.write.words(n, u, 2n+q, w), Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Sp.State.mem(u), 3n+q), Hp.Mem.words(n, Sp.State.mem(s), 3n+q), rest, Ah.moves.words(n, s, u, 1n+q, mv), same)),
    (ey, (Equal.trans(Nat, Ah.State.pages(s2), Ah.State.pages(s), pages, Ah.shift.pages(q, y, s, s2, sh), ep), (Equal.trans(Nat, Sp.State.max(s2), Sp.State.max(s), max, Ah.shift.max(q, y, s, s2, sh), em),
      (%Equal.sym(Nt.Wd, Nt.State.flat(s2), Nt.State.flat(u), Ah.write.flat(u, q, w)) : A.Flat.is(_, es, max); is0)))))

def in.block(+f: Nt.Wd, +b: Nat, +t: A.Sh, +m: Nat, -eb: List<&2, A.Row()>, -us: List<&2, A.Old>, h: Al.Block.is(A.Blk{t, m, eb, us}, b, Nt.Flat.ws(f), A.Flat.end(f))) -> Sp.And(A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Ao.In(f, b)):
  ((_, (i, _)), (_, le)) = h
  (i, L.lin([b, Nat.mul(Nt.Flat.size(m), A.Sh.r(t)), A.Flat.end(f)], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, L.V{2n}}], (le, Unit{}), {==}))

# what the memory has for a version of a block
def read.of(+ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +b: Nat, +m: Nat, +eb: List<&2, A.Row()>, +us: List<&2, A.Old>, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +has: A.Dir.has(ds, b, A.Blk{t, m, eb, us}), +at: {A.Vers.at(us, eb, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Read(f, a, t, b, A.Olds.top(us, 2n+b)):
  +y = {A.Blk{t, m, eb, us} : A.Blk}
  +ws = Nt.Flat.ws(f)
  +c = {As.flat.cap(f, ds, max, hm, flat) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
  +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
  +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
  +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, ws)}
  +bl = {Al.dir.block(ds, ws, b, y, in, has) : Al.Block.is(y, b, ws, A.Dir.end(ds))}
  +ln = {Ag.reads.linked(ds, f, b, y, rd, has) : A.Blk.linked(y, b, ds)}
  +wd = {Ag.blk.word(y, ds, ws, in, a, t, b, ea, ln, has, bl, {==}, at) : Ag.Word.at(ds, ws, a, A.Sh.wd(t, b))}
  +wt = {Ag.blk.word(y, ds, ws, in, A.Olds.top(us, 2n+b), t, b, eb, ln, has, bl, {==}, Ag.at.top(us, eb, 2n+b)) : Ag.Word.at(ds, ws, A.Olds.top(us, 2n+b), A.Sh.wd(t, b))}
  +ib = {in.block(f, b, t, m, eb, us, Ag.dir.is(ds, f, max, b, y, flat, has)) : Sp.And(A.Is(ws, b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Ao.In(f, b))}
  ((L.fst(A.Is(ws, a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd), (Al.held.in(ds, f, a, 1n, 1n+a, mm, L.snd(A.Is(ws, a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), wd), K.le.refl(1n+a)), Ag.top.fits(ds, f, a, A.Sh.wd(t, b), mm, wd))),
    ((L.fst(A.Is(ws, b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Ao.In(f, b), ib), (L.snd(A.Is(ws, b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Ao.In(f, b), ib), Ft.below(b, A.Flat.end(f), c, K.le.trans(b, 1n+b, A.Flat.end(f), L.le.up(1n, b), L.snd(A.Is(ws, b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Ao.In(f, b), ib))))), Ag.top.fits(ds, f, A.Olds.top(us, 2n+b), A.Sh.wd(t, b), mm, wt)))

def fresh.part(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +z: Sp.Tree, h: Ase.Fresh(t, k, es), ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree}) -> Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), 0n), A.Els.len(es)), Sp.And({Nt.Flat.is_at(k, 0n) == True{} : Bool}, {z == A.Els.tree(t, k, 0n, es) : Sp.Tree})):
  (_, (_, (len, _))) = h
  +n = Nt.Flat.size(k)
  ((%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(Nat.add(n, 0n), _); L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))), (An.at.zero(k), ez))

# a word that needs no change
def step.keep(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +v: Nt.Wd, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, ih: Heal.less(d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +h: Heaps(Con{v, rest}, q, y, pages, max, ds, s), +top: Top(d0, ds, v, v),
  up: @+x: Nt.Res -> {Heal.run(p, 3n+q, y, s, fs) == x : Nt.Res} -> {Heal.run(1n+p, 2n+q, y, s, fs) == x : Nt.Res}) -> Healed(d0, ds, Con{v, rest}, q, y, max, s, Heal.run(1n+p, 2n+q, y, s, fs)):
  healed.con(d0, ds, ds, v, v, rest, q, y, max, s, s, Heal.run(p, 3n+q, y, s, fs), Heal.run(1n+p, 2n+q, y, s, fs), Ah.shift.of(q, y, s, s, As.moves.refl(s)), Ad.stay.refl(ds), Inl{{==}}, top, heaps.word(v, rest, q, y, pages, max, ds, s, h), up, ih(s, ds, af, heaps.next(v, rest, q, y, pages, max, ds, s, h)))

# numbers: the word 2+q is before y, and y is in the memory
def Room(+q: Nat, +y: Nat, +pages: Nat, +s: Nt.State) -> Data:
  Sp.And(Sp.Le(3n+q, y), Sp.And(Sp.Le(y, Nat.mul(Ah.State.pages(s), Nt.Page.words())), Sp.And(Sp.Le(y, Nat.mul(pages, Nt.Page.words())), {Nt.Nat.fits(3n+q) == True{} : Bool})))

def room.of(+v: Nt.Wd, +rest: List<&2, Nt.Wd>, +q: Nat, +y: Nat, +pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, +s: Nt.State, +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), h: Heaps(Con{v, rest}, q, y, pages, max, ds, s)) -> Room(q, y, pages, s):
  (_, (+ey, (ep, _))) = h
  +n = M.len(rest)
  +lt = {L.lin([n, q, y], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}}], (L.le.eq(1n+Nat.add(n, 2n+q), y, ey), Unit{}), {==}) : Sp.Le(3n+q, y)}
  (lt, ((%Equal.sym(Nat, Ah.State.pages(s), pages, ep) : Sp.Le(y, Nat.mul(_, Nt.Page.words())); hy), (hy, Ft.below(3n+q, Nat.mul(pages, Nt.Page.words()), cy, K.le.trans(3n+q, y, Nat.mul(pages, Nt.Page.words()), lt, hy)))))

def heaps.flat(-vs: List<&2, Nt.Wd>, -q: Nat, -y: Nat, -pages: Nat, -max: Nat, -ds: List<&2, A.Blk>, -s: Nt.State, h: Heaps(vs, q, y, pages, max, ds, s)) -> Sp.And({Sp.State.max(s) == max : Nat}, A.Flat.is(Nt.State.flat(s), ds, max)):
  (_, (_, (_, more))) = h
  more

# an older version, after the run of the copy
def step.old(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +z: Sp.Tree, +t: A.Sh, +b: Nat, +c: Nat, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Heal.found(fs), ih: Heal.less(d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +arr: A.Arr(d0, a, i, k, z), +fines: Fines(d0, rest),
  +h: Heaps(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s), +room: Room(q, y, pages, s), +rd: Read(Nt.State.flat(s), a, t, b, c), +ne: {Nat.is_eq(c, a) == False{} : Bool}, g: Ad2.Bears(ds, max, s, Ac.Copy.run(p, Nt.Wd.arr{a, i, k, uv}, 0n, Nt.Wd.none{}, A.Sh.wd(t, b), s, fs), k, z)) -> Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(1n+p, 2n+q, y, s, fs)):
  match room g:
    case Tuple{+lt, Tuple{+hy, Tuple{+hy2, +fx}}} Inl{Tuple{+u, Tuple{e, Tuple{+mv, is0}}}}:
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +vs = {Con{v, rest} : List<&2, Nt.Wd>}
      (u, (ds, (vs, ((Ah.shift.of(q, y, s, u, mv), (is0, Ad.stay.refl(ds))), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(M.len(vs), Sp.State.mem(u), 2n+q), Hp.Mem.words(M.len(vs), Sp.State.mem(s), 2n+q), vs, Ah.moves.words(M.len(vs), s, u, q, mv), L.fst({Hp.Mem.words(M.len(vs), Sp.State.mem(s), 2n+q) == vs : List<&2, Nt.Wd>}, Sp.And({Nat.add(M.len(vs), 2n+q) == y : Nat}, Sp.And({Ah.State.pages(s) == pages : Nat}, Sp.And({Sp.State.max(s) == max : Nat}, A.Flat.is(Nt.State.flat(s), ds, max)))), h)),
        Inr{(heal.full(s, u, p, 2n+q, y, a, i, k, uv, t, b, c, Nt.State.flat(s), fs, found, lt, hy, heaps.word(v, rest, q, y, pages, max, ds, s, h), {==}, rd, ne, e), fines.same(d0, ds, vs, af, (Inr{(a, (i, (k, (uv, (z, ({==}, arr))))))}, fines)))})))))
    case Tuple{+lt, Tuple{+hy, Tuple{+hy2, +fx}}} Inr{Tuple{+d, Tuple{+u, Tuple{+xs, Tuple{e, Tuple{+mv, Tuple{+is0, Tuple{+st, Tuple{+b2, Tuple{+t2, Tuple{+e2, Tuple{+ed, Tuple{+has, Tuple{fresh, ez}}}}}}}}}}}}}}:
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +w = {Nt.Wd.arr{d, 0n, k, True{}} : Nt.Wd}
      +s2 = Ah.Write(u, 2n+q, w)
      +sh = {Ah.shift.trans(q, y, s, u, s2, Ah.shift.of(q, y, s, u, mv), Ah.shift.write(q, y, u, w, lt)) : Ah.Shift(q, y, s, s2)}
      healed.con(d0, ds, xs, v, w, rest, q, y, max, s, s2, Heal.run(p, 3n+q, y, s2, fs), Heal.run(1n+p, 2n+q, y, s, fs), sh, st, Inr{(b2, (Ase.New(t2, k, e2), ({==}, has)))}, Inr{(a, (i, (k, (d, (0n, (uv, (True{}, (z, ({==}, ({==}, (arr, (b2, (t2, (k, (e2, (Nil{}, (ed, (has, fresh.part(t2, k, e2, z, fresh, ez)))))))))))))))))))}, Ah.write.word(u, 2n+q, w),
        +x => r => heal.copied(s, u, p, 2n+q, y, a, i, k, uv, d, t, b, c, Nt.State.flat(s), x, fs, found, lt, hy, (%Equal.sym(Nat, Ah.State.pages(u), Ah.State.pages(s), Ah.shift.pages(q, y, s, u, Ah.shift.of(q, y, s, u, mv))) : Sp.Le(y, Nat.mul(_, Nt.Page.words())); hy), K.le.of_zero(q), fx, heaps.word(v, rest, q, y, pages, max, ds, s, h), {==}, rd, ne, e, r),
        ih(s2, xs, Ad.after.trans(d0, ds, xs, af, Ad.stay.after(ds, xs, st)), heaps.write(rest, q, y, pages, max, ds, xs, s, u, w, mv, is0, heaps.next(v, rest, q, y, pages, max, ds, s, h))))

def deep.of(+k: Nat, +h: Nat, e: {Nt.Flat.fits(h, k) == True{} : Bool}) -> Sp.Le(k, Nt.Flat.depth()):
  +a = Nat.is_le(k, Nt.Flat.depth())
  +b = Nt.Flat.is_at(k, h)
  +c = U32.is_lt(U32.from_nat(Nt.Flat.code(h, k)), 16777216)
  K.and.l(a, b, K.and.l(a && b, c, K.and.l(a && b && c, Nt.Nat.fits(Nt.Flat.code(h, k)), e)))

def step.new(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +z: Sp.Tree, +t: A.Sh, +ea: List<&2, A.Row()>, +b: Nat, +m: Nat, +eb: List<&2, A.Row()>, +us: List<&2, A.Old>, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Heal.found(fs), ih: Heal.less(d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +arr: A.Arr(d0, a, i, k, z), +fines: Fines(d0, rest),
  +h: Heaps(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s), +room: Room(q, y, pages, s), +rd: Read(Nt.State.flat(s), a, t, b, A.Olds.top(us, 2n+b)), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +has: A.Dir.has(ds, b, A.Blk{t, m, eb, us}), +at: {A.Vers.at(us, eb, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>},
  +le: Sp.Le(Nat.add(Nt.Flat.size(k), i), A.Els.len(ea)), +is_at: {Nt.Flat.is_at(k, i) == True{} : Bool}, +ez: {z == A.Els.tree(t, k, i, ea) : Sp.Tree}, +steps: Sp.Le(Ac.Steps(max), p), eq: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(1n+p, 2n+q, y, s, fs)):
  match room eq:
    case Tuple{+lt, Tuple{+hy, Tuple{+hy2, +fx}}} Inl{+yes}:
      +c = A.Olds.top(us, 2n+b)
      +v = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +ce = {K.eq.nat(c, a, yes) : {c == a : Nat}}
      +ee = {Ast.vers.top(us, eb, 2n+b, a, ea, ce, at) : {eb == ea : List<&2, A.Row()>}}
      step.keep(d0, ds, v, rest, p, q, y, pages, max, s, fs, ih, af, h, Inr{(a, (i, (k, (a, (i, (uv, (uv, (z, ({==}, ({==}, (arr, (b, (t, (m, (eb, (us, (Equal.sym(Nat, c, a, ce), (has, (%Equal.sym(List<&2, A.Row()>, eb, ea, ee) : Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), i), A.Els.len(_)), Sp.And({Nt.Flat.is_at(k, i) == True{} : Bool}, {z == A.Els.tree(t, k, i, _) : Sp.Tree})); (le, (is_at, ez)))))))))))))))))))))},
        +x => r => heal.newest(s, p, 2n+q, y, a, i, k, uv, t, b, c, Nt.State.flat(s), x, fs, found, lt, hy, fx, heaps.word(v, rest, q, y, pages, max, ds, s, h), {==}, rd, yes, r))
    case _ Inr{+no}:
      +f = Nt.State.flat(s)
      +mf = {heaps.flat(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s, h) : Sp.And({Sp.State.max(s) == max : Nat}, A.Flat.is(f, ds, max))}
      +flat = {L.snd({Sp.State.max(s) == max : Nat}, A.Flat.is(f, ds, max), mf) : A.Flat.is(f, ds, max)}
      +sees = {(b, (A.Blk{t, m, eb, us}, (has, ({==}, at)))) : A.Dir.sees(ds, a, t, ea)}
      +fi = {Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Av.flat.dir(f, ds, max, flat), sees) : Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea))}
      step.old(d0, ds, a, i, k, uv, z, t, b, A.Olds.top(us, 2n+b), rest, p, q, y, pages, max, s, fs, found, ih, af, arr, fines, h, room, rd, no,
        (%Equal.sym(Sp.Tree, z, A.Els.tree(t, k, i, ea), ez) : Ad2.Bears(ds, max, s, Ac.Copy.run(p, Nt.Wd.arr{a, i, k, uv}, 0n, Nt.Wd.none{}, A.Sh.wd(t, b), s, fs), k, _);
         Ac.copy.born(p, a, i, k, uv, 0n, Nt.Wd.none{}, None{}, t, b, A.Blk{t, m, eb, us}, ds, ea, max, s, f, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.heal()}) == Some{Rt.Fun.tidy.heal()} : Maybe<&2, Nt.Fun>}, Ac.Copy.found(fs), found), hm, {==}, L.fst({Sp.State.max(s) == max : Nat}, A.Flat.is(f, ds, max), mf), flat,
           (deep.of(k, i, Afh.fits.of(f, ds, max, a, t, ea, i, k, flat, sees, le, is_at)), (Unit{}, (le, fi))), (has, ({==}, at)), steps, {==})))

def step.arr(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +a: Nat, +i: Nat, +k: Nat, +uv: Bool, +z: Sp.Tree, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Heal.found(fs), ih: Heal.less(d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +arr: A.Arr(d0, a, i, k, z), +fines: Fines(d0, rest),
  +h: Heaps(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s), +room: Room(q, y, pages, s), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), p), g: A.Arr(ds, a, i, k, z)) -> Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(1n+p, 2n+q, y, s, fs)):
  match g:
    case Tuple{+t, Tuple{+ea, Tuple{Tuple{+b, Tuple{A.Blk{+u, +m, +eb, +us}, Tuple{+has, Tuple{+sh, at0}}}}, Tuple{+le, Tuple{+is_at, ez0}}}}}:
      +ez = {ez0 : {z == A.Els.tree(t, k, i, ea) : Sp.Tree}}
      +at = {at0 : {A.Vers.at(us, eb, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}}
      +has2 = {(%sh : A.Dir.has(ds, b, A.Blk{_, m, eb, us}); has) : A.Dir.has(ds, b, A.Blk{t, m, eb, us})}
      +flat = {L.snd({Sp.State.max(s) == max : Nat}, A.Flat.is(Nt.State.flat(s), ds, max), heaps.flat(Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, pages, max, ds, s, h)) : A.Flat.is(Nt.State.flat(s), ds, max)}
      step.new(d0, ds, a, i, k, uv, z, t, ea, b, m, eb, us, rest, p, q, y, pages, max, s, fs, found, ih, af, arr, fines, h, room, read.of(ds, max, Nt.State.flat(s), a, t, ea, b, m, eb, us, hm, flat, has2, at), hm, has2, at, le, is_at, ez, steps, Ae.known(Nat.is_eq(A.Olds.top(us, 2n+b), a)))
    case Tuple{+t, Tuple{+ea, Tuple{Tuple{+b, Tuple{A.Gap{+n}, Tuple{_, Tuple{_, at}}}}, _}}}:
      K.none.some(List<&2, A.Row()>, Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(1n+p, 2n+q, y, s, fs)), ea, at)
    case Tuple{+t, Tuple{+ea, Tuple{Tuple{+b, Tuple{A.Log{+n, +es}, Tuple{_, Tuple{_, at}}}}, _}}}:
      K.none.some(List<&2, A.Row()>, Healed(d0, ds, Con{Nt.Wd.arr{a, i, k, uv}, rest}, q, y, max, s, Heal.run(1n+p, 2n+q, y, s, fs)), ea, at)

def step.word(+d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +v: Nt.Wd, +rest: List<&2, Nt.Wd>, +p: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Heal.found(fs), ih: Heal.less(d0, rest, p, q, y, pages, max, fs), +af: A.Dir.after(d0, ds), +fines: Fines(d0, rest),
  +h: Heaps(Con{v, rest}, q, y, pages, max, ds, s), +room: Room(q, y, pages, s), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +steps: Sp.Le(Ac.Steps(max), p), g: Fine(d0, v)) -> Healed(d0, ds, Con{v, rest}, q, y, max, s, Heal.run(1n+p, 2n+q, y, s, fs)):
  match room g:
    case Tuple{+lt, Tuple{+hy, Tuple{+hy2, +fx}}} Inl{+no}:
      step.keep(d0, ds, v, rest, p, q, y, pages, max, s, fs, ih, af, h, Inl{(no, {==})}, +x => r => heal.skip(s, p, 2n+q, y, v, x, fs, found, lt, hy, fx, heaps.word(v, rest, q, y, pages, max, ds, s, h), no, r))
    case _ Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{+uv, Tuple{+z, Tuple{+ev, +arr}}}}}}}:
      +w = {Nt.Wd.arr{a, i, k, uv} : Nt.Wd}
      +e = Equal.sym(Nt.Wd, v, w, ev)
      %e : Healed(d0, ds, Con{_, rest}, q, y, max, s, Heal.run(1n+p, 2n+q, y, s, fs))
      step.arr(d0, ds, a, i, k, uv, z, rest, p, q, y, pages, max, s, fs, found, ih, af, arr, fines, (%ev : Heaps(Con{_, rest}, q, y, pages, max, ds, s); h), room, hm, steps, arr.after(d0, ds, a, i, k, z, af, arr))

# LAW: Rt.tidy.heal keeps what the words vs stand for. After it each array of vs is a newest version,
# or there was no memory for that
def heal.run(vs: List<&2, Nt.Wd>, +d0: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +j: Nat, +q: Nat, +y: Nat, +pages: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Heal.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +steps: Sp.Le(Ac.Steps(max), j),
  +af: A.Dir.after(d0, ds), +fines: Fines(d0, vs), +h: Heaps(vs, q, y, pages, max, ds, s)) -> Healed(d0, ds, vs, q, y, max, s, Heal.run(Nat.add(M.len(vs), 1n+j), 2n+q, y, s, fs)):
  match vs fines h:
    case Nil{} _ Tuple{_, Tuple{ey, Tuple{_, Tuple{_, is0}}}}:
      (s, (ds, (Nil{}, ((Ah.shift.of(q, y, s, s, As.moves.refl(s)), (is0, Ad.stay.refl(ds))), ({==}, Inl{(heal.end(s, j, 2n+q, y, fs, found, ey), (Unit{}, Inl{{==}}))})))))
    case Con{+v, +rest} Tuple{+fv, +more} +h0:
      +p = Nat.add(M.len(rest), 1n+j)
      step.word(d0, ds, v, rest, p, q, y, pages, max, s, fs, found, +s1 => +d1 => +a1 => +h1 => heal.run(rest, d0, d1, j, 1n+q, y, pages, max, s1, fs, found, hm, cy, hy, steps, a1, more, h1), af, more, h0, room.of(v, rest, q, y, pages, max, ds, s, cy, hy, h0), hm,
        L.lin([Ac.Steps(max), j, M.len(rest)], L.V{0n}, L.P{L.V{2n}, L.P{L.C{1n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (steps, Unit{}), {==}), fv)
