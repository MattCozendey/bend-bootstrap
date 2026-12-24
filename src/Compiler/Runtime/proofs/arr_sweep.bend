# arrays: Rt.tidy.sweep, which frees the arrays that no word has
# ================================================================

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
import ./gc_steps.bend as Ss
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_state.bend as As
import ./arr_seal.bend as Ase
import ./arr_push.bend as Au
import ./arr_set.bend as Ast
import ./arr_fill.bend as Af
import ./arr_get.bend as Ag
import ./arr_gap.bend as Agp
import ./arr_marks.bend as Mk
import ./arr_live.bend as Li

# What stays
# ----------

import ./arr_room.bend as Ar
import ./arr_walk.bend as Wa

# The directory from its first block on
# -------------------------------------

def Ups(ds: List<&2, A.Blk>, acc: List<&2, A.Blk>) -> List<&2, A.Blk>:
  match ds:
    case Nil{}:
      acc
    case Con{x, rest}:
      Ups(rest, Con{x, acc})

def ups.in(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, in: A.Dir.in(ds, ws), h: Wa.Up.in(acc, ws, A.Dir.end(ds))) -> Wa.Up.in(Ups(ds, acc), ws, 8n):
  match ds in:
    case Nil{} _:
      h
    case Con{+x, +rest} Tuple{a, more}:
      ups.in(rest, Con{x, acc}, ws, more, (a, h))

def ups.end(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>) -> {Wa.Up.end(Ups(ds, acc), 8n) == Wa.Up.end(acc, A.Dir.end(ds)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      ups.end(rest, Con{x, acc})

def ups.len(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>) -> {Wa.Up.len(Ups(ds, acc)) == Nat.add(Wa.Up.len(ds), Wa.Up.len(acc)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +n = Wa.Up.len(rest)
      +a = Wa.Up.len(acc)
      Equal.trans(Nat, Wa.Up.len(Ups(rest, Con{x, acc})), Nat.add(n, 1n+a), 1n+Nat.add(n, a), ups.len(rest, Con{x, acc}), L.ring([n, a], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}))

def kept.up(+x: A.Blk, +rest: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, h: Sp.And(Wa.Keep(rest, es, ws, e), Wa.Up.kept(Con{x, acc}, A.Dir.end(rest), es, ws, e))) -> Sp.And(Wa.Keep(Con{x, rest}, es, ws, e), Wa.Up.kept(acc, A.Dir.end(Con{x, rest}), es, ws, e)):
  (k, (a, more)) = h
  ((a, k), more)

def ups.kept(ds: List<&2, A.Blk>, +acc: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, h: Wa.Up.kept(Ups(ds, acc), 8n, es, ws, e)) -> Sp.And(Wa.Keep(ds, es, ws, e), Wa.Up.kept(acc, A.Dir.end(ds), es, ws, e)):
  match ds:
    case Nil{}:
      (Unit{}, h)
    case Con{+x, +rest}:
      kept.up(x, rest, acc, es, ws, e, ups.kept(rest, Con{x, acc}, es, ws, e, h))

# What a sweep saves
# ------------------

# the word v has no array from b to c
def Word.off(+v: Nt.Wd, +b: Nat, +c: Nat) -> Data:
  Sp.Alt(Mk.No.arr(v), Hp.Ex(Nat, a => Hp.Ex(Nat, i => Hp.Ex(Nat, k => Sp.And({v == Nt.Wd.arr{a, i, k} : Nt.Wd}, Sp.Alt(Sp.Le(1n+a, b), Sp.Le(c, a)))))))

def Words.off(vs: List<&2, Nt.Wd>, +b: Nat, +c: Nat) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Sp.And(Word.off(v, b, c), Words.off(rest, b, c))

# es has each block of ds that a word of vs has
def Saved(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      +b = A.Dir.end(rest)
      Sp.And(Sp.Alt(Words.off(vs, b, Nat.add(A.Blk.size(x), b)), A.Dir.has(es, b, x)), Saved(rest, es, vs))

def zeros.get(n: Nat, +i: Nat, +ws: List<&2, Nt.Wd>, +x: Nat, h: Li.Zeros(n, ws, x), +lo: Sp.Le(x, i), +hi: Sp.Le(1n+i, Nat.add(n, x)), o: Sp.Alt(Sp.Le(i, x), Sp.Le(1n+x, i))) -> A.Is(ws, i, Nt.Wd.num{0n}):
  match n h o:
    case 0n _ _:
      K.ff(A.Is(ws, i, Nt.Wd.num{0n}), L.lin([x, i], L.C{1n}, L.C{0n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (lo, (hi, Unit{})), {==}))
    case 1n+_ Tuple{z, _} Inl{le}:
      %L.le.anti(x, i, lo, le) : A.Is(ws, _, Nt.Wd.num{0n})
      z
    case 1n+(+p) Tuple{_, more} Inr{+lt}:
      zeros.get(p, i, ws, 1n+x, more, lt, L.lin([p, x, i], L.P{L.C{1n}, L.V{2n}}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, [L.F{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}}], (hi, Unit{}), {==}), M.le.or(i, 1n+x))

def Is.one(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{1n}:
      True{}
    case _:
      False{}

def zero.one(-w: Nt.Wd, h: {w == Nt.Wd.num{0n} : Nt.Wd}, g: {w == Nt.Wd.num{1n} : Nt.Wd}) -> Empty:
  +e = {Equal.trans(Nt.Wd, Nt.Wd.num{0n}, w, Nt.Wd.num{1n}, Equal.sym(Nt.Wd, w, Nt.Wd.num{0n}, h), g) : {Nt.Wd.num{0n} == Nt.Wd.num{1n} : Nt.Wd}}
  K.ff(Empty, Equal.cong(Nt.Wd, Bool, v => Is.one(v), Nt.Wd.num{0n}, Nt.Wd.num{1n}, e))

def top.in(+ga: Nat, +gb: Nat, +gl: Nat, +n: Nat, +e: Nat, +en: {Nat.add(gb, n) == gl : Nat}, +le: Sp.Le(ga, gl)) -> Sp.Le(1n+Nat.add(ga, e), Nat.add(1n+n, Nat.add(gb, e))):
  L.lin([ga, gb, gl, n, e], L.P{L.C{1n}, L.P{L.V{0n}, L.V{4n}}}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.V{1n}, L.V{4n}}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{1n}, L.V{3n}}}], (le, (L.eq.le(gl, Nat.add(gb, n), en), Unit{})), {==})

def arr.off(+a: Nat, +ws: List<&2, Nt.Wd>, +e: Nat, +b: Nat, +l: Nat, +n: Nat, +en: {Nat.add(Mk.Group(b), n) == Mk.Group(l) : Nat}, +le: Sp.Le(1n+l, e), +d: Li.Zeros(1n+n, ws, Nat.add(Mk.Group(b), e)), h: Sp.Alt(Sp.Le(e, a), A.Is(ws, Nat.add(Mk.Group(a), e), Nt.Wd.num{1n})), o1: Sp.Alt(Sp.Le(b, a), Sp.Le(1n+a, b)), o2: Sp.Alt(Sp.Le(1n+l, a), Sp.Le(1n+a, 1n+l))) -> Sp.Alt(Sp.Le(1n+a, b), Sp.Le(1n+l, a)):
  match h o1 o2:
    case _ Inr{lt} _:
      Inl{lt}
    case _ _ Inl{ge}:
      Inr{ge}
    case Inl{ea} _ _:
      Inr{K.le.trans(1n+l, e, a, le, ea)}
    case Inr{one} Inl{+ba} Inr{+al}:
      +ga = Mk.Group(a)
      +gb = Mk.Group(b)
      +gl = Mk.Group(l)
      +x = Nat.add(gb, e)
      +i = Nat.add(ga, e)
      Empty.absurd(Sp.Alt(Sp.Le(1n+a, b), Sp.Le(1n+l, a)), zero.one(A.At(ws, i), zeros.get(1n+n, i, ws, x, d, L.le.right(gb, ga, e, Mk.group.up(b, a, ba)), top.in(ga, gb, gl, n, e, en, Mk.group.up(a, l, al)), M.le.or(i, x)), one))

# a marked word is not in a block with no mark
def word.off(+v: Nt.Wd, +ws: List<&2, Nt.Wd>, +e: Nat, +b: Nat, +l: Nat, +n: Nat, +en: {Nat.add(Mk.Group(b), n) == Mk.Group(l) : Nat}, +le: Sp.Le(1n+l, e), +d: Li.Zeros(1n+n, ws, Nat.add(Mk.Group(b), e)), h: Mk.Word.noted(v, ws, e)) -> Word.off(v, b, 1n+l):
  match h:
    case Inl{no}:
      Inl{no}
    case Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{ev, o}}}}}:
      Inr{(a, (i, (k, (ev, arr.off(a, ws, e, b, l, n, en, le, d, o, M.le.or(b, a), M.le.or(1n+l, a))))))}

def words.off(vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +e: Nat, +b: Nat, +l: Nat, +n: Nat, +en: {Nat.add(Mk.Group(b), n) == Mk.Group(l) : Nat}, +le: Sp.Le(1n+l, e), +d: Li.Zeros(1n+n, ws, Nat.add(Mk.Group(b), e)), h: Mk.Words.noted(vs, ws, e)) -> Words.off(vs, b, 1n+l):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{a, more}:
      (word.off(v, ws, e, b, l, n, en, le, d, a), words.off(rest, ws, e, b, l, n, en, le, d, more))

def last.eq(c: Nat, +b: Nat, le: Sp.Le(1n+b, c)) -> {1n+Nat.sub(c, 1n) == c : Nat}:
  match c:
    case 0n:
      K.ff({1n+Nat.sub(0n, 1n) == 0n : Nat}, le)
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(p, 0n), p, K.sub.zero(p))

def dead.off(+x: A.Blk, +b: Nat, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +e: Nat, +ce: Sp.Le(Nat.add(A.Blk.size(x), b), e), +n: Mk.Words.noted(vs, ws, e), d: Wa.Dead(ws, e, b, x)) -> Words.off(vs, b, Nat.add(A.Blk.size(x), b)):
  +c = Nat.add(A.Blk.size(x), b)
  +l = Wa.Last(b, x)
  +lt = Wa.block.lt(x, b)
  +ec = {last.eq(c, b, lt) : {1n+l == c : Nat}}
  %ec : Words.off(vs, b, _)
  words.off(vs, ws, e, b, l, Wa.Span(b, x), K.le.sub(Mk.Group(b), Mk.Group(l), Mk.group.up(b, l, Wa.last.ge(b, c, lt))), (%Equal.sym(Nat, 1n+l, c, ec) : Sp.Le(_, e); ce), d, n)

# LAW: a walk after a scan of the words vs saves the blocks that vs has
def keep.saved(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +e: Nat, +le: Sp.Le(A.Dir.end(ds), e), +n: Mk.Words.noted(vs, ws, e), h: Wa.Keep(ds, es, ws, e)) -> Saved(ds, es, vs):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Inl{d}, more}:
      +b = A.Dir.end(rest)
      (Inl{dead.off(x, b, vs, ws, e, le, n, d)}, keep.saved(rest, es, vs, ws, e, K.le.trans(b, Nat.add(A.Blk.size(x), b), e, L.le.up(A.Blk.size(x), b), le), n, more))
    case Con{+x, +rest} Tuple{Inr{k}, more}:
      +b = A.Dir.end(rest)
      (Inr{k}, keep.saved(rest, es, vs, ws, e, K.le.trans(b, Nat.add(A.Blk.size(x), b), e, L.le.up(A.Blk.size(x), b), le), n, more))

def saved.all(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +sub: Wa.Sub(ds, es)) -> Saved(ds, es, vs):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Inr{Wa.sub.has(es, Con{x, rest}, A.Dir.end(rest), x, sub, Inl{({==}, {==})})}, saved.all(rest, es, vs, Wa.sub.down(es, x, rest, sub)))

# The code
# --------

def Sweep.found(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(y, z)} : Maybe<&2, Nt.Fun>}, Sp.And(Ar.High.found(fs), Sp.And(Mk.Clear.found(fs), Sp.And(Mk.Scan.found(fs), Wa.Walk.found(y, z, fs)))))

def Sweep.run(+q: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, [], s, fs)

# how many marks the directory of e words needs
def Need(+e: Nat) -> Nat:
  1n+Mk.Group(e)

def need.exp(+e: Nat, +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})), Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{Need(e)}} : Maybe<&2, Nt.Wd>}:
  +x = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})
  Ao.op.at(Nt.Op.add{}, Mk.Group.exp(x), Some{Nt.Wd.num{1n}}, Nt.Wd.num{Mk.Group(e)}, Nt.Wd.num{1n}, Some{Nt.Wd.num{Need(e)}}, Wa.group.at(x, e, fe, Ao.plus(0n, e, e, K.add.zero(e), fe)), {==}, Ao.add(Mk.Group(e), 1n, Need(e), {==}, fn))

def code.none(s: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, found: Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +i0: A.Is(ws, 0n, Nt.Wd.num{e}), +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool},
  +hi: {Ar.High.run(q, Need(e), Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) -> {Sweep.run(1n+q, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}:
  match s t:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +top = Nat.mul(pg, Nt.Page.words())
      +f0 = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +ne = Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})), Some{Nt.Wd.num{1n}})
      D.fun.run(Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, t0}, code, {==},
        (Nt.Wd.num{e}, (Ao.fetch(s0, f0, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, hf, {==}, K.le.trans(1n, 8n, top, {==}, t8), i0),
          (Nt.Wd.num{Ft.Words(z)}, (Mk.At(s0, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, f0, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, top, {==}, t8)),
            ([Nt.Wd.num{Need(e)}], (Nt.Wd.none{}, (t0, (Ao.cons(ne, Nt.Wd.num{Need(e)}, Some{Nil{}}, Nil{}, need.exp(e, fe, fn), {==}), (hi, Inl{({==}, (Nt.Wd.num{0n}, ({==}, {==})))}))))))))))))

# the state t after the marks have a place, when f is its memory
def Placed(+t: Nt.State, +f: Nt.Wd) -> Nt.State:
  Agp.Named.s(t, f, 0n, 0n)

def code.goes(s: Nt.State, t: Nt.State, u: Nt.State, v: Nt.State, +y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +tp: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +f: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, found: Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +i0: A.Is(ws, 0n, Nt.Wd.num{e}), +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool},
  +hi: {Ar.High.run(q, Need(e), Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), fs) == Nt.Res.ret{Nt.Wd.num{e}, t} : Nt.Res}, +ht: {Nt.State.flat(t) == f : Nt.Wd}, +in4: Sp.Le(4n, A.Flat.end(f)), +fa: {Nt.Nat.fits(Nat.add(Need(e), e)) == True{} : Bool},
  +cl: {Mk.Clear.run(q, e, Nat.add(Need(e), e), Placed(t, f), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, +tt: Wa.Top.is(u, tp), +sc: {Mk.Scan.run(q, Rt.Layout.old(y), tp, e, u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res},
  h: {Wa.Walk.run(q, 8n, 8n, e, 0n, 0n, v, fs) == o : Nt.Res}) -> {Sweep.run(1n+q, s, fs) == o : Nt.Res}:
  match s t u v:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1} Nt.State{+m2, +gs2, +pages2, +max2, +oks2} Nt.State{+m3, +gs3, +pages3, +max3, +oks3}:
      (code, _) = found
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +t0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +u0 = {Nt.State{m2, gs2, pages2, max2, oks2} : Nt.State}
      +v0 = {Nt.State{m3, gs3, pages3, max3, oks3} : Nt.State}
      +top = Nat.mul(pg, Nt.Page.words())
      +f0 = {Nt.Wd.flat{ws, pg} : Nt.Wd}
      +we = {Nt.Wd.adr{e} : Nt.Wd}
      +g = Ao.Wrote(f, 2n, Nt.Wd.num{0n})
      +t1 = Ao.With(t0, g)
      +ae = {Ao.plus(0n, e, e, K.add.zero(e), fe) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e}) == Some{we} : Maybe<&2, Nt.Wd>}}
      +xe = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{e})
      +ne = Nt.Exp.op.run(Nt.Op.add{}, Mk.Group.exp(xe), Some{Nt.Wd.num{1n}})
      +en = need.exp(e, fe, fn)
      +c = Nat.add(Need(e), e)
      +old = {Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}
      D.fun.run(Rt.Fun.tidy.sweep(y, z), q, [], s0, fs, o, code, {==},
        (Nt.Wd.num{e}, (Ao.fetch(s0, f0, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, hf, {==}, K.le.trans(1n, 8n, top, {==}, t8), i0),
          (Nt.Wd.num{Ft.Words(z)}, (Mk.At(s0, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), (Ao.mul(Nt.Page.words(), z, fz), (Ao.store(s0, f0, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{Ft.Words(z)}, hf, {==}, K.le.trans(5n, 8n, top, {==}, t8)),
            ([Nt.Wd.num{Need(e)}], (Nt.Wd.num{e}, (t0, (Ao.cons(ne, Nt.Wd.num{Need(e)}, Some{Nil{}}, Nil{}, en, {==}), (hi, Inr{({==},
              (Nt.Wd.num{0n}, (t1, ({==}, (Ao.store(t0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{0n}, ht, {==}, K.le.trans(3n, 4n, A.Flat.end(f), {==}, in4)),
                (Nt.Wd.num{0n}, (Placed(t0, f), ({==}, (Ao.store(t1, g, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{0n}, Ao.flat.with(t0, g), {==}, in4),
                  ([we, Nt.Wd.adr{c}], (Nt.Wd.num{0n}, (u0, (Ao.cons(xe, we, Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, xe, ne), Some{Nil{}}), [Nt.Wd.adr{c}], ae,
                      Ao.cons(Nt.Exp.op.run(Nt.Op.plus{}, xe, ne), Nt.Wd.adr{c}, Some{Nil{}}, Nil{}, Ao.op.at(Nt.Op.plus{}, xe, ne, we, Nt.Wd.num{Need(e)}, Some{Nt.Wd.adr{c}}, ae, en, Ao.plus(e, Need(e), c, {==}, fa)), {==})), (cl,
                    ([old, Nt.Wd.adr{tp}, we], (Nt.Wd.num{0n}, (v0, (Ao.cons(Some{old}, old, Nt.Wds.cons(Nt.Wds.get(gs2, 4n), Nt.Wds.cons(xe, Some{Nil{}})), [Nt.Wd.adr{tp}, we], {==},
                        Ao.cons(Nt.Wds.get(gs2, 4n), Nt.Wd.adr{tp}, Nt.Wds.cons(xe, Some{Nil{}}), [we], tt, Ao.cons(xe, we, Some{Nil{}}, Nil{}, ae, {==}))), (sc,
                      ([Nt.Wd.adr{8n}, Nt.Wd.adr{8n}, we, Nt.Wd.num{0n}, Nt.Wd.num{0n}],
                        (Ao.cons(Some{Nt.Wd.adr{8n}}, Nt.Wd.adr{8n}, Nt.Wds.cons(Some{Nt.Wd.adr{8n}}, Nt.Wds.cons(xe, Some{[Nt.Wd.num{0n}, Nt.Wd.num{0n}]})), [Nt.Wd.adr{8n}, we, Nt.Wd.num{0n}, Nt.Wd.num{0n}], {==},
                          Ao.cons(Some{Nt.Wd.adr{8n}}, Nt.Wd.adr{8n}, Nt.Wds.cons(xe, Some{[Nt.Wd.num{0n}, Nt.Wd.num{0n}]}), [we, Nt.Wd.num{0n}, Nt.Wd.num{0n}], {==}, Ao.cons(xe, we, Some{[Nt.Wd.num{0n}, Nt.Wd.num{0n}]}, [Nt.Wd.num{0n}, Nt.Wd.num{0n}], ae, {==}))), h)))))))))))))))))))))}))))))))))))

# What moves keep
# ---------------

def top.moves(s: Nt.State, t: Nt.State, +tp: Nat, mv: As.Moves(s, t), h: Wa.Top.is(s, tp)) -> Wa.Top.is(t, tp):
  match s t mv:
    case Nt.State{_, +gs, _, _, _} Nt.State{_, +hs, _, _, _} Tuple{_, Tuple{e, _}}:
      %Equal.sym(List<&2, Nt.Wd>, hs, gs, e) : {Nt.Wds.get(_, Nt.Reg.top()) == Some{Nt.Wd.adr{tp}} : Maybe<&2, Nt.Wd>}
      h

def only.words(+k: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +x: Nat, +two: Sp.Le(2n, x), h: As.Only(m, n)) -> {Hp.Mem.words(k, n, x) == Hp.Mem.words(k, m, x) : List<&2, Nt.Wd>}:
  match h:
    case Inl{e}:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, l => Hp.Mem.words(k, l, x), n, m, e)
    case Inr{Tuple{+f, e}}:
      %Equal.sym(List<&2, Nt.Wd>, n, Nt.Wds.set(m, Nt.Flat.at(), f), e) : {Hp.Mem.words(k, _, x) == Hp.Mem.words(k, m, x) : List<&2, Nt.Wd>}
      M.words.high(k, m, 1n, f, x, two)

def scans.moves(+vs: List<&2, Nt.Wd>, +x: Nat, +y: Nat, s: Nt.State, t: Nt.State, +pages: Nat, mv: As.Moves(s, t), h: Mk.Scans(vs, x, y, s, pages)) -> Mk.Scans(vs, x, y, t, pages):
  match s t mv h:
    case Nt.State{+m, _, +p, _, _} Nt.State{+n, _, +p2, _, _} Tuple{o, Tuple{_, Tuple{ep, _}}} Tuple{same, Tuple{ok, Tuple{e, Tuple{+two, pe}}}}:
      +k = M.len(vs)
      (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, n, x), Hp.Mem.words(k, m, x), vs, only.words(k, m, n, x, two, o), same), (ok, (e, (two, Equal.trans(Nat, p2, p, pages, ep, pe)))))

def low.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Wa.Low(Nt.Flat.ws(f), Nt.Flat.pages(f), max):
  (_, ((_, (_, (_, (n5, _)))), (w1, (_, (one, most))))) = h
  (w1, (n5, (one, most)))

def dir.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (in, _) = h
  in

# The parts with enough steps
# ---------------------------

def fuel(+n: Nat, +q: Nat, +le: Sp.Le(1n+n, q)) -> {Nat.add(n, 1n+Nat.sub(q, 1n+n)) == q : Nat}:
  +j = Nat.sub(q, 1n+n)
  Equal.trans(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), q, L.ring([n, j], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), K.le.sub(1n+n, q, le))

def clear.at(+n: Nat, +q: Nat, +j: Nat, +ej: {Nat.add(n, 1n+j) == q : Nat}, +x: Nat, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Mk.Clear.found(fs), +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +hi: Sp.Le(Nat.add(n, x), Nat.mul(pg, Nt.Page.words()))) ->
  Mk.Cleared(n, x, ws, pg, s, Mk.Clear.run(q, x, Nat.add(n, x), s, fs)):
  %ej : Mk.Cleared(n, x, ws, pg, s, Mk.Clear.run(_, x, Nat.add(n, x), s, fs))
  Mk.clear.run(n, j, x, Nat.add(n, x), s, ws, pg, fs, found, hf, c, {==}, hi)

def scan.at(+vs: List<&2, Nt.Wd>, +q: Nat, +j: Nat, +ej: {Nat.add(M.len(vs), 1n+j) == q : Nat}, +x: Nat, +y: Nat, +e: Nat, +pg: Nat, +pages: Nat, +fs: List<&2, Nt.Fun>, +found: Mk.Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())),
  +hy: Sp.Le(y, Nat.mul(pages, Nt.Page.words())), +hi: Sp.Le(Nat.add(Need(e), e), Nat.mul(pg, Nt.Page.words())), +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +h: Mk.Scans(vs, x, y, s, pages)) ->
  Mk.Scanned(vs, e, Need(e), ws, pg, s, Mk.Scan.run(q, x, y, e, s, fs)):
  %ej : Mk.Scanned(vs, e, Need(e), ws, pg, s, Mk.Scan.run(_, x, y, e, s, fs))
  Mk.scan.run(vs, j, x, y, e, Need(e), pg, pages, fs, found, c, cy, hy, K.le.refl(Need(e)), hi, s, ws, hf, h)

def walk.at(+xs: List<&2, A.Blk>, +q: Nat, +j: Nat, +ej: {Nat.add(Wa.Up.len(xs), 1n+j) == q : Nat}, +y: Rt.Layout, +z: Nat, +e: Nat, +pg: Nat, +max: Nat, +tp: Nat, +fs: List<&2, Nt.Fun>, +found: Wa.Walk.found(y, z, fs), +cap: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +ue: {Wa.Up.end(xs, 8n) == e : Nat}, +hj: Sp.Le(1n+Mk.Group(e), j), +fy: Sp.Le(Nat.add(Need(e), e), Nat.mul(pg, Nt.Page.words())),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +s: Nt.State, +ws: List<&2, Nt.Wd>, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +tt: Wa.Top.is(s, tp), +st: Wa.Stand(xs, 8n, 8n, e, 0n, 0n, Nil{}, ws, pg, max)) ->
  Wa.Swept(xs, 8n, Nil{}, ws, max, e, s, Wa.Walk.run(q, 8n, 8n, e, 0n, 0n, s, fs)):
  %ej : Wa.Swept(xs, 8n, Nil{}, ws, max, e, s, Wa.Walk.run(_, 8n, 8n, e, 0n, 0n, s, fs))
  Wa.walk.run(xs, y, z, j, 8n, e, pg, max, tp, fs, found, cap, {==}, ue, hj, fy, fz, ot, ft, s, ws, Nil{}, 8n, 0n, 0n, hf, tt, st)

# The sweep
# ---------

# the sweep of the words vs, from the old space to tp, can run in the state s, whose arrays are ds
def Sure(+y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat) -> Data:
  Sp.And(Sp.And({Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, Sp.And(A.Flat.is(Nt.Wd.flat{ws, pg}, ds, max), Sp.And({A.Dir.end(ds) == e : Nat}, Sp.And(A.Is(ws, 0n, Nt.Wd.num{e}), {Sp.State.max(s) == max : Nat})))),
    Sp.And(Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And(Sp.Le(pages, U32.to_nat(Sp.Pages.most())), Sp.And(Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), Sp.And(Wa.Top.is(s, tp), Mk.Scans(vs, Rt.Layout.old(y), tp, s, pages))))),
      Sp.And({Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, Sp.And(Sp.Le(1n+max, q), Sp.And(Sp.Le(1n+M.len(vs), q), Sp.Le(4n+Nat.add(e, e), q))))))

# a sweep saves the blocks that vs has
def Tidied(+ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +max: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, es => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), es, max), Saved(ds, es, vs))))))

# After Rt.array.high there is a place for the marks at e. The words of arrays are ws there, and
# the walk starts in the state v, with the marks
def Marked(+y: Rt.Layout, +q: Nat, +e: Nat, +tp: Nat, +vs: List<&2, Nt.Wd>, +t2: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(List<&2, Am.Put>, ps => Hp.Ex(Nt.State, u => Hp.Ex(Nt.State, v => Sp.And({Mk.Clear.run(q, e, Nat.add(Need(e), e), t2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, Sp.And({Mk.Scan.run(q, Rt.Layout.old(y), tp, e, u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res},
    Sp.And(As.Moves(t2, u), Sp.And(As.Moves(t2, v), Sp.And({Nt.State.flat(v) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd}, Sp.And(Am.Out(ps, 0n, e), Sp.And(Mk.Bits(Need(e), Am.Puts(ps, ws), e), Mk.Words.noted(vs, Am.Puts(ps, ws), e)))))))))))

def out.app(xs: List<&2, Am.Put>, +ys: List<&2, Am.Put>, +lo: Nat, +hi: Nat, h: Am.Out(xs, lo, hi), g: Am.Out(ys, lo, hi)) -> Am.Out(Ast.Ps.app(xs, ys), lo, hi):
  match xs h:
    case Nil{} _:
      g
    case Con{Am.Put{_, _}, +rest} Tuple{a, more}:
      (a, out.app(rest, ys, lo, hi, more, g))

def marked.scan(+y: Rt.Layout, +q: Nat, +e: Nat, +tp: Nat, +vs: List<&2, Nt.Wd>, +t2: Nt.State, +u: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +ps: List<&2, Am.Put>, +fs: List<&2, Nt.Fun>, +cl: {Mk.Clear.run(q, e, Nat.add(Need(e), e), t2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, +mv: As.Moves(t2, u), +out: Am.Out(ps, 0n, e), +bits: Mk.Bits(Need(e), Am.Puts(ps, ws), e),
  h: Mk.Scanned(vs, e, Need(e), Am.Puts(ps, ws), pg, u, Mk.Scan.run(q, Rt.Layout.old(y), tp, e, u, fs))) -> Marked(y, q, e, tp, vs, t2, ws, pg, fs):
  (+qs, (+v, ((er, (m2, fl)), (+ones, noted)))) = h
  +w1 = Am.Puts(ps, ws)
  +eq = {Equal.sym(List<&2, Nt.Wd>, Am.Puts(Ast.Ps.app(ps, qs), ws), Am.Puts(qs, w1), Ast.puts.app(ps, qs, ws)) : {Am.Puts(qs, w1) == Am.Puts(Ast.Ps.app(ps, qs), ws) : List<&2, Nt.Wd>}}
  (Ast.Ps.app(ps, qs), (u, (v, (cl, (er, (mv, (As.moves.trans(t2, u, v, mv, m2), ((%eq : {Nt.State.flat(v) == Nt.Wd.flat{_, pg} : Nt.Wd}; fl), (out.app(ps, qs, 0n, e, out, Mk.ones.out(qs, e, Nat.add(Need(e), e), ones)),
    ((%eq : Mk.Bits(Need(e), _, e); Mk.ones.bits(qs, Need(e), w1, e, e, Nat.add(Need(e), e), ones, bits)), (%eq : Mk.Words.noted(vs, _, e); noted)))))))))))

def marked.clear(+y: Rt.Layout, +q: Nat, +e: Nat, +tp: Nat, +pages: Nat, +vs: List<&2, Nt.Wd>, +t2: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Mk.Scan.found(fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +cy: Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words())), +hy: Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), +hi: Sp.Le(Nat.add(Need(e), e), Nat.mul(pg, Nt.Page.words())), +hq: Sp.Le(1n+M.len(vs), q),
  +sc: Mk.Scans(vs, Rt.Layout.old(y), tp, t2, pages), h: Mk.Cleared(Need(e), e, ws, pg, t2, Mk.Clear.run(q, e, Nat.add(Need(e), e), t2, fs))) -> Marked(y, q, e, tp, vs, t2, ws, pg, fs):
  (+ps, (+u, ((er, (+mv, fl)), (out, bits)))) = h
  marked.scan(y, q, e, tp, vs, t2, u, ws, pg, ps, fs, er, mv, out, bits, scan.at(vs, q, Nat.sub(q, 1n+M.len(vs)), fuel(M.len(vs), q, hq), Rt.Layout.old(y), tp, e, pg, pages, fs, found, c, cy, hy, hi, u, Am.Puts(ps, ws), fl, scans.moves(vs, Rt.Layout.old(y), tp, t2, u, pages, mv, sc)))

def keep.fst(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +e: Nat, h: Sp.And(Wa.Keep(ds, es, ws, e), Wa.Up.kept(Nil{}, A.Dir.end(ds), es, ws, e))) -> Wa.Keep(ds, es, ws, e):
  (k, _) = h
  k

def swept.tidied(+ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +max: Nat, +e: Nat, +s: Nt.State, +v: Nt.State, +ws: List<&2, Nt.Wd>, +r: Nt.Res, +o: Nt.Res, +ee: {A.Dir.end(ds) == e : Nat}, +noted: Mk.Words.noted(vs, ws, e), mv: As.Moves(s, v), up: @+w: Nt.Res -> {r == w : Nt.Res} -> {o == w : Nt.Res}, h: Wa.Swept(Ups(ds, Nil{}), 8n, Nil{}, ws, max, e, v, r)) -> Tidied(ds, vs, max, s, o):
  (+t, (+es, (er, (m2, (is0, (_, kept)))))) = h
  (t, (es, (up(Nt.Res.ret{Nt.Wd.num{0n}, t}, er), (As.moves.trans(s, v, t, mv, m2), (is0, keep.saved(ds, es, vs, ws, e, L.le.eq(A.Dir.end(ds), e, ee), noted, keep.fst(ds, es, ws, e, ups.kept(ds, Nil{}, es, ws, e, kept))))))))

# the memory of arrays, with the words 2 and 3 empty
def Ws3(+f: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Flat.sets(Nt.Flat.sets(Nt.Flat.ws(f), 2n, Nt.Wd.num{0n}), 3n, Nt.Wd.num{0n})

def two.empty(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +h: A.Flat.is(f, ds, max)) -> A.Flat.is(Nt.Wd.flat{Ws3(f), Nt.Flat.pages(f)}, ds, max):
  Agp.named.is(f, ds, max, 0n, 0n, Inl{(Agp.named.two(Nt.Flat.ws(f), 0n, 0n), Am.sets.same(Nt.Flat.sets(Nt.Flat.ws(f), 2n, Nt.Wd.num{0n}), 3n, Nt.Wd.num{0n}))}, h)

def stand.of(+ds: List<&2, A.Blk>, +e: Nat, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +ee: {A.Dir.end(ds) == e : Nat}, +in: A.Dir.in(ds, ws), +low: Wa.Low(ws, pg, max), +out: Am.Out(ps, 0n, e), bits: Mk.Bits(Need(e), Am.Puts(ps, ws), e)) -> Wa.Stand(Ups(ds, Nil{}), 8n, 8n, e, 0n, 0n, Nil{}, Am.Puts(ps, ws), pg, max):
  +le = {L.le.eq(A.Dir.end(ds), e, ee) : Sp.Le(A.Dir.end(ds), e)}
  +e8 = {K.le.trans(8n, A.Dir.end(ds), e, Am.end.low(ds), le) : Sp.Le(8n, e)}
  ((Unit{}, ({==}, Inl{{==}})), ((Inl{{==}}, K.le.of_zero(Nat.mul(pg, Nt.Page.words()))),
    (ups.in(ds, Nil{}, Am.Puts(ps, ws), Am.dir.out(ds, ps, ws, Am.out.less(ps, 0n, e, 8n, A.Dir.end(ds), {==}, le, out), in), Unit{}), (bits,
      Wa.low.out(ps, ws, pg, max, Am.out.less(ps, 0n, e, 1n, 2n, {==}, K.le.trans(2n, 8n, e, {==}, e8), out), Am.out.less(ps, 0n, e, 5n, 6n, {==}, K.le.trans(6n, 8n, e, {==}, e8), out), low)))))

# twice as many words as blocks
def len.end(ds: List<&2, A.Blk>) -> Sp.Le(Nat.add(Wa.Up.len(ds), Wa.Up.len(ds)), A.Dir.end(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +n = Wa.Up.len(rest)
      L.lin([n, A.Dir.end(rest), A.Blk.size(x)], L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.C{2n}, L.V{2n}}], (len.end(rest), (Agp.size.two(x), Unit{})), {==})

def group.le(+e: Nat) -> Sp.Le(Mk.Group(e), e):
  +a1 = Nt.Nat.half(e)
  +a2 = Nt.Nat.half(a1)
  +a3 = Nt.Nat.half(a2)
  +a4 = Nt.Nat.half(a3)
  +a5 = Nt.Nat.half(a4)
  +a6 = Nt.Nat.half(a5)
  K.le.trans(a6, a5, e, Mk.half.le(a5), K.le.trans(a5, a4, e, Mk.half.le(a4), K.le.trans(a4, a3, e, Mk.half.le(a3), K.le.trans(a3, a2, e, Mk.half.le(a2), K.le.trans(a2, a1, e, Mk.half.le(a1), Mk.half.le(e))))))

# the steps of the walk: n blocks, and then as many as the marks g of one block
def walk.steps(+n: Nat, +m: Nat, +g: Nat, +e: Nat, +q: Nat, +j: Nat, +ej: {Nat.add(n, 1n+j) == q : Nat}, +em: {n == m : Nat}, +hm: Sp.Le(Nat.add(m, m), e), +hg: Sp.Le(g, e), +hq: Sp.Le(4n+Nat.add(e, e), q)) -> Sp.Le(1n+g, j):
  %Equal.sym(Nat, n, m, em) : Sp.Le(1n+g, j)
  L.lin([n, m, g, e, q, j], L.P{L.C{1n}, L.V{2n}}, L.V{5n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.P{L.C{4n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}, L.F{L.V{4n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{5n}}}}],
    (L.le.eq(n, m, em), (hm, (hg, (hq, (L.eq.le(q, Nat.add(n, 1n+j), ej), Unit{}))))), {==})

# the walk, from the state v with the marks on
def sweep.walk(+y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +tp: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +ps: List<&2, Am.Put>, +v: Nt.State, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Wa.Walk.found(y, z, fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words())), +ee: {A.Dir.end(ds) == e : Nat},
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +room: Sp.Le(Nat.add(Need(e), e), Nat.mul(pg, Nt.Page.words())), +hq: Sp.Le(4n+Nat.add(e, e), q), +mv: As.Moves(s, v), +hf: {Nt.State.flat(v) == Nt.Wd.flat{Am.Puts(ps, ws), pg} : Nt.Wd}, +tt: Wa.Top.is(v, tp), +in: A.Dir.in(ds, ws), +low: Wa.Low(ws, pg, max), +out: Am.Out(ps, 0n, e), +bits: Mk.Bits(Need(e), Am.Puts(ps, ws), e), +noted: Mk.Words.noted(vs, Am.Puts(ps, ws), e),
  up: @+w: Nt.Res -> {Wa.Walk.run(q, 8n, 8n, e, 0n, 0n, v, fs) == w : Nt.Res} -> {o == w : Nt.Res}) -> Tidied(ds, vs, max, s, o):
  +xs = Ups(ds, Nil{})
  +n = Wa.Up.len(xs)
  +m = Wa.Up.len(ds)
  +em = {Equal.trans(Nat, n, Nat.add(m, 0n), m, ups.len(ds, Nil{}), K.add.zero(m)) : {n == m : Nat}}
  +hm = {K.le.trans(Nat.add(m, m), A.Dir.end(ds), e, len.end(ds), L.le.eq(A.Dir.end(ds), e, ee)) : Sp.Le(Nat.add(m, m), e)}
  +nq = {(%Equal.sym(Nat, n, m, em) : Sp.Le(1n+_, q); L.lin([m, e, q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{4n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], (hm, (hq, Unit{})), {==})) : Sp.Le(1n+n, q)}
  +ej = fuel(n, q, nq)
  +ws5 = Am.Puts(ps, ws)
  swept.tidied(ds, vs, max, e, s, v, ws5, Wa.Walk.run(q, 8n, 8n, e, 0n, 0n, v, fs), o, ee, noted, mv, up,
    walk.at(xs, q, Nat.sub(q, 1n+n), ej, y, z, e, pg, max, tp, fs, found, c, Equal.trans(Nat, Wa.Up.end(xs, 8n), A.Dir.end(ds), e, ups.end(ds, Nil{}), ee), walk.steps(n, m, Mk.Group(e), e, q, Nat.sub(q, 1n+n), ej, em, hm, group.le(e), hq), room, fz, ot, ft, v, ws5, hf, tt, stand.of(ds, e, ps, ws, pg, max, ee, in, low, out, bits)))

def sweep.marked(+y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +tp: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +t: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), +fw: Wa.Walk.found(y, z, fs), +c: Ft.Cap(Sp.Pages.most(), Nat.mul(Nt.Flat.pages(f), Nt.Page.words())), +ee: {A.Dir.end(ds) == e : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +i0: A.Is(ws, 0n, Nt.Wd.num{e}),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +ft: {Nt.Nat.fits(tp) == True{} : Bool}, +room: Sp.Le(Nat.add(Need(e), e), Nat.mul(Nt.Flat.pages(f), Nt.Page.words())), +r4: Sp.Le(4n, Nat.mul(Nt.Flat.pages(f), Nt.Page.words())), +hq: Sp.Le(4n+Nat.add(e, e), q), +hi: {Ar.High.run(q, Need(e), Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), fs) == Nt.Res.ret{Nt.Wd.num{e}, t} : Nt.Res}, +ht: {Nt.State.flat(t) == f : Nt.Wd}, +mt: As.Moves(s, Placed(t, f)), +tt: Wa.Top.is(Placed(t, f), tp), +is3: A.Flat.is(Nt.Wd.flat{Ws3(f), Nt.Flat.pages(f)}, ds, max),
  h: Marked(y, q, e, tp, vs, Placed(t, f), Ws3(f), Nt.Flat.pages(f), fs)) -> Tidied(ds, vs, max, s, Sweep.run(1n+q, s, fs)):
  (+ps, (+u, (+v, (+cl, (+sc, (+mu, (+mv, (fl, (out, (bits, noted)))))))))) = h
  +t2 = Placed(t, f)
  +top = Nat.mul(Nt.Flat.pages(f), Nt.Page.words())
  +le = {K.le.trans(e, Nat.add(Need(e), e), top, L.le.up(Need(e), e), room) : Sp.Le(e, top)}
  sweep.walk(y, z, q, e, tp, max, ds, vs, s, Ws3(f), Nt.Flat.pages(f), ps, v, Sweep.run(1n+q, s, fs), fs, fw, c, ee, fz, ot, ft, room, hq, As.moves.trans(s, t2, v, mt, mv), fl, top.moves(t2, v, tp, mv, tt), dir.of(Nt.Wd.flat{Ws3(f), Nt.Flat.pages(f)}, ds, max, is3), low.of(Nt.Wd.flat{Ws3(f), Nt.Flat.pages(f)}, ds, max, is3), out, bits, noted,
    +w => r => code.goes(s, t, u, v, y, z, q, e, tp, ws, pg, f, w, fs, found, fz, hf, t8, i0, Ft.below(e, top, c, le), Ft.below(Need(e), top, c, K.le.trans(Need(e), Nat.add(Need(e), e), top, K.le.add(Need(e), e), room)), hi, ht, r4, Ft.below(Nat.add(Need(e), e), top, c, room), cl, top.moves(t2, u, tp, mu, tt), sc, r))

def half.lt(+n: Nat) -> Sp.Le(1n+Nt.Nat.half(2n+n), 2n+n):
  Mk.half.le(n)

def rest.le(+a: Nat) -> Sp.Le(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(Nt.Nat.half(a))))), a):
  +a1 = Nt.Nat.half(a)
  +a2 = Nt.Nat.half(a1)
  +a3 = Nt.Nat.half(a2)
  +a4 = Nt.Nat.half(a3)
  +a5 = Nt.Nat.half(a4)
  K.le.trans(a5, a4, a, Mk.half.le(a4), K.le.trans(a4, a3, a, Mk.half.le(a3), K.le.trans(a3, a2, a, Mk.half.le(a2), K.le.trans(a2, a1, a, Mk.half.le(a1), Mk.half.le(a)))))

def need.steps(+g: Nat, +e: Nat, +le: Sp.Le(g, e)) -> Sp.Le(2n+g, 4n+Nat.add(e, e)):
  L.lin([g, e], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{4n}, L.P{L.V{1n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==})

# a directory has more words than marks
def need.le(e: Nat, le: Sp.Le(8n, e)) -> Sp.Le(Need(e), e):
  match e:
    case 0n:
      K.ff(Sp.Le(Need(0n), 0n), le)
    case 1n:
      K.ff(Sp.Le(Need(1n), 1n), le)
    case 2n+(+p):
      +a1 = Nt.Nat.half(2n+p)
      K.le.trans(1n+Mk.Group(2n+p), 1n+a1, 2n+p, rest.le(a1), half.lt(p))

def four.is(+ws: List<&2, Nt.Wd>, +pg: Nat, +z: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, h: A.Flat.is(Nt.Wd.flat{ws, pg}, ds, max)) -> A.Flat.is(Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg}, ds, max):
  (in, ((w0, (gap, (_, (n5, n6)))), (w1, more))) = h
  +w = {Nt.Wd.num{Ft.Words(z)} : Nt.Wd}
  +ps = {[Am.Put{4n, w}] : List<&2, Am.Put>}
  (Am.dir.out(ds, ps, ws, (Inl{{==}}, Unit{}), in), ((Af.w.zero(ds, ws, ps, (Inr{{==}}, Unit{}), w0), (Af.gap.stay(ds, ds, ws, ps, (Inr{{==}}, Unit{}), +b => +n => g => g, gap), ((Ft.Words(z), (Am.sets.same(ws, 4n, w), fz)),
    (Af.num.stay(ws, ps, 5n, 7n, 5n, {==}, {==}, (Inl{{==}}, Unit{}), n5), Af.num.stay(ws, ps, 5n, 7n, 6n, {==}, {==}, (Inl{{==}}, Unit{}), n6))))), (Af.w.one(pg, Nat.mul(pg, Nt.Page.words()), ws, ps, (Inr{{==}}, Unit{}), w1), more)))

def max.with(s: Nt.State, +f: Nt.Wd, +max: Nat, h: {Sp.State.max(s) == max : Nat}) -> {Sp.State.max(Ao.With(s, f)) == max : Nat}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def end.top(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, h: A.Flat.is(Nt.Wd.flat{ws, pg}, ds, max)) -> Sp.And(Sp.Le(A.Dir.end(ds), Nat.mul(pg, Nt.Page.words())), Sp.Le(pg, max)):
  (_, (_, (_, (le, (_, most))))) = h
  (le, most)

def sweep.none(+y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +i0: A.Is(ws, 0n, Nt.Wd.num{e}), +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool},
  +hi: {Ar.High.run(q, Need(e), Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, +mv: As.Moves(s, t), +is0: A.Flat.is(Nt.State.flat(t), ds, max)) -> Tidied(ds, vs, max, s, Sweep.run(1n+q, s, fs)):
  (t, (ds, (code.none(s, y, z, q, e, ws, pg, t, fs, found, fz, hf, t8, i0, fe, fn, hi), (mv, (is0, saved.all(ds, ds, vs, Wa.sub.refl(ds)))))))

def sweep.yes(+y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +t: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +fa: Sweep.found(y, z, fs), found: Sweep.found(y, z, fs), +ee: {A.Dir.end(ds) == e : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +i0: A.Is(ws, 0n, Nt.Wd.num{e}),
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +pf: Sp.Le(Nt.Flat.pages(f), U32.to_nat(Sp.Pages.most())), +pp: Sp.Le(pages, U32.to_nat(Sp.Pages.most())), +hy: Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), +room: Sp.Le(Nat.add(Need(e), e), Nat.mul(Nt.Flat.pages(f), Nt.Page.words())), +hv: Sp.Le(1n+M.len(vs), q), +hq: Sp.Le(4n+Nat.add(e, e), q),
  +hi: {Ar.High.run(q, Need(e), Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), fs) == Nt.Res.ret{Nt.Wd.num{e}, t} : Nt.Res}, +ht: {Nt.State.flat(t) == f : Nt.Wd}, +mv: As.Moves(s, t), +tt: Wa.Top.is(s, tp), +sc: Mk.Scans(vs, Rt.Layout.old(y), tp, s, pages), +is0: A.Flat.is(f, ds, max)) -> Tidied(ds, vs, max, s, Sweep.run(1n+q, s, fs)):
  (_, (_, (fc, (fsc, fw)))) = found
  +t2 = Placed(t, f)
  +pg2 = Nt.Flat.pages(f)
  +top = Nat.mul(pg2, Nt.Page.words())
  +c = {Ft.cap.of(Sp.Pages.most(), pg2, pf) : Ft.Cap(Sp.Pages.most(), Nat.mul(pg2, Nt.Page.words()))}
  +cy = {Ft.cap.of(Sp.Pages.most(), pages, pp) : Ft.Cap(Sp.Pages.most(), Nat.mul(pages, Nt.Page.words()))}
  +mt = {As.moves.trans(s, t, t2, mv, Agp.named.moves(t, f, 0n, 0n)) : As.Moves(s, t2)}
  +e8 = {(%ee : Sp.Le(8n, _); Am.end.low(ds)) : Sp.Le(8n, e)}
  +r4 = {K.le.trans(4n, e, top, K.le.trans(4n, 8n, e, {==}, e8), K.le.trans(e, Nat.add(Need(e), e), top, L.le.up(Need(e), e), room)) : Sp.Le(4n, top)}
  +fl = {Ao.flat.with(Ao.With(t, Ao.Wrote(f, 2n, Nt.Wd.num{0n})), Nt.Wd.flat{Ws3(f), pg2}) : {Nt.State.flat(t2) == Nt.Wd.flat{Ws3(f), pg2} : Nt.Wd}}
  sweep.marked(y, z, q, e, tp, max, ds, vs, s, ws, pg, t, f, fs, fa, fw, c, ee, hf, t8, i0, fz, ot, Ft.below(tp, Nat.mul(pages, Nt.Page.words()), cy, hy), room, r4, hq, hi, ht, mt, top.moves(s, t2, tp, mt, tt), two.empty(f, ds, max, is0),
    marked.clear(y, q, e, tp, pages, vs, t2, Ws3(f), pg2, fs, fsc, c, cy, hy, room, hv, scans.moves(vs, Rt.Layout.old(y), tp, s, t2, pages, mt, sc),
      clear.at(Need(e), q, Nat.sub(q, 1n+Need(e)), fuel(Need(e), q, K.le.trans(1n+Need(e), 4n+Nat.add(e, e), q, need.steps(Mk.Group(e), e, group.le(e)), hq)), e, t2, Ws3(f), pg2, fs, fc, fl, c, room)))

# what is known of the arrays and of the word e
def sweep.high(+y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), +ee: {A.Dir.end(ds) == e : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +t8: Sp.Le(8n, Nat.mul(pg, Nt.Page.words())), +i0: A.Is(ws, 0n, Nt.Wd.num{e}), +fe: {Nt.Nat.fits(e) == True{} : Bool}, +fn: {Nt.Nat.fits(Need(e)) == True{} : Bool},
  +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +ot: Sp.Le(Rt.Layout.old(y), tp), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +pp: Sp.Le(pages, U32.to_nat(Sp.Pages.most())), +hy: Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), +hv: Sp.Le(1n+M.len(vs), q), +hq: Sp.Le(4n+Nat.add(e, e), q), +tt: Wa.Top.is(s, tp), +sc: Mk.Scans(vs, Rt.Layout.old(y), tp, s, pages),
  h: Ar.High.got(ds, max, Need(e), Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), Ar.High.run(q, Need(e), Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), fs))) -> Tidied(ds, vs, max, s, Sweep.run(1n+q, s, fs)):
  match h:
    case Tuple{+w, Tuple{+t, Tuple{er, Tuple{mv, Tuple{is0, Inl{no}}}}}}:
      +s1 = Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)})
      sweep.none(y, z, q, e, max, ds, vs, s, ws, pg, t, fs, found, fz, hf, t8, i0, fe, fn, (%no : {Ar.High.run(q, Need(e), s1, fs) == Nt.Res.ret{_, t} : Nt.Res}; er), As.moves.trans(s, s1, t, As.moves.with(s, Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg}), mv), is0)
    case Tuple{+w, Tuple{+t, Tuple{er, Tuple{mv, Tuple{+is0, Inr{Tuple{yes, le}}}}}}}:
      +s1 = Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)})
      +f = Nt.State.flat(t)
      sweep.yes(y, z, q, e, tp, pages, max, ds, vs, s, ws, pg, t, f, fs, found, found, ee, hf, t8, i0, fz, ot, K.le.trans(Nt.Flat.pages(f), max, U32.to_nat(Sp.Pages.most()), Ar.flat.max(f, ds, max, is0), most), pp, hy, (%ee : Sp.Le(Nat.add(Need(e), _), Nat.mul(Nt.Flat.pages(f), Nt.Page.words())); le), hv, hq,
        (%ee : {Ar.High.run(q, Need(e), s1, fs) == Nt.Res.ret{Nt.Wd.num{_}, t} : Nt.Res}; %yes : {Ar.High.run(q, Need(e), s1, fs) == Nt.Res.ret{_, t} : Nt.Res}; er), {==}, As.moves.trans(s, s1, t, As.moves.with(s, Nt.Wd.flat{Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)}), pg}), mv), tt, sc, is0)

def scans.old(+vs: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +s: Nt.State, +pages: Nat, h: Mk.Scans(vs, x, y, s, pages)) -> Sp.Le(x, y):
  (_, (_, (e, _))) = h
  %e : Sp.Le(x, _)
  L.le.up(M.len(vs), x)

def ask.of(+n: Nat, +top: Nat, +a: U32, +le: Sp.Le(n, top), h: Sp.Le(top, U32.to_nat(a))) -> Sp.Le(n, U32.to_nat(a)):
  K.le.trans(n, top, U32.to_nat(a), le, h)

def need.ask(+n: Nat, +top: Nat, +c: Ft.Cap(Sp.Pages.most(), top), +le: Sp.Le(n, top)) -> Sp.Le(n, U32.to_nat(Sp.Ask.most())):
  ask.of(n, top, Sp.Ask.most(), le, Ft.cap.ask(top, c))

def sweep.sure(+y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +fa: Sweep.found(y, z, fs), +ee: {A.Dir.end(ds) == e : Nat}, +hf: {Nt.State.flat(s) == Nt.Wd.flat{ws, pg} : Nt.Wd}, +is0: A.Flat.is(Nt.Wd.flat{ws, pg}, ds, max), +i0: A.Is(ws, 0n, Nt.Wd.num{e}), +hm: {Sp.State.max(s) == max : Nat}, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +pp: Sp.Le(pages, U32.to_nat(Sp.Pages.most())), +hy: Sp.Le(tp, Nat.mul(pages, Nt.Page.words())), +tt: Wa.Top.is(s, tp), +sc: Mk.Scans(vs, Rt.Layout.old(y), tp, s, pages), +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +hx: Sp.Le(1n+max, q), +hv: Sp.Le(1n+M.len(vs), q), +hq: Sp.Le(4n+Nat.add(e, e), q), found: Sweep.found(y, z, fs), h: Sp.And(Sp.Le(A.Dir.end(ds), Nat.mul(pg, Nt.Page.words())), Sp.Le(pg, max))) ->
  Tidied(ds, vs, max, s, Sweep.run(1n+q, s, fs)):
  (_, (fh, _)) = found
  (dt, pm) = h
  +top = Nat.mul(pg, Nt.Page.words())
  +w1 = Nt.Flat.sets(ws, 4n, Nt.Wd.num{Ft.Words(z)})
  +f1 = {Nt.Wd.flat{w1, pg} : Nt.Wd}
  +c = {Ft.cap.of(Sp.Pages.most(), pg, K.le.trans(pg, max, U32.to_nat(Sp.Pages.most()), pm, most)) : Ft.Cap(Sp.Pages.most(), Nat.mul(pg, Nt.Page.words()))}
  +et = {(%ee : Sp.Le(_, top); dt) : Sp.Le(e, top)}
  +e8 = {(%ee : Sp.Le(8n, _); Am.end.low(ds)) : Sp.Le(8n, e)}
  +nt = {K.le.trans(Need(e), e, top, need.le(e, e8), et) : Sp.Le(Need(e), top)}
  sweep.high(y, z, q, e, tp, pages, max, ds, vs, s, ws, pg, fs, fa, ee, hf, K.le.trans(8n, e, top, e8, et), i0, Ft.below(e, top, c, et), Ft.below(Need(e), top, c, nt), fz, scans.old(vs, Rt.Layout.old(y), tp, s, pages, sc), most, pp, hy, hv, hq, tt, sc,
    Ar.high.run(q, Need(e), ds, max, fs, fh, most, need.ask(Need(e), top, c, nt), Mk.At(s, ws, pg, 4n, Nt.Wd.num{Ft.Words(z)}), f1, Ao.flat.with(s, f1), max.with(s, f1, max, hm), four.is(ws, pg, z, ds, max, fz, is0), K.le.trans(1n+max, q, Nat.add(q, pg), hx, K.le.add(q, pg))))

# LAW: a sweep frees blocks, but none that a word of the old space has
def sweep.run(+y: Rt.Layout, +z: Nat, +q: Nat, +e: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>, +found: Sweep.found(y, z, fs), sure: Sure(y, z, q, e, tp, pages, max, ds, vs, s, ws, pg)) -> Tidied(ds, vs, max, s, Sweep.run(1n+q, s, fs)):
  ((hf, (+is0, (ee, (i0, hm)))), ((most, (pp, (hy, (tt, sc)))), (fz, (hx, (hv, hq))))) = sure
  sweep.sure(y, z, q, e, tp, pages, max, ds, vs, s, ws, pg, fs, found, ee, hf, is0, i0, hm, most, pp, hy, tt, sc, fz, hx, hv, hq, found, end.top(ds, ws, pg, max, is0))
