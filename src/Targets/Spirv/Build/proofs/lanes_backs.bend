# The table of the ways back is in the code of the compiler
# =========================================================
#
# Collects.body of ../group.bend stands first in the code, at the word 5: a word 0, then where the collector is for 0 to 40 words, then where Back.fn(i) of ../../../../Compiler/Runtime/lanes.bend is, for 0 to 40 words.
# The word 1 of the code says where this table is. Table has the text of lanes_home_loader.bend of the track built.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../shared/label.bend as Lab
import ../../../shared/place.bend as Pl
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/fronts.bend as Fr
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/session.bend as Ss
import ../../Link/proofs/valid_names.bend as Vn
import ../../Link/proofs/valid_up.bend as Up
import ../group.bend as Bg
import ./lanes_boot.bend as Lo
import ./lanes_compiled.bend as Lc
import ./lanes_front.bend as Lf
import ./lanes_linked.bend as Lk2
import ./lanes_loaded.bend as Ld
import ./lanes_made_runs.bend as Mr
import ./lanes_program.bend as Pr
import ./lanes_session.bend as Se
import ./lanes_valid.bend as Vl

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# The table
# ---------

def Fun(+i: Nat) -> Nt.Fn:
  Nt.Fn.rt{Rl.Back.fn(i)}

# the word of the code for Back.fn(i), when the table is at tb
def Spot(+tb: U32, +i: Nat) -> U32:
  U32.add(tb, U32.add(U32.from_nat(i), 42))

# n places from that of Back.fn(i) on, at the words tb + 42 + i of the code
def Places(n: Nat, +i: Nat, +nn: Re.Nums, +tb: U32, +v: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Hp.Ex(U32, at => Gc.And(Re.Place.at(nn, Fun(i), at), {Me.Read(v, 3, U32.add(tb, U32.add(U32.from_nat(i), 42))) == Some{at} : Maybe<&2, U32>})), Places(p, 1n+i, nn, tb, v))

def Table(+nn: Re.Nums, +tb: U32, +v: Mm.Buffers) -> Data:
  Gc.And({Me.Read(v, 3, 1) == Some{tb} : Maybe<&2, U32>}, Places(41n, 0n, nn, tb, v))

# The words
# ---------

# behind n words
def After(ws: List<&2, Cd.Word32>, pc: U32) -> U32:
  match ws:
    case Nil{}:
      pc
    case Con{_, rest}:
      After(rest, U32.add(pc, 1))

def behind(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lab.Labels, +m: Mm.Buffers, +pc: U32, h: De.Code(Lk.Words.link(List.append(&2, Cd.Word32, xs, ys), ps, ls, Nil{}), m, pc)) -> De.Code(Lk.Words.link(ys, ps, ls, Nil{}), m, After(xs, pc)):
  match xs h:
    case Nil{} g:
      g
    case Con{_, +rest} Tuple{_, r}:
      behind(rest, ys, ps, ls, m, U32.add(pc, 1), r)

def Before() -> List<&2, Cd.Word32>:
  Con{Cd.Word32.k{0}, Bg.Collects.words(41n, 0n)}

def before() -> {After(Before(), 5) == 47 : U32}:
  {==}

def next(+i: Nat) -> {U32.add(Spot(5, i), 1) == Spot(5, 1n+i) : U32}:
  %Equal.sym(U32, U32.from_nat(i), Gr.U(i), N.u32.from(i)) : {U32.add(U32.add(5, U32.add(_, 42)), 1) == Spot(5, 1n+i) : U32}
  %Equal.sym(U32, U32.from_nat(1n+i), Gr.U(1n+i), N.u32.from(1n+i)) : {U32.add(U32.add(5, U32.add(Gr.U(i), 42)), 1) == U32.add(5, U32.add(_, 42)) : U32}
  Gr.eq([i], [], Gr.G.a{Gr.G.a{Gr.G.k{5}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{42}}}, Gr.G.k{1}}, Gr.G.a{Gr.G.k{5}, Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.k{42}}}, {==})

# The places
# ----------

def found.of(+c: Rp.Source, +nn: Re.Nums, +m: Mm.Buffers, +f: Nt.Fn, +n: Nat, h: Ly.BodiesIn(Ly.Source.here(nn, c), nn, m), x: Sigma<&2, &2, Nt.Ins, bd => {Nt.Fun.find(Ss.Program.funs(c), f) == Some{Nt.Fun{f, n, bd}} : Maybe<&2, Nt.Fun>}>) -> Sigma<&2, &2, U32, at => Re.Place.at(nn, f, at)>:
  (+bd, +e) = x
  Se.place(c, nn, m, f, n, bd, e, h)

# a function of the program has a place
def found(+c: Rp.Source, +nn: Re.Nums, +m: Mm.Buffers, +f: Nt.Fn, +n: Nat, h: Ly.BodiesIn(Ly.Source.here(nn, c), nn, m), i: T(Nt.Fun.is_in(Ss.Program.funs(c), f, n))) -> Sigma<&2, &2, U32, at => Re.Place.at(nn, f, at)>:
  found.of(c, nn, m, f, n, h, Ss.fun.is_in.find.go(Nt.Fun.find(Ss.Program.funs(c), f), Ss.Program.funs(c), f, n, {==}, i))

def one(+f: Nt.Fn, +ps: Pl.Places, +ls: Lab.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +a: U32, p: Sigma<&2, &2, U32, at => Re.Place.at(Re.Nums{ps, ls, ms}, f, at)>, h: {Me.Read(m, 3, a) == Some{Lk.Word32.number(Cd.Word32.fn{f}, ps, ls)} : Maybe<&2, U32>}) ->
  Hp.Ex(U32, at => Gc.And(Re.Place.at(Re.Nums{ps, ls, ms}, f, at), {Me.Read(m, 3, a) == Some{at} : Maybe<&2, U32>})):
  (+at, +e) = p
  (at, (e, (%e : {Me.Read(m, 3, a) == Some{Lk.Found(_)} : Maybe<&2, U32>}; h)))

def places(n: Nat, +i: Nat, +c: Rp.Source, +ps: Pl.Places, +ls: Lab.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +hi: Ly.BodiesIn(Ly.Source.here(Re.Nums{ps, ls, ms}, c), Re.Nums{ps, ls, ms}, m), +k: T(Up.Cover(Rl.Funs.back(n, i), Ss.Program.funs(c))),
  h: De.Code(Lk.Words.link(Bg.Backs.words(n, i), ps, ls, Nil{}), m, Spot(5, i))) -> Places(n, i, Re.Nums{ps, ls, ms}, 5, m):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{+x, r}:
      +fs = Ss.Program.funs(c)
      (one(Fun(i), ps, ls, ms, m, Spot(5, i), found(c, Re.Nums{ps, ls, ms}, m, Fun(i), 2n, hi, K.and.l(Nt.Fun.is_in(fs, Fun(i), 2n), Up.Cover(Rl.Funs.back(p, 1n+i), fs), k)), x),
        places(p, 1n+i, c, ps, ls, ms, m, hi, K.and.r(Nt.Fun.is_in(fs, Fun(i), 2n), Up.Cover(Rl.Funs.back(p, 1n+i), fs), k), (%next(i) : De.Code(Lk.Words.link(Bg.Backs.words(p, 1n+i), ps, ls, Nil{}), m, _); r)))

# The code
# --------

def back.lane() -> T(Up.Cover(Rl.Funs.back(41n, 0n), Vl.Lane())):
  {==}

def back.in(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, d: Nu.DistinctKeys(Ls.Source.bodies(Vl.Src(st, ps)))) -> T(Up.Cover(Rl.Funs.back(41n, 0n), Ss.Program.funs(Vl.Src(st, ps)))):
  +ss = Sl.Blocks.sel(st)
  +qs = Nt.Parts.funs(Pr.Parts.both(ps))
  +hs = Vl.New(st, ps)
  Vl.cover.on(Rl.Funs.back(41n, 0n), Vl.Lane(), hs, back.lane(), Vl.cover.lane(Vl.Lane(), ss, qs, hs, Vn.all(Vl.Src(st, ps), d)))

# the first words of the code, and the table
def head(+two: U32, +linked: List<&2, U32>, +m: Mm.Buffers, h: De.Code(Lo.Code(two, linked), m, 0)) -> K.P2({Me.Read(m, 3, 1) == Some{5} : Maybe<&2, U32>}, De.Code(linked, m, 5)):
  (_, (a, (_, (_, (_, l))))) = h
  (a, l)

def words(+bs: List<&2, Cd.Body>, +forks: Bool, +m: Mm.Buffers, h: Lk2.At(bs, forks, m)) -> De.Code(Lk.Words.link(Bg.Backs.words(41n, 0n), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), Nil{}), m, 47):
  ((a, _), _) = h
  %before() : De.Code(Lk.Words.link(Bg.Backs.words(41n, 0n), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), Nil{}), m, _)
  behind(Before(), Bg.Backs.words(41n, 0n), Lk2.Places(bs, forks), Lk2.Labels(bs, forks), m, 5, a)

def in.env(+c: Rp.Source, +os: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lab.Labels, +ms: Re.Marks(), +m: Mm.Buffers, h: Ic.ProgEnv(c, os, top, ps, ls, ms, m)) -> Ly.BodiesIn(Ly.Source.here(Re.Nums{ps, ls, ms}, c), Re.Nums{ps, ls, ms}, m):
  (_, (_, (_, (_, (_, (_, (_, x))))))) = h
  x

def table.at(+bs: List<&2, Cd.Body>, +forks: Bool, +ms: Re.Marks(), +c: Rp.Source, +m: Mm.Buffers, +hi: Ly.BodiesIn(Ly.Source.here(Lk2.Nums(bs, forks, ms), c), Lk2.Nums(bs, forks, ms), m), +k: T(Up.Cover(Rl.Funs.back(41n, 0n), Ss.Program.funs(c))), +len: Ly.BodiesLen(bs), +d: Nu.DistinctKeys(Lk2.All(bs, forks)),
  h: K.P2({Me.Read(m, 3, 1) == Some{5} : Maybe<&2, U32>}, De.Code(Lk2.Linked(bs, forks), m, 5))) -> Table(Lk2.Nums(bs, forks, ms), 5, m):
  (a, l) = h
  (a, places(41n, 0n, c, Lk2.Places(bs, forks), Lk2.Labels(bs, forks), ms, m, hi, k, words(bs, forks, m, Lk2.placed(bs, forks, m, len, d, l))))

def table.fits(+bs: List<&2, Cd.Body>, +forks: Bool, +ms: Re.Marks(), +c: Rp.Source, +code: List<&2, U32>, +hi: Ly.BodiesIn(Ly.Source.here(Lk2.Nums(bs, forks, ms), c), Lk2.Nums(bs, forks, ms), Sv.Spirv.first(code)), +k: T(Up.Cover(Rl.Funs.back(41n, 0n), Ss.Program.funs(c))), +len: Ly.BodiesLen(bs), x: Lk2.Fits(bs, forks, code)) -> Table(Lk2.Nums(bs, forks, ms), 5, Sv.Spirv.first(code)):
  ((_, +fits), (+e, (+d, _))) = x
  +m = Sv.Spirv.first(code)
  table.at(bs, forks, ms, c, m, hi, k, len, d, head(Lk2.Two(bs), Lk2.Linked(bs, forks), m, (%e : De.Code(_, m, 0); Dp.first.code(code, fits))))

# Each memory with this code
# --------------------------

def places.same(n: Nat, +i: Nat, +nn: Re.Nums, +m: Mm.Buffers, +v: Mm.Buffers, +s: Bl.Same3(m, v), h: Places(n, i, nn, 5, m)) -> Places(n, i, nn, 5, v):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{Tuple{+at, Tuple{x, r}}, more}:
      ((at, (x, (%Equal.sym(Maybe<&2, U32>, Me.Read(v, 3, Spot(5, i)), Me.Read(m, 3, Spot(5, i)), Bl.same3.read(m, v, Spot(5, i), s)) : {_ == Some{at} : Maybe<&2, U32>}; r))), places.same(p, 1n+i, nn, m, v, s, more))

# LEMMA
def table.same(+nn: Re.Nums, +m: Mm.Buffers, +v: Mm.Buffers, +s: Bl.Same3(m, v), h: Table(nn, 5, m)) -> Table(nn, 5, v):
  (a, b) = h
  ((%Equal.sym(Maybe<&2, U32>, Me.Read(v, 3, 1), Me.Read(m, 3, 1), Bl.same3.read(m, v, 1, s)) : {_ == Some{5} : Maybe<&2, U32>}; a), places.same(41n, 0n, nn, m, v, s, b))

# The compiler
# ------------

def table.of(+n: Nat, +ds: List<&2, Bk.Def>, +small: Lc.Small(ds), +code: List<&2, U32>, +e: Lk2.Coded(Ld.Got(n, ds), True{}, code), w: Lf.Linked(Mr.Rts(), n, ds, Lk2.Places(Ld.Got(n, ds), True{}), Lk2.Labels(Ld.Got(n, ds), True{}), Nt.Fn.rt{0n})) ->
  Hp.Ex(List<&2, Nt.Home>, hs => Table(Lk2.Nums(Ld.Got(n, ds), True{}, Ld.There(Ld.MarksOf(n, ds, hs))), 5, Sv.Spirv.first(code))):
  (+hs, (+ok, f)) = w
  +bs = Ld.Got(n, ds)
  +ms = Ld.There(Ld.MarksOf(n, ds, hs))
  +c = Ld.Src(n, ds, hs)
  +nn = Lk2.Nums(bs, True{}, ms)
  +o = {Ld.of(n, ds, hs, Mr.of(Mr.Rts(), n, ds, hs, True{}, Lf.runtime.of(Bg.Layout()), ok, f)) : Se.Of(c, bs, True{}, ms)}
  +x = Lk2.code.is(bs, True{}, code, e)
  +hh = Ld.host(Bg.Layout(), Ld.St(n, ds), Ld.Ps(n, ds, hs), Ld.MarksOf(n, ds, hs), {==})
  +v = Mr.valid.host(Se.Prog(c), V.Depths(), ms, hh, Lc.valid(n, ds, hs, small, ok, bs, True{}, ms, code, o, e))
  (hs, table.fits(bs, True{}, ms, c, code, in.env(c, V.Depths(), Lk2.Top(bs), Lk2.Places(bs, True{}), Lk2.Labels(bs, True{}), ms, Sv.Spirv.first(code), Ld.env(c, V.Depths(), bs, ms, code, v, o, e)),
    back.in(Ld.St(n, ds), Ld.Ps(n, ds, hs), Lc.names.code(c, bs, True{}, ms, code, o, x)), Fr.lens(Ly.Source.here(nn, c), bs, nn, o, Fr.source.full(c, nn)), x))

def marks.free(n: Nat, +i: Nat, +ps: Pl.Places, +ls: Lab.Labels, +ms: Re.Marks(), +ns: Re.Marks(), +v: Mm.Buffers, h: Places(n, i, Re.Nums{ps, ls, ms}, 5, v)) -> Places(n, i, Re.Nums{ps, ls, ns}, 5, v):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{x, more}:
      (x, marks.free(p, 1n+i, ps, ls, ms, ns, v, more))

def table.any(+n: Nat, +ds: List<&2, Bk.Def>, +code: List<&2, U32>, +ms: Re.Marks(), +v: Mm.Buffers, +s: Bl.Same3(Sv.Spirv.first(code), v), h: Hp.Ex(List<&2, Nt.Home>, hs => Table(Lk2.Nums(Ld.Got(n, ds), True{}, Ld.There(Ld.MarksOf(n, ds, hs))), 5, Sv.Spirv.first(code)))) -> Table(Lk2.Nums(Ld.Got(n, ds), True{}, ms), 5, v):
  (+hs, (a, b)) = h
  +bs = Ld.Got(n, ds)
  table.same(Lk2.Nums(bs, True{}, ms), Sv.Spirv.first(code), v, s, (a, marks.free(41n, 0n, Lk2.Places(bs, True{}), Lk2.Labels(bs, True{}), Ld.There(Ld.MarksOf(n, ds, hs)), ms, Sv.Spirv.first(code), b)))

# LAW: each memory with the code of the compiler has the table of the ways back at the word 5, whatever the marks are
def table(+n: Nat, +ds: List<&2, Bk.Def>, +small: Lc.Small(ds), +code: List<&2, U32>, +e: Lk2.Coded(Ld.Got(n, ds), True{}, code), +ms: Re.Marks(), +v: Mm.Buffers, +s: Bl.Same3(Sv.Spirv.first(code), v)) -> Table(Lk2.Nums(Ld.Got(n, ds), True{}, ms), 5, v):
  table.any(n, ds, code, ms, v, s, table.of(n, ds, small, code, e, Lf.linked(Mr.Rts(), n, ds, Lk2.Places(Ld.Got(n, ds), True{}), Lk2.Labels(Ld.Got(n, ds), True{}), Nt.Fn.rt{0n}, Lf.runtime.of(Bg.Layout()))))
