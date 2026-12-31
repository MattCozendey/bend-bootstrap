# From the program of the state to the one that a lane runs
# =========================================================
#
# N.Loaded of ./lanes_now.bend says which program is in buffer 3 by the blocks q without the new ones. Block.law and the walk take the blocks x that Flow has, with the new ones: x is With(q). From the premises of q come
# Module(x) (./lanes_host_starts.bend) and Fix.fine(x) (./lane_named.bend). Nothing more is asked of q than Ss.Fix.fine: the compiler tests the rest.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/contracts.bend as Ic
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ./hoist_stay.bend as Hs
import ../group.bend as Gb
import ./lanes_words.bend as Lw
import ./lanes_program.bend as Pr
import ./lanes_host_starts.bend as Mo
import ./lane_named.bend as Ld
import ./lane_named_both.bend as Lb
import ./lane_named_sel.bend as Se
import ./lane_named_ok.bend as Ok

# the program with its new blocks
def With(q: Ss.Fix) -> Ss.Fix:
  match q:
    case Ss.Fix{y, lim, max, st, ps}:
      Ss.Fix{y, lim, max, st, Ok.News(ps)}

# The tests of the compiler
# -------------------------
#
# Blocks.hoists of ../group.bend gives a home new blocks only when it has less than 2^20 blocks, and when each new one fits. Without new blocks the home is as before

def T0() -> Gb.Hoists():
  Bt.BitTree.none{}

def or.no(a: Bool, b: Unit -> Bool, h: {a == False{} : Bool}, g: {b(Unit{}) == False{} : Bool}) -> {Ct.Or.then(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      g

def get.no(+f: Nt.Fn) -> {Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(T0(), f)) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Gb.Hoist>, Gb.Hoists.get(T0(), f), None{}, Hs.get.none(f)) : {Maybe.is_some(&2, Gb.Hoist, _) == False{} : Bool}
  {==}

def does.no(c: Fl.Code) -> {Gb.Code.does(c, T0()) == False{} : Bool}:
  match c:
    case Fl.Code.push{+f, _, +d}:
      or.no(Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(T0(), f)), u => Gb.Code.does(d, T0()), get.no(f), does.no(d))
    case Fl.Code.jump{+f, _}:
      get.no(f)
    case Fl.Code.open{_, d}:
      does.no(d)
    case Fl.Code.split{_, _, d}:
      does.no(d)
    case Fl.Code.unpair{_, d}:
      does.no(d)
    case Fl.Code.pair{_, _, d}:
      does.no(d)
    case Fl.Code.data{_, d}:
      does.no(d)
    case Fl.Code.rfl{_, d}:
      does.no(d)
    case Fl.Code.norm{_, d}:
      does.no(d)
    case Fl.Code.op{_, d}:
      does.no(d)
    case Fl.Code.mat{_, _, +h, +m}:
      or.no(Gb.Code.does(h, T0()), u => Gb.Code.does(m, T0()), does.no(h), does.no(m))
    case Fl.Code.more{_, +h, +m}:
      or.no(Gb.Code.does(h, T0()), u => Gb.Code.does(m, T0()), does.no(h), does.no(m))
    case Fl.Code.num{_, _, +h, +m}:
      or.no(Gb.Code.does(h, T0()), u => Gb.Code.does(m, T0()), does.no(h), does.no(m))
    case Fl.Code.test{_, _, _, +h, +m}:
      or.no(Gb.Code.does(h, T0()), u => Gb.Code.does(m, T0()), does.no(h), does.no(m))
    case Fl.Code.len{_, +h, +m}:
      or.no(Gb.Code.does(h, T0()), u => Gb.Code.does(m, T0()), does.no(h), does.no(m))
    case Fl.Code.at{_, _, _, +h, +m}:
      or.no(Gb.Code.does(h, T0()), u => Gb.Code.does(m, T0()), does.no(h), does.no(m))
    case Fl.Code.put{_, _, _, _, +h, +m}:
      or.no(Gb.Code.does(h, T0()), u => Gb.Code.does(m, T0()), does.no(h), does.no(m))
    case Fl.Code.arm{_, _, _, +h, +o, +m}:
      or.no(Gb.Code.does(h, T0()), u => Ct.Or.then(Gb.Code.does(o, T0()), v => Gb.Code.does(m, T0())), does.no(h), or.no(Gb.Code.does(o, T0()), v => Gb.Code.does(m, T0()), does.no(o), does.no(m)))
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def block.no(b: Fl.Block) -> {Gb.Block.early(b, T0()) == Gb.Early.none{} : Gb.Early}:
  match b:
    case Fl.Block{+f, _, _, +c}:
      %Equal.sym(Bool, Maybe.is_some(&2, Gb.Hoist, Gb.Hoists.get(T0(), f)), False{}, get.no(f)) : {Bool.pick(Unit -> Gb.Early, _, u => Gb.Early.frame{}, u => Bool.pick(Gb.Early, Gb.Code.does(c, T0()), Gb.Early.block{}, Gb.Early.none{}))(Unit{}) == Gb.Early.none{} : Gb.Early}
      %Equal.sym(Bool, Gb.Code.does(c, T0()), False{}, does.no(c)) : {Bool.pick(Gb.Early, _, Gb.Early.block{}, Gb.Early.none{}) == Gb.Early.none{} : Gb.Early}
      {==}

# LEMMA: no entry, no new block
def early.no(bs: Ok.Bs()) -> {Gb.Blocks.early(bs, T0()) == Nil{} : Ok.Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Gb.Early, Gb.Block.early(b, T0()), Gb.Early.none{}, block.no(b)) : {Gb.Blocks.add(_, b, T0(), Gb.Blocks.early(rest, T0())) == Nil{} : Ok.Bs()}
      early.no(rest)

def Tested(+bs: Ok.Bs()) -> Data:
  Gc.Alt(Se.Few(bs), {Gb.Blocks.hoists(bs) == T0() : Gb.Hoists()})

def if.no(fit: Bool) -> {Gb.Hoists.if(fit, T0()) == T0() : Gb.Hoists()}:
  match fit:
    case True{}:
      {==}
    case False{}:
      {==}

def tested.if(q: Bool, +bs: Ok.Bs(), +e: {Nat.is_lt(List.length(&2, Fl.Block, bs), U32.to_nat(1048576)) == q : Bool}) -> Tested(bs):
  match q:
    case True{}:
      Inl{K.lt.le(List.length(&2, Fl.Block, bs), U32.to_nat(1048576), e)}
    case False{}:
      Inr{(%Equal.sym(Bool, Nat.is_lt(List.length(&2, Fl.Block, bs), U32.to_nat(1048576)), False{}, e) : {Gb.Hoists.fit(bs, Gb.Blocks.hoists.if(Bool.and(_, Gb.Blocks.are_low(bs)), bs)) == T0() : Gb.Hoists()}; if.no(Dr.Blocks.fit(Gb.Blocks.early(bs, T0()))))}

# LEMMA: a home has less than 2^20 blocks, or no new ones
def tested(+bs: Ok.Bs()) -> Tested(bs):
  tested.if(Nat.is_lt(List.length(&2, Fl.Block, bs), U32.to_nat(1048576)), bs, {==})

def fit.more(bs: Ok.Bs(), +h: F.T(Dr.Blocks.fit(bs))) -> F.T(Ok.Fit(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Fl.Block.fits(b, Fs.Room.most()), Ok.Fit(rest), Fs.a_block_fits_in_more(b, Dr.Room.limit(), Fs.Room.most(), K.and.l(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h), {==}), fit.more(rest, K.and.r(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h)))

def fit.if(fit: Bool, +bs: Ok.Bs(), +t: Gb.Hoists(), +e: {Dr.Blocks.fit(Gb.Blocks.early(bs, t)) == fit : Bool}) -> F.T(Ok.Fit(Gb.Blocks.early(bs, Gb.Hoists.if(fit, t)))):
  match fit:
    case True{}:
      fit.more(Gb.Blocks.early(bs, t), e)
    case False{}:
      %Equal.sym(Ok.Bs(), Gb.Blocks.early(bs, T0()), Nil{}, early.no(bs)) : F.T(Ok.Fit(_))
      {==}

def fit.of(+bs: Ok.Bs(), +t: Gb.Hoists()) -> F.T(Ok.Fit(Gb.Blocks.early(bs, Gb.Hoists.fit(bs, t)))):
  fit.if(Dr.Blocks.fit(Gb.Blocks.early(bs, t)), bs, t, {==})

# LEMMA: the new blocks fit
def fits(ps: Ok.Pts()) -> Ok.Fits(ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{_, +bs}, +rest}:
      (fit.of(bs, Gb.Blocks.hoists.if(Bool.and(Nat.is_lt(List.length(&2, Fl.Block, bs), U32.to_nat(1048576)), Gb.Blocks.are_low(bs)), bs)), fits(rest))

# The parts of the program
# ------------------------

def In(ps: Ok.Pts(), +h: Nt.Home, +bs: Ok.Bs()) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == Fs.Part{h, bs} : Fs.Part}, In(rest, h, bs))

def Ins(qs: Ok.Pts(), +ps: Ok.Pts()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{Fs.Part{+h, +bs}, rest}:
      K.P2(In(ps, h, bs), Ins(rest, ps))

def ins.next(qs: Ok.Pts(), +x: Fs.Part, +ps: Ok.Pts(), h: Ins(qs, ps)) -> Ins(qs, Con{x, ps}):
  match qs h:
    case Nil{} _:
      Unit{}
    case Con{Fs.Part{_, _}, +rest} Tuple{a, r}:
      (Inr{a}, ins.next(rest, x, ps, r))

def ins.all(ps: Ok.Pts()) -> Ins(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      (Inl{{==}}, ins.next(rest, Fs.Part{h, bs}, rest, ins.all(rest)))

def in.has(ps: Ok.Pts(), +h: Nt.Home, +bs: Ok.Bs(), i: In(ps, h, bs)) -> F.T(Fs.Parts.has(ps, h)):
  match ps i:
    case Nil{} e:
      Empty.absurd(F.T(Fs.Parts.has(Nil{}, h)), e)
    case Con{+x, +rest} Inl{+e}:
      %Equal.sym(Fs.Part, x, Fs.Part{h, bs}, e) : F.T(Fs.Parts.has(Con{_, rest}, h))
      %Equal.sym(Bool, Nt.Home.is_eq(h, h), True{}, Sam.home.refl(h)) : F.T(Bool.or(_, Fs.Parts.has(rest, h)))
      {==}
    case Con{Fs.Part{+g, _}, +rest} Inr{t}:
      %Equal.sym(Bool, Fs.Parts.has(rest, h), True{}, in.has(rest, h, bs, t)) : F.T(Bool.or(Nt.Home.is_eq(g, h), _))
      K.or.t(Nt.Home.is_eq(g, h))

def near.if(q: Bool, +cs: Ok.Bs(), +g: Nt.Home, +h: Nt.Home, +e: {Nt.Home.is_eq(h, g) == q : Bool}, n: F.T(Bool.not(q))) -> Se.Near(cs, g, h):
  match q:
    case True{}:
      K.ff(Se.Near(cs, g, h), n)
    case False{}:
      Inl{e}

# the other parts are of other homes
def nears.no(ps: Ok.Pts(), +h: Nt.Home, +no: F.T(Bool.not(Fs.Parts.has(ps, h)))) -> Se.Nears(ps, h):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+g, +cs}, +rest}:
      (near.if(Nt.Home.is_eq(h, g), cs, g, h, {==}, Ok.home.not(h, g, Fo.or.no.l(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), no))), nears.no(rest, h, Fo.or.no.r(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), no)))

def other.if(q: Bool, +rest: Ok.Pts(), +g: Nt.Home, +h: Nt.Home, +e: {Nt.Home.is_eq(h, g) == q : Bool}, +i: F.T(Fs.Parts.has(rest, h)), +no: F.T(Bool.not(Fs.Parts.has(rest, g)))) -> F.T(Bool.not(q)):
  match q:
    case False{}:
      {==}
    case True{}:
      K.ff(F.T(Bool.not(True{})), (%i : F.T(Bool.not(_)); (%Equal.sym(Nt.Home, h, g, Sam.home.eq(h, g, e)) : F.T(Bool.not(Fs.Parts.has(rest, _))); no)))

def head.part(+x: Fs.Part, +rest: Ok.Pts(), +h: Nt.Home, +bs: Ok.Bs(), +e: {x == Fs.Part{h, bs} : Fs.Part}, +n: F.T(Fs.Parts.are_named(Con{x, rest})), +l: Se.Few(bs)) -> Se.Nears(Con{x, rest}, h):
  %Equal.sym(Fs.Part, x, Fs.Part{h, bs}, e) : Se.Nears(Con{_, rest}, h)
  (Inr{l}, nears.no(rest, h, Fo.named.no(h, bs, rest, (%e : F.T(Fs.Parts.are_named(Con{_, rest})); n))))

# LEMMA: all blocks of the home h are in its part
def nears(ps: Ok.Pts(), +h: Nt.Home, +bs: Ok.Bs(), i: In(ps, h, bs), +n: F.T(Fs.Parts.are_named(ps)), +l: Se.Few(bs)) -> Se.Nears(ps, h):
  match ps i:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Inl{+e}:
      head.part(x, rest, h, bs, e, n, l)
    case Con{Fs.Part{+g, +cs}, +rest} Inr{+t}:
      (near.if(Nt.Home.is_eq(h, g), cs, g, h, {==}, other.if(Nt.Home.is_eq(h, g), rest, g, h, {==}, in.has(rest, h, bs, t), Fo.named.no(g, cs, rest, n))), nears(rest, h, bs, t, Fo.named.rest(g, cs, rest, n), l))

# The names
# ---------

def news.has(ps: Ok.Pts(), +h: Nt.Home) -> {Fs.Parts.has(Ok.News(ps), h) == Fs.Parts.has(ps, h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      Equal.cong(Bool, Bool, z => Bool.or(Nt.Home.is_eq(g, h), z), Fs.Parts.has(Ok.News(rest), h), Fs.Parts.has(rest, h), news.has(rest, h))

def held(+bs: Ok.Bs(), a: Tested(bs), +h: Nt.Home, +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h)) -> F.T(Ld.Held(Se.Both(bs, Gb.Blocks.hoists(bs)), h)):
  match a:
    case Inl{+l}:
      Lb.held(bs, Gb.Blocks.hoists(bs), h, o, r, Se.few.le(List.length(&2, Fl.Block, bs), l))
    case Inr{+e}:
      %Equal.sym(Gb.Hoists(), Gb.Blocks.hoists(bs), T0(), e) : F.T(Ld.Held(Se.Both(bs, _), h))
      %Equal.sym(Ok.Bs(), Gb.Blocks.early(bs, T0()), Nil{}, early.no(bs)) : F.T(Ld.Held(List.append(&2, Fl.Block, bs, _), h))
      %Equal.sym(Ok.Bs(), List.append(&2, Fl.Block, bs, Nil{}), bs, K.app.nil(Fl.Block, bs)) : F.T(Ld.Held(_, h))
      Ld.held(bs, h, 0n, o)

def named(ps: Ok.Pts(), +n: F.T(Fs.Parts.are_named(ps))) -> F.T(Ld.Parts.named(Ok.News(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t = Gb.Blocks.hoists(bs)
      +ns = Ok.News(rest)
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +t2 = Bool.not(Fs.Parts.has(ns, h))
      +r = Fo.named.rt(h, bs, rest, n)
      +no = {(%Equal.sym(Bool, Fs.Parts.has(ns, h), Fs.Parts.has(rest, h), news.has(rest, h)) : F.T(Bool.not(_)); Fo.named.no(h, bs, rest, n)) : F.T(t2)}
      K.and.i(t1 && t2 && Ld.Held(Se.Both(bs, t), h), Ld.Parts.named(ns), K.and.i(t1 && t2, Ld.Held(Se.Both(bs, t), h), K.and.i(t1, t2, r, no), held(bs, tested(bs), h, Fo.named.of(h, bs, rest, n), r)), named(rest, Fo.named.rest(h, bs, rest, n)))

# LEMMA: the premise of Block.law
def fine(q: Ss.Fix, f: Ss.Fix.fine(q)) -> Ld.Fix.fine(With(q)):
  match q f:
    case Ss.Fix{+y, _, _, +st, +ps} Tuple{la, Tuple{Tuple{+s, +n}, +j}}:
      (la, ((s, named(ps, n)), Ok.ok(st, ps, ((s, n), j), fits(ps))))

# The functions
# -------------

def Halved(+bs: Ok.Bs(), +t: Gb.Hoists()) -> Data:
  {Sl.Blocks.sel(Se.Both(bs, t)) == List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Sl.Blocks.each(Gb.Blocks.early(bs, t))) : List<&2, Nt.Fun>}

def good(+st: Ok.Bs(), +ps: Ok.Pts(), +h: Nt.Home, +bs: Ok.Bs(), g: Ok.Good(st, ps), +i: In(ps, h, bs), +l: Se.Few(bs)) -> Se.Good(st, ps, h):
  ((a, +n), j) = g
  ((a, n), (nears(ps, h, bs, i, n, l), j))

def home(+bs: Ok.Bs(), a: Tested(bs), +h: Nt.Home, +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h), +i: In(ps, h, bs), +j: F.T(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) -> Halved(bs, Gb.Blocks.hoists(bs)):
  match a:
    case Inl{+l}:
      Se.home(bs, Gb.Blocks.hoists(bs), h, st, ps, o, r, l, good(st, ps, h, bs, g, i, l), j)
    case Inr{+e}:
      %Equal.sym(Gb.Hoists(), Gb.Blocks.hoists(bs), T0(), e) : Halved(bs, _)
      %Equal.sym(Ok.Bs(), Gb.Blocks.early(bs, T0()), Nil{}, early.no(bs)) : {Sl.Blocks.sel(List.append(&2, Fl.Block, bs, _)) == List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Sl.Blocks.each(_)) : List<&2, Nt.Fun>}
      %Equal.sym(Ok.Bs(), List.append(&2, Fl.Block, bs, Nil{}), bs, K.app.nil(Fl.Block, bs)) : {Sl.Blocks.sel(_) == List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Nil{}) : List<&2, Nt.Fun>}
      Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Nil{}), Sl.Blocks.sel(bs), K.app.nil(Nt.Fun, Sl.Blocks.sel(bs)))

def parts(qs: Ok.Pts(), +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +n: F.T(Fs.Parts.are_named(qs)), l: Ins(qs, ps), +j: F.T(Fs.Blocks.are_ok(Fs.Parts.blocks(qs), Fs.Prog.blocks(Fs.Prog{st, ps})))) -> {Raw.Parts.sel(Ok.News(qs)) == Pr.Parts.both(qs) : List<&2, Nt.Part>}:
  match qs l:
    case Nil{} _:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, b}:
      +t = Gb.Blocks.hoists(bs)
      +all = Fs.Prog.blocks(Fs.Prog{st, ps})
      +rs = Fs.Parts.blocks(rest)
      +fs = List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Sl.Blocks.each(Gb.Blocks.early(bs, t)))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Blocks.sel(Se.Both(bs, t)), fs, home(bs, tested(bs), h, st, ps, g, Fo.named.of(h, bs, rest, n), Fo.named.rt(h, bs, rest, n), a, Ok.ok.l(bs, rs, all, j))) : {Con{Nt.Part{h, _}, Raw.Parts.sel(Ok.News(rest))} == Con{Nt.Part{h, fs}, Pr.Parts.both(rest)} : List<&2, Nt.Part>}
      Equal.cong(List<&2, Nt.Part>, List<&2, Nt.Part>, z => Con{Nt.Part{h, fs}, z}, Raw.Parts.sel(Ok.News(rest)), Pr.Parts.both(rest), parts(rest, st, ps, g, Fo.named.rest(h, bs, rest, n), b, Ok.ok.r(bs, rs, all, j)))

# LEMMA: the linker got the functions of x
def source(+y: Rt.Layout, +lim: Gc.Lim, +max: Nat, +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps)) -> {Mo.Source.of(With(Ss.Fix{y, lim, max, st, ps})) == Pr.Source(y, st, ps) : Rp.Source}:
  ((_, +n), +j) = g
  Equal.cong(List<&2, Nt.Part>, Rp.Source, z => Rp.Source{Rl.Runtime.funs(y), Sl.Blocks.sel(st), z}, Raw.Parts.sel(Ok.News(ps)), Pr.Parts.both(ps), parts(ps, st, ps, g, n, ins.all(ps), Ok.ok.r(st, Fs.Parts.blocks(ps), Fs.Prog.blocks(Fs.Prog{st, ps}), j)))

def env(+x: Rt.Layout, +y: Rt.Layout, +lim: Gc.Lim, +max: Nat, +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +n: Re.Nums, +top: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, +e: {x == y : Rt.Layout}, h: Hp.Ex(List<&2, Nat>, ds => Ic.ProgEnv(Pr.Source(y, st, ps), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v))) -> Mo.Module(n, ms, top, With(Ss.Fix{x, lim, max, st, ps}), v):
  (+ds, pe) = h
  %Equal.sym(Rt.Layout, x, y, e) : Mo.Module(n, ms, top, With(Ss.Fix{_, lim, max, st, ps}), v)
  (ds, (%Equal.sym(Rp.Source, Mo.Source.of(With(Ss.Fix{y, lim, max, st, ps})), Pr.Source(y, st, ps), source(y, lim, max, st, ps, g)) : Ic.ProgEnv(_, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v); pe))

# the marks of a program that has some: the first one says so. The words of the state do not see it (../../Link/proofs/alike.bend)
def There(+ms: Lw.Marks()) -> Lw.Marks():
  Con{Re.Mark.at{Nt.Fn.rt{0n}}, ms}

# LEMMA: the program of the state is the module of x
def module(q: Ss.Fix, +blocks: Pr.Blocks(), +n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, f: Ss.Fix.fine(q), l: Pr.Loaded(q, blocks, n, y, top, two, ms, v)) -> Mo.Module(n, There(ms), top, With(q), v):
  match q f l:
    case Ss.Fix{+x, +lim, +max, +st, +ps} Tuple{_, Tuple{+nm, +j}} Tuple{Tuple{+e, _}, Tuple{_, Tuple{_, h}}}:
      env(x, y, lim, max, st, ps, (nm, j), n, top, There(ms), v, e, h)
