# Drive: law values.ok
# ====================
#
# Block u, for each argument of the def but the last one, has the code of Dr.Def.part; the
# block of the last argument goes to the calls of the def (made_last.bend). The other blocks
# come from the rounds (made_rounds.bend).

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flat/impl.bend as Fa
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./val_num.bend as Vn
import ./call_goes.bend as Go
import ./world_grows.bend as G
import ./world_run.bend as Ru
import ./world_rounds.bend as Wr
import ./made_list.bend as L
import ./made_names.bend as Na
import ./made_rounds.bend as Mr
import ./made_arith.bend as Ma
import ./made_calls.bend as Mc
import ./made_last.bend as Ml

# The arguments from one on
# -------------------------

def is_con(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def head(ds: List<&2, Bool>, d: Bool) -> Bool:
  match ds:
    case Nil{}:
      d
    case Con{e, _}:
      e

def rest(ds: List<&2, Bool>) -> List<&2, Bool>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def drop.none(ds: List<&2, Bool>) -> {List.drop(&2, Bool, ds, 0n) == ds : List<&2, Bool>}:
  match ds:
    case Nil{}:
      {==}
    case Con{head1, tail}:
      {==}

# d is the argument i of all, and q those after it
def drop.at(~limits: Cfg.Limits, all: List<&2, Bool>, i: Nat, +d: Bool, +q: List<&2, Bool>, +h: {List.drop(&2, Bool, all, i) == Con{d, q} : List<&2, Bool>}) -> R.P2({List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, {List.drop(&2, Bool, all, 1n+i) == q : List<&2, Bool>}):
  match all i:
    case Nil{} +j:
      K.ff(R.P2({List.get(&2, Bool, Nil{}, j) == Some{d} : Maybe<&2, Bool>}, {List.drop(&2, Bool, Nil{}, 1n+j) == q : List<&2, Bool>}), Equal.cong(List<&2, Bool>, Bool, z => is_con(z), Nil{}, Con{d, q}, h))
    case Con{+a, +r} 0n:
      (Equal.cong(Bool, Maybe<&2, Bool>, z => Some{z}, a, d, Equal.cong(List<&2, Bool>, Bool, z => head(z, d), Con{a, r}, Con{d, q}, h)),
        Equal.trans(List<&2, Bool>, List.drop(&2, Bool, r, 0n), r, q, drop.none(r), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => rest(z), Con{a, r}, Con{d, q}, h)))
    case Con{_, +r} 1n+(+j):
      drop.at(~limits, r, j, d, q, h)

# d is the last one
def drop.last(~limits: Cfg.Limits, all: List<&2, Bool>, i: Nat, +d: Bool, +h: {List.drop(&2, Bool, all, i) == [d] : List<&2, Bool>}) -> {List.length(&2, Bool, all) == 1n+i : Nat}:
  match all:
    case Nil{}:
      Empty.absurd({List.length(&2, Bool, []) == 1n+i : Nat}, {(%h : {\{Nil: Unit; \{Con: f0 => f1 => Empty; \{}}} : List<&2, Bool> -> Type}(_); Unit{}) : Empty})
    case Con{head1, tail}:
      match i:
        case 0n:
          %Equal.sym(List<&2, Bool>, head1 <> tail, [d], h) :
            {List.length(&2, Bool, _) == 1n : Nat}
          {==}
        case 1n+ip:
          (%drop.last(~limits, tail, ip, d, h) : {1n+List.length(&2, Bool, tail) == 1n+_ : Nat}; {==})

# The blocks before the last one
# ------------------------------

# b is the block of the argument j, of the flag d
def Part(~limits: Cfg.Limits, -b: Fl.Block, -j: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World) -> Data:
  Sigma<&2, &2, Bool, d => R.P2({List.get(&2, Bool, all, j) == Some{d} : Maybe<&2, Bool>}, W.Block.made(~limits, b, j, Dr.Def.part(k, d, j, all), cx, lo, w))>

# the blocks bs are those of the first i arguments, the last one first
def Parts(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, i: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World) -> Data:
  match bs i:
    case Nil{} 0n:
      Unit
    case Con{b, bs2} 1n+j:
      R.P2(Part(~limits, b, j, k, all, cx, lo, w), Parts(~limits, bs2, j, k, all, cx, lo, w))
    case _ _:
      Empty

def parts.length(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, i: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, h: Parts(~limits, bs, i, k, all, cx, lo, w)) -> {List.length(&2, Fl.Block, bs) == i : Nat}:
  match bs i:
    case Nil{} 0n:
      {==}
    case Con{+b, +bs2} 1n+(+j):
      (_, q) = h
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Block, bs2), j, parts.length(~limits, bs2, j, k, all, cx, lo, w, q))
    case Nil{} 1n+(+j):
      Empty.absurd({0n == 1n+j : Nat}, h)
    case Con{+b, +bs2} 0n:
      Empty.absurd({1n+List.length(&2, Fl.Block, bs2) == 0n : Nat}, h)

def part.more(~limits: Cfg.Limits, -b: Fl.Block, -j: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, -w2: Dr.World, g: W.World.grows(w, w2), h: Part(~limits, b, j, k, all, cx, lo, w)) -> Part(~limits, b, j, k, all, cx, lo, w2):
  (+d, q) = h
  (e, m) = q
  (d, (e, Wr.block.more(~limits, b, j, Dr.Def.part(k, d, j, all), cx, lo, w, w2, g, m)))

def parts.more(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, i: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, -w2: Dr.World, +g: W.World.grows(w, w2), h: Parts(~limits, bs, i, k, all, cx, lo, w)) -> Parts(~limits, bs, i, k, all, cx, lo, w2):
  match bs i:
    case Nil{} 0n:
      Unit{}
    case Con{+b, +bs2} 1n+(+j):
      (p, q) = h
      (part.more(~limits, b, j, k, all, cx, lo, w, w2, g, p), parts.more(~limits, bs2, j, k, all, cx, lo, w, w2, g, q))
    case Nil{} 1n+_:
      Empty.absurd(Empty, h)
    case Con{_, _} 0n:
      Empty.absurd(Empty, h)

# All of them
# -----------

def last.block(+k: List<&2, Word(8n)>, d: Bool, +i: Nat) -> Fl.Block:
  Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(True{}, k, i, Nil{})}

# r: the blocks before the rounds. i: the last argument
def Start(~limits: Cfg.Limits, r: Dr.Blocks, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -t0: Dr.Tpl) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, Nat, i => Sigma<&2, &2, Bool, d => Sigma<&2, &2, List<&2, Fl.Block>, q =>
        R.P5({List.length(&2, Bool, all) == 1n+i : Nat}, {List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, {bs == Con{last.block(k, d, i), q} : List<&2, Fl.Block>}, Parts(~limits, q, i, k, all, cx, lo, w), W.World.fits(Dr.World.plain(w, None{}), t0, lo))>>>
    case Dr.Blocks{None{}, _, _}:
      Unit

# r: what the template of the argument i gives; q: the arguments after it
def vals.step(~limits: Cfg.Limits, r: Dr.Driven, +q: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, +t0: Dr.Tpl, +d: Bool, +g: {List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, e: {Dr.Tpl.drive(~limits, Dr.Def.part(k, d, i, all), cx, w, h) == r : Dr.Driven}, +f: Wr.Good(w, t0, lo), p: Parts(~limits, bs, i, k, all, cx, lo, w), y: Ru.Driven.fits(r, Dr.Def.part(k, d, i, all), lo, w),
  ih: @+bs2: List<&2, Fl.Block> -> @+w2: Dr.World -> @+h2: Dr.Chooser -> @+f2: Wr.Good(w2, t0, lo) -> @p2: Parts(~limits, bs2, 1n+i, k, all, cx, lo, w2) -> Start(~limits, Dr.Vals.run(~limits, q, 1n+i, k, all, cx, bs2, w2, h2), k, all, cx, lo, t0)) ->
  Start(~limits, Dr.Driven.block(r, c => Dr.Tpl.block(Dr.Def.part(k, d, i, all), Dr.Ctx.fn(cx, i), c), bs, bs2 => w2 => h2 => Dr.Vals.run(~limits, q, 1n+i, k, all, cx, bs2, w2, h2)), k, all, cx, lo, t0):
  match r:
    case Dr.Driven{Some{+c}, +w2, +h2}:
      Ki.p2.use(W.World.fits(w2, Dr.Def.part(k, d, i, all), lo), W.World.grows(w, w2), Start(~limits, Dr.Vals.run(~limits, q, 1n+i, k, all, cx, Con{Dr.Tpl.block(Dr.Def.part(k, d, i, all), Dr.Ctx.fn(cx, i), c), bs}, w2, h2), k, all, cx, lo, t0), y,
        f2 => g2 => ih(Con{Dr.Tpl.block(Dr.Def.part(k, d, i, all), Dr.Ctx.fn(cx, i), c), bs}, w2, h2, Wr.good.any(w2, Dr.Def.part(k, d, i, all), t0, lo, Wr.good.of(w2, Dr.Def.part(k, d, i, all), lo, f2)),
          ((d, (g, (c, (w, (h, (w2, (h2, ({==}, (Wr.good.any(w, t0, Dr.Def.part(k, d, i, all), lo, f), (e, G.grows.refl(w2))))))))))), parts.more(~limits, bs, i, k, all, cx, lo, w, w2, g2, p))))
    case Dr.Driven{None{}, _, _}:
      Unit{}

# ds: the arguments from i on
def vals.run(~limits: Cfg.Limits, ds: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, +t0: Dr.Tpl, +s: {List.drop(&2, Bool, all, i) == ds : List<&2, Bool>}, +f: Wr.Good(w, t0, lo), p: Parts(~limits, bs, i, k, all, cx, lo, w)) -> Start(~limits, Dr.Vals.run(~limits, ds, i, k, all, cx, bs, w, h), k, all, cx, lo, t0):
  match ds:
    case Con{+d, Con{+e, +r}}:
      Ki.p2.use({List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, {List.drop(&2, Bool, all, 1n+i) == Con{e, r} : List<&2, Bool>}, Start(~limits, Dr.Vals.run(~limits, Con{d, Con{e, r}}, i, k, all, cx, bs, w, h), k, all, cx, lo, t0), drop.at(~limits, all, i, d, Con{e, r}, s),
        g => s2 => vals.step(~limits, Dr.Tpl.drive(~limits, Dr.Def.part(k, d, i, all), cx, w, h), Con{e, r}, i, k, all, cx, bs, w, h, lo, t0, d, g, {==}, f, p, Wr.drive.fits(~limits, Dr.Def.part(k, d, i, all), cx, w, h, lo, Wr.good.any(w, t0, Dr.Def.part(k, d, i, all), lo, f)),
          bs2 => w2 => h2 => f2 => p2 => vals.run(~limits, Con{e, r}, 1n+i, k, all, cx, bs2, w2, h2, lo, t0, s2, f2, p2)))
    case Con{+d, Nil{}}:
      Ki.p2.use({List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, {List.drop(&2, Bool, all, 1n+i) == Nil{} : List<&2, Bool>}, Start(~limits, Dr.Vals.run(~limits, [d], i, k, all, cx, bs, w, h), k, all, cx, lo, t0), drop.at(~limits, all, i, d, Nil{}, s),
        g => _ => (i, (d, (bs, (drop.last(~limits, all, i, d, s), (g, ({==}, (p, f))))))))
    case Nil{}:
      Unit{}

# The block of a number
# ---------------------

def part.at(~limits: Cfg.Limits, -x: Fl.Block, -b: Fl.Block, -j: Nat, -u: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, e: {x == b : Fl.Block}, g: {j == u : Nat}, h: Part(~limits, x, j, k, all, cx, lo, w)) -> Part(~limits, b, u, k, all, cx, lo, w):
  %e : Part(~limits, _, u, k, all, cx, lo, w)
  %g : Part(~limits, x, _, k, all, cx, lo, w)
  h

def part.if(~limits: Cfg.Limits, hit: Bool, -x: Fl.Block, +b: Fl.Block, +j: Nat, +u: Nat, -r: Maybe<&2, Fl.Block>, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, q: {Nat.is_eq(j, u) == hit : Bool}, e: {L.at.if(hit, x, z => r) == Some{b} : Maybe<&2, Fl.Block>}, h: Part(~limits, x, j, k, all, cx, lo, w),
  ih: @e: {r == Some{b} : Maybe<&2, Fl.Block>} -> Part(~limits, b, u, k, all, cx, lo, w)) -> Part(~limits, b, u, k, all, cx, lo, w):
  match hit:
    case True{}:
      part.at(~limits, x, b, j, u, k, all, cx, lo, w, Ki.some.inj(Fl.Block, x, b, e), G.nat.eq(j, u, q), h)
    case False{}:
      ih(e)

def part.find(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, i: Nat, +u: Nat, +b: Fl.Block, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, +h: Parts(~limits, bs, i, k, all, cx, lo, w), +e: {L.at(bs, u) == Some{b} : Maybe<&2, Fl.Block>}) -> Part(~limits, b, u, k, all, cx, lo, w):
  match bs i:
    case Nil{} 0n:
      Ki.none.some(Fl.Block, Part(~limits, b, u, k, all, cx, lo, w), b, e)
    case Con{+x, +bs2} 1n+(+j):
      Ki.p2.use(Part(~limits, x, j, k, all, cx, lo, w), Parts(~limits, bs2, j, k, all, cx, lo, w), Part(~limits, b, u, k, all, cx, lo, w), h,
        a => q => part.if(~limits, Nat.is_eq(j, u), x, b, j, u, L.at(bs2, u), k, all, cx, lo, w, {==}, (%parts.length(~limits, bs2, j, k, all, cx, lo, w, q) : {L.at.if(Nat.is_eq(_, u), x, z => L.at(bs2, u)) == Some{b} : Maybe<&2, Fl.Block>}; e), a,
          e2 => part.find(~limits, bs2, j, u, b, k, all, cx, lo, w, q, e2)))
    case Nil{} 1n+_:
      Empty.absurd(Part(~limits, b, u, k, all, cx, lo, w), h)
    case Con{_, _} 0n:
      Empty.absurd(Part(~limits, b, u, k, all, cx, lo, w), h)

# The law
# -------

# what Build knows of the arguments of the def d
def all(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bool>:
  Dr.Info.ds(W.Def.info(~limits, ds, d))

def ctx(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Ctx:
  W.Def.ctx(~limits, ds, Nt.Side.value{}, d)

def own.part(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d0: Bk.Def, -E: D.Env, +u: Nat, +d: Bool, first: W.Values.own(~limits, ds, Mc.name(ds, d0), d0, E), g: {List.get(&2, Bool, all(~limits, ds, d0), u) == Some{d} : Maybe<&2, Bool>}) -> W.Own(E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, Dr.Def.part(Mc.name(ds, d0), d, u, all(~limits, ds, d0))):
  first(u, Dr.Def.part(Mc.name(ds, d0), d, u, all(~limits, ds, d0)), (%Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, all(~limits, ds, d0), u), Some{d}, g) : {D.Value.tpl.of(_, Mc.name(ds, d0), u, all(~limits, ds, d0)) == Some{Dr.Def.part(Mc.name(ds, d0), d, u, all(~limits, ds, d0))} : Maybe<&2, Dr.Tpl>}; {==}))

# the block of the last argument i
def last.done(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d0: Bk.Def, +E: D.Env, +p: Fs.Prog, +i: Nat, +d: Bool, +l: {List.length(&2, Bool, all(~limits, ds, d0)) == 1n+i : Nat}, +g: {List.get(&2, Bool, all(~limits, ds, d0), i) == Some{d} : Maybe<&2, Bool>}, own: W.Own(E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), i}, Dr.Def.part(Mc.name(ds, d0), d, i, all(~limits, ds, d0))), +hi: {D.Info.of(~limits, D.Env.book(E), Mc.name(ds, d0)) == Some{W.Def.info(~limits, ds, d0)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), Mc.name(ds, d0)) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E)) ->
  W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), i}, last.block(Mc.name(ds, d0), d, i)):
  (Dr.Def.part(Mc.name(ds, d0), d, i, all(~limits, ds, d0)), (Fa.Val.code(True{}, Mc.name(ds, d0), i, Nil{}), ((own, Equal.cong(Nat, Fl.Block, n => Fl.Block{Nt.Fn.value(Mc.name(ds, d0), i), Fl.Way.fun{d}, n, Fa.Val.code(True{}, Mc.name(ds, d0), i, Nil{})}, 1n+i, Dr.Tpl.count(Dr.Def.part(Mc.name(ds, d0), d, i, all(~limits, ds, d0))),
      Equal.sym(Nat, Dr.Tpl.count(Dr.Def.part(Mc.name(ds, d0), d, i, all(~limits, ds, d0))), 1n+i, Equal.cong(Dr.Tab, Nat, z => Dr.Tab.vals(z), Dr.Tab.args(1n+i), Ml.tab(i), Go.args.tab(1n+i))))),
    Ml.last.right(~limits, E, all(~limits, ds, d0), Mc.name(ds, d0), d, i, W.Def.code(ds, d0), p, Nil{}, hd, Equal.trans(List<&2, Bool>, Fc.Info.args(D.Info.of(~limits, D.Env.book(E), Mc.name(ds, d0))), Fc.Info.args(Some{W.Def.info(~limits, ds, d0)}), all(~limits, ds, d0),
      Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, m => Fc.Info.args(m), D.Info.of(~limits, D.Env.book(E), Mc.name(ds, d0)), Some{W.Def.info(~limits, ds, d0)}, hi), Ma.ds.args(W.Def.info(~limits, ds, d0))), g, l, calls))))

# the block of an argument before the last one
def part.done(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d0: Bk.Def, +E: D.Env, +p: Fs.Prog, +w0: Dr.World, +w: Dr.World, +u: Nat, +b: Fl.Block, gr: W.World.grows(w0, w), own: W.Todos.own(W.World.todos(w), ctx(~limits, ds, d0), E), cm: W.Ctx.made(~limits, ctx(~limits, ds, d0), E), h: Part(~limits, b, u, Mc.name(ds, d0), all(~limits, ds, d0), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), w0),
  first: W.Values.own(~limits, ds, Mc.name(ds, d0), d0, E), calls: W.Entries(E)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, b):
  (+d, q) = h
  (+g, m) = q
  Mr.made.done(~limits, b, u, Dr.Def.part(Mc.name(ds, d0), d, u, all(~limits, ds, d0)), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), w, E, Wr.block.more(~limits, b, u, Dr.Def.part(Mc.name(ds, d0), d, u, all(~limits, ds, d0)), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), w0, w, gr, m), {==}, cm, own, calls, own.part(~limits, ds, d0, E, u, d, first, g), p)

# the block u of the first ones: q, then the last argument's
def first.if(~limits: Cfg.Limits, hit: Bool, +ds: List<&2, Bk.Def>, +d0: Bk.Def, +E: D.Env, +p: Fs.Prog, +w0: Dr.World, +w: Dr.World, +i: Nat, +d: Bool, +q: List<&2, Fl.Block>, +u: Nat, +b: Fl.Block, gr: W.World.grows(w0, w), own: W.Todos.own(W.World.todos(w), ctx(~limits, ds, d0), E), cm: W.Ctx.made(~limits, ctx(~limits, ds, d0), E),
  +l: {List.length(&2, Bool, all(~limits, ds, d0)) == 1n+i : Nat}, +g: {List.get(&2, Bool, all(~limits, ds, d0), i) == Some{d} : Maybe<&2, Bool>}, ps: Parts(~limits, q, i, Mc.name(ds, d0), all(~limits, ds, d0), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), w0), hi: {D.Info.of(~limits, D.Env.book(E), Mc.name(ds, d0)) == Some{W.Def.info(~limits, ds, d0)} : Maybe<&2, Fc.Info>}, hd: {Cd.Def.find(D.Env.defs(E), Mc.name(ds, d0)) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}, eq: {Nat.is_eq(i, u) == hit : Bool}, e: {L.at.if(hit, last.block(Mc.name(ds, d0), d, i), z => L.at(q, u)) == Some{b} : Maybe<&2, Fl.Block>},
  first: W.Values.own(~limits, ds, Mc.name(ds, d0), d0, E), calls: W.Entries(E)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, b):
  match hit:
    case True{}:
      %Ki.some.inj(Fl.Block, last.block(Mc.name(ds, d0), d, i), b, e) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, _)
      %G.nat.eq(i, u, eq) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), _}, last.block(Mc.name(ds, d0), d, i))
      last.done(~limits, ds, d0, E, p, i, d, l, g, own.part(~limits, ds, d0, E, i, d, first, g), hi, hd, calls)
    case False{}:
      part.done(~limits, ds, d0, E, p, w0, w, u, b, gr, own, cm, part.find(~limits, q, i, u, b, Mc.name(ds, d0), all(~limits, ds, d0), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), w0, ps, e), first, calls)

# r: the blocks before the rounds; t0: any template
def values.of(~limits: Cfg.Limits, r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d0: Bk.Def, +z: Nat, +t0: Dr.Tpl, s: Start(~limits, r, Mc.name(ds, d0), all(~limits, ds, d0), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), t0), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +e: {Dr.Rounds.run(~limits, Dr.Drive.depth(z), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), r) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env,
  +cm: W.Ctx.made(~limits, ctx(~limits, ds, d0), E), +own: W.Todos.own(W.World.todos(w), ctx(~limits, ds, d0), E), +hi: {D.Info.of(~limits, D.Env.book(E), Mc.name(ds, d0)) == Some{W.Def.info(~limits, ds, d0)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), Mc.name(ds, d0)) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}, first: W.Values.own(~limits, ds, Mc.name(ds, d0), d0, E), calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, b):
  match r:
    case Dr.Blocks{Some{+bs0}, +w0, +h0}:
      (+i, s1) = s
      (+d, s2) = s1
      (+q, s3) = s2
      (+l, s4) = s3
      (+g, s5) = s4
      (+eb, s6) = s5
      (+ps, f) = s6
      +n = {parts.length(~limits, q, i, Mc.name(ds, d0), all(~limits, ds, d0), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), w0, ps) : {List.length(&2, Fl.Block, q) == i : Nat}}
      Mr.rounds.done(~limits, Dr.Drive.depth(z), ctx(~limits, ds, d0), List.length(&2, Bool, all(~limits, ds, d0)), bs0, w0, h0, t0, f, bs, w, h, e,
        (%Equal.sym(List<&2, Fl.Block>, bs0, Con{last.block(Mc.name(ds, d0), d, i), q}, eb) : {List.length(&2, Fl.Block, _) == List.length(&2, Bool, all(~limits, ds, d0)) : Nat}; Equal.trans(Nat, 1n+List.length(&2, Fl.Block, q), 1n+i, List.length(&2, Bool, all(~limits, ds, d0)), Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Fl.Block, q), i, n), Equal.sym(Nat, List.length(&2, Bool, all(~limits, ds, d0)), 1n+i, l))),
        E, {==}, cm, own, calls, p, u, b, has,
        gr => e2 => calls2 => first.if(~limits, Nat.is_eq(i, u), ds, d0, E, p, w0, w, i, d, q, u, b, gr, own, cm, l, g, ps, hi, hd, {==},
          (%n : {L.at.if(Nat.is_eq(_, u), last.block(Mc.name(ds, d0), d, i), y => L.at(q, u)) == Some{b} : Maybe<&2, Fl.Block>}; (%eb : {L.at(_, u) == Some{b} : Maybe<&2, Fl.Block>}; e2)), first, calls2))
    case Dr.Blocks{None{}, +w0, +h0}:
      Mc.blocks.no(W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, b), w0, h0, bs, w, h, e)

def values.known(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d0: Bk.Def, kn: R.P2(W.Def.at(ds, k, d0), Na.Known(~limits, ds, k, d0)), +o: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +e: {Dr.Def.values(~limits, W.Def.code(ds, d0), W.Def.info(~limits, ds, d0), ctx(~limits, ds, d0), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env, +book: {D.Env.book(E) == ds : List<&2, Bk.Def>}, own: W.Todos.own(W.World.todos(w), ctx(~limits, ds, d0), E), first: W.Values.own(~limits, ds, k, d0, E), calls: W.Entries(E),
  +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, k, u}, b):
  (at, kn1) = kn
  (+n, kn2) = kn1
  (hi, hd) = kn2
  +sb = Equal.sym(List<&2, Bk.Def>, D.Env.book(E), ds, book)
  %Equal.sym(List<&2, Word(8n)>, k, Mc.name(ds, d0), n) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, _, u}, b)
  values.of(~limits, Dr.Vals.run(~limits, all(~limits, ds, d0), 0n, Mc.name(ds, d0), all(~limits, ds, d0), ctx(~limits, ds, d0), Nil{}, Dr.Def.world(List.length(&2, Bool, all(~limits, ds, d0)), z), Dr.Chooser{o, Nil{}}), ds, d0, z, Dr.Def.part(Mc.name(ds, d0), False{}, 0n, all(~limits, ds, d0)),
    vals.run(~limits, all(~limits, ds, d0), 0n, Mc.name(ds, d0), all(~limits, ds, d0), ctx(~limits, ds, d0), Nil{}, Dr.Def.world(List.length(&2, Bool, all(~limits, ds, d0)), z), Dr.Chooser{o, Nil{}}, List.length(&2, Bool, all(~limits, ds, d0)), Dr.Def.part(Mc.name(ds, d0), False{}, 0n, all(~limits, ds, d0)), drop.none(all(~limits, ds, d0)), (Vn.nat.same(List.length(&2, Bool, all(~limits, ds, d0))), (Unit{}, Unit{})), Unit{}), bs, w, h, e, E,
    (k, (d0, (Nt.Side.value{}, (Mc.own.loop(~limits, D.Env.book(E), d0), ((%sb : W.Def.at(_, k, d0); at), Equal.cong(List<&2, Bk.Def>, Dr.Ctx, y => W.Def.ctx(~limits, y, Nt.Side.value{}, d0), ds, D.Env.book(E), sb)))))), own,
    (%n : {D.Info.of(~limits, D.Env.book(E), _) == Some{W.Def.info(~limits, ds, d0)} : Maybe<&2, Fc.Info>}; (%sb : {D.Info.of(~limits, _, k) == Some{W.Def.info(~limits, ds, d0)} : Maybe<&2, Fc.Info>}; hi)),
    (%n : {Cd.Def.find(D.Env.defs(E), _) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}; (%sb : {Cd.Def.find(Bw.Book.made(_), k) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}; hd)),
    (%n : W.Values.own(~limits, ds, _, d0, E); first), calls, p, u, b, has)

def W.values.ok(limits, ds, k, d, at, o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has):
  values.known(~limits, ds, k, d, Na.known.at(~limits, ds, k, d, at), o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has)
