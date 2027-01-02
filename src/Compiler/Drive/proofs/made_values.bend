# Drive: law values.ok
# ====================
#
# Block u, for each argument of the def but the last one, has the code of Dr.Def.part; the
# block of the last argument goes to the calls of the def (made_last.bend). The other blocks
# come from the rounds (made_rounds.bend).

import Base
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

def drop.none(ds: List<&2, Bool>) -> {List.drop(&2, Bool, ds, 0n) == ds : List<&2, Bool>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# The law
# -------

# what Build knows of the arguments of the def d
def all(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bool>:
  Dr.Info.ds(W.Def.info(ds, d))

# d is the argument i of all, and q those after it
def drop.at(all: List<&2, Bool>, i: Nat, +d: Bool, +q: List<&2, Bool>, +h: {List.drop(&2, Bool, all, i) == Con{d, q} : List<&2, Bool>}) -> R.P2({List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, {List.drop(&2, Bool, all, 1n+i) == q : List<&2, Bool>}):
  match all i:
    case Nil{} +j:
      K.ff(R.P2({List.get(&2, Bool, all, j) == Some{d} : Maybe<&2, Bool>}, {List.drop(&2, Bool, all, 1n+j) == q : List<&2, Bool>}), Equal.cong(List<&2, Bool>, Bool, z => {\{Nil: False{}; \{Con: _ => _ => True{}; \{}}} : @ds2: List<&2, Bool> -> Bool}(z), all, Con{d, q}, h))
    case Con{+a, +r} 0n:
      (Equal.cong(Bool, Maybe<&2, Bool>, z => Some{z}, a, d, Equal.cong(List<&2, Bool>, Bool, z => {\{Nil: d; \{Con: e => _ => e; \{}}} : @ds3: List<&2, Bool> -> Bool}(z), all, Con{d, q}, h)),
        Equal.trans(List<&2, Bool>, List.drop(&2, Bool, r, 0n), r, q, drop.none(r), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => {\{Nil: Nil{}; \{Con: _ => r2 => r2; \{}}} : @ds4: List<&2, Bool> -> List<&2, Bool>}(z), all, Con{d, q}, h)))
    case Con{_, +r} 1n+(+j):
      drop.at(r, j, d, q, h)

# d is the last one
def drop.last(all: List<&2, Bool>, i: Nat, +d: Bool, +h: {List.drop(&2, Bool, all, i) == [d] : List<&2, Bool>}) -> {List.length(&2, Bool, all) == 1n+i : Nat}:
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
          (%drop.last(tail, ip, d, h) : {1n+List.length(&2, Bool, tail) == 1n+_ : Nat}; {==})

# The blocks before the last one
# ------------------------------

# b is the block of the argument j, of the flag d
def Part(-b: Fl.Block, -j: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World) -> Data:
  Sigma<&2, &2, Bool, d => R.P2({List.get(&2, Bool, all, j) == Some{d} : Maybe<&2, Bool>}, W.Block.made(b, j, Dr.Def.part(k, d, j, all), cx, lo, w))>

# the blocks bs are those of the first i arguments, the last one first
def Parts(bs: List<&2, Fl.Block>, i: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World) -> Data:
  match bs i:
    case Nil{} 0n:
      Unit
    case Con{b, bs2} 1n+j:
      R.P2(Part(b, j, k, all, cx, lo, w), Parts(bs2, j, k, all, cx, lo, w))
    case _ _:
      Empty

def parts.length(bs: List<&2, Fl.Block>, i: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, h: Parts(bs, i, k, all, cx, lo, w)) -> {List.length(&2, Fl.Block, bs) == i : Nat}:
  match bs i:
    case Nil{} 0n:
      {==}
    case Con{_, +bs2} 1n+(+j):
      (_, q) = h
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Block, bs2), j, parts.length(bs2, j, k, all, cx, lo, w, q))
    case Nil{} 1n+(+j):
      Empty.absurd({0n == 1n+j : Nat}, h)
    case Con{_, +bs2} 0n:
      Empty.absurd({1n+List.length(&2, Fl.Block, bs2) == 0n : Nat}, h)

def parts.more(bs: List<&2, Fl.Block>, i: Nat, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, -w2: Dr.World, +g: W.World.grows(w, w2), h: Parts(bs, i, k, all, cx, lo, w)) -> Parts(bs, i, k, all, cx, lo, w2):
  match bs i:
    case Nil{} 0n:
      Unit{}
    case Con{+b, +bs2} 1n+(+j):
      (p, q) = h
      ({\{Tuple: +d => \{Tuple: e => m => (d, (e, Wr.block.more(b, j, Dr.Def.part(k, d, j, all), cx, lo, w, w2, g, m))); \{}}; \{}} : @h2: Part(b, j, k, all, cx, lo, w) -> Part(b, j, k, all, cx, lo, w2)}(p), parts.more(bs2, j, k, all, cx, lo, w, w2, g, q))
    case Nil{} 1n+_:
      Empty.absurd(Empty, h)
    case Con{_, _} 0n:
      Empty.absurd(Empty, h)

# All of them
# -----------

def last.block(+k: List<&2, Word(8n)>, d: Bool, +i: Nat) -> Fl.Block:
  Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(True{}, k, i, Nil{})}

# r: the blocks before the rounds. i: the last argument
def Start(r: Dr.Blocks, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -t0: Dr.Tpl) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, Nat, i => Sigma<&2, &2, Bool, d => Sigma<&2, &2, List<&2, Fl.Block>, q =>
        R.P5({List.length(&2, Bool, all) == 1n+i : Nat}, {List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, {bs == Con{last.block(k, d, i), q} : List<&2, Fl.Block>}, Parts(q, i, k, all, cx, lo, w), W.World.fits(Dr.World.plain(w, None{}), t0, lo))>>>
    case Dr.Blocks{None{}, _, _}:
      Unit

# ds: the arguments from i on
def vals.run(ds: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, +t0: Dr.Tpl, +s: {List.drop(&2, Bool, all, i) == ds : List<&2, Bool>}, +f: Wr.Good(w, t0, lo), p: Parts(bs, i, k, all, cx, lo, w)) -> Start(Dr.Vals.run(ds, i, k, all, cx, bs, w, h), k, all, cx, lo, t0):
  match ds:
    case Con{+d, Con{+e, +r}}:
      Ki.p2.use({List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, {List.drop(&2, Bool, all, 1n+i) == Con{e, r} : List<&2, Bool>}, Start(Dr.Vals.run(ds, i, k, all, cx, bs, w, h), k, all, cx, lo, t0), drop.at(all, i, d, Con{e, r}, s),
        g => s2 => {\{Dr.Driven: \{Some: +c => +w22 => +h22 => e2 => y2 => Ki.p2.use(W.World.fits(w22, Dr.Def.part(k, d, i, all), lo), W.World.grows(w, w22), Start(Dr.Vals.run(Con{e, r}, 1n+i, k, all, cx, Con{Dr.Tpl.block(Dr.Def.part(k, d, i, all), Dr.Ctx.fn(cx, i), c), bs}, w22, h22), k, all, cx, lo, t0), y2, f22 => g2 => vals.run(Con{e, r}, 1n+i, k, all, cx, Con{Dr.Tpl.block(Dr.Def.part(k, d, i, all), Dr.Ctx.fn(cx, i), c), bs}, w22, h22, lo, t0, s2, Wr.good.any(w22, Dr.Def.part(k, d, i, all), t0, lo, Wr.good.of(w22, Dr.Def.part(k, d, i, all), lo, f22)), ((d, (g, (c, (w, (h, (w22, (h22, ({==}, (Wr.good.any(w, t0, Dr.Def.part(k, d, i, all), lo, f), (e2, G.grows.refl(w22))))))))))), parts.more(bs, i, k, all, cx, lo, w, w22, g2, p)))); \{None: _ => _ => e2 => y2 => Unit{}; \{}}}; \{}} : @r2: Dr.Driven -> @e2: {Dr.Tpl.drive(Dr.Def.part(k, d, i, all), cx, w, h) == r2 : Dr.Driven} -> @y2: Ru.Driven.fits(r2, Dr.Def.part(k, d, i, all), lo, w) -> Start(Dr.Driven.block(r2, c2 => Dr.Tpl.block(Dr.Def.part(k, d, i, all), Dr.Ctx.fn(cx, i), c2), bs, bs23 => w23 => h23 => Dr.Vals.run(Con{e, r}, 1n+i, k, all, cx, bs23, w23, h23)), k, all, cx, lo, t0)}(Dr.Tpl.drive(Dr.Def.part(k, d, i, all), cx, w, h), {==}, Wr.drive.fits(Dr.Def.part(k, d, i, all), cx, w, h, lo, Wr.good.any(w, t0, Dr.Def.part(k, d, i, all), lo, f))))
    case Con{+d, Nil{}}:
      Ki.p2.use({List.get(&2, Bool, all, i) == Some{d} : Maybe<&2, Bool>}, {List.drop(&2, Bool, all, 1n+i) == Nil{} : List<&2, Bool>}, Start(Dr.Vals.run([d], i, k, all, cx, bs, w, h), k, all, cx, lo, t0), drop.at(all, i, d, Nil{}, s),
        g => _ => (i, (d, (bs, (drop.last(all, i, d, s), (g, ({==}, (p, f))))))))
    case Nil{}:
      Unit{}

def part.find(bs: List<&2, Fl.Block>, i: Nat, +u: Nat, +b: Fl.Block, -k: List<&2, Word(8n)>, -all: List<&2, Bool>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, +h: Parts(bs, i, k, all, cx, lo, w), +e: {L.at(bs, u) == Some{b} : Maybe<&2, Fl.Block>}) -> Part(b, u, k, all, cx, lo, w):
  match bs i:
    case Nil{} 0n:
      Ki.none.some(Fl.Block, Part(b, u, k, all, cx, lo, w), b, e)
    case Con{+x, +bs2} 1n+(+j):
      Ki.p2.use(Part(x, j, k, all, cx, lo, w), Parts(bs2, j, k, all, cx, lo, w), Part(b, u, k, all, cx, lo, w), h,
        a => q => {\{True: q2 => e3 => ih2 => (%Ki.some.inj(Fl.Block, x, b, e3) : Part(_, u, k, all, cx, lo, w); %G.nat.eq(j, u, q2) : Part(x, _, k, all, cx, lo, w); a); \{False: q2 => e3 => ih2 => ih2(e3); \{}}} : @hit2: Bool -> @q2: {Nat.is_eq(j, u) == hit2 : Bool} -> @e3: {L.at.if(hit2, x, z2 => L.at(bs2, u)) == Some{b} : Maybe<&2, Fl.Block>} -> @ih2: (@e3: {L.at(bs2, u) == Some{b} : Maybe<&2, Fl.Block>} -> Part(b, u, k, all, cx, lo, w)) -> Part(b, u, k, all, cx, lo, w)}(Nat.is_eq(j, u), {==}, (%parts.length(bs2, j, k, all, cx, lo, w, q) : {L.at.if(Nat.is_eq(_, u), x, z => L.at(bs2, u)) == Some{b} : Maybe<&2, Fl.Block>}; e), e2 => part.find(bs2, j, u, b, k, all, cx, lo, w, q, e2)))
    case Nil{} 1n+_:
      Empty.absurd(Part(b, u, k, all, cx, lo, w), h)
    case Con{_, _} 0n:
      Empty.absurd(Part(b, u, k, all, cx, lo, w), h)

def ctx(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Ctx:
  W.Def.ctx(ds, Nt.Side.value{}, d)

def own.part(+ds: List<&2, Bk.Def>, +d0: Bk.Def, -E: D.Env, +u: Nat, +d: Bool, first: W.Values.own(ds, Mc.name(ds, d0), d0, E), g: {List.get(&2, Bool, all(ds, d0), u) == Some{d} : Maybe<&2, Bool>}) -> W.Own(E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, Dr.Def.part(Mc.name(ds, d0), d, u, all(ds, d0))):
  first(u, Dr.Def.part(Mc.name(ds, d0), d, u, all(ds, d0)), (%Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, all(ds, d0), u), Some{d}, g) : {D.Value.tpl.of(_, Mc.name(ds, d0), u, all(ds, d0)) == Some{Dr.Def.part(Mc.name(ds, d0), d, u, all(ds, d0))} : Maybe<&2, Dr.Tpl>}; {==}))

# the block of the last argument i
def last.done(+ds: List<&2, Bk.Def>, +d0: Bk.Def, +E: D.Env, +p: Fs.Prog, +i: Nat, +d: Bool, +l: {List.length(&2, Bool, all(ds, d0)) == 1n+i : Nat}, +g: {List.get(&2, Bool, all(ds, d0), i) == Some{d} : Maybe<&2, Bool>}, own: W.Own(E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), i}, Dr.Def.part(Mc.name(ds, d0), d, i, all(ds, d0))), +hi: {D.Info.of(D.Env.book(E), Mc.name(ds, d0)) == Some{W.Def.info(ds, d0)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), Mc.name(ds, d0)) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E)) ->
  W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), i}, last.block(Mc.name(ds, d0), d, i)):
  (Dr.Def.part(Mc.name(ds, d0), d, i, all(ds, d0)), (Fa.Val.code(True{}, Mc.name(ds, d0), i, Nil{}), ((own, Equal.cong(Nat, Fl.Block, n => Fl.Block{Nt.Fn.value(Mc.name(ds, d0), i), Fl.Way.fun{d}, n, Fa.Val.code(True{}, Mc.name(ds, d0), i, Nil{})}, 1n+i, Dr.Tpl.count(Dr.Def.part(Mc.name(ds, d0), d, i, all(ds, d0))),
      Equal.sym(Nat, Dr.Tpl.count(Dr.Def.part(Mc.name(ds, d0), d, i, all(ds, d0))), 1n+i, Equal.cong(Dr.Tab, Nat, z => Dr.Tab.vals(z), Dr.Tab.args(1n+i), Ml.tab(i), Go.args.tab(1n+i))))),
    Ml.last.right(E, all(ds, d0), Mc.name(ds, d0), d, i, W.Def.code(ds, d0), p, Nil{}, hd, Equal.trans(List<&2, Bool>, Fc.Info.args(D.Info.of(D.Env.book(E), Mc.name(ds, d0))), Fc.Info.args(Some{W.Def.info(ds, d0)}), all(ds, d0),
      Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, m => Fc.Info.args(m), D.Info.of(D.Env.book(E), Mc.name(ds, d0)), Some{W.Def.info(ds, d0)}, hi), Ma.ds.args(W.Def.info(ds, d0))), g, l, calls))))

# the block of an argument before the last one
def part.done(+ds: List<&2, Bk.Def>, +d0: Bk.Def, +E: D.Env, +p: Fs.Prog, +w0: Dr.World, +w: Dr.World, +u: Nat, +b: Fl.Block, gr: W.World.grows(w0, w), own: W.Todos.own(W.World.todos(w), ctx(ds, d0), E), cm: W.Ctx.made(ctx(ds, d0), E), h: Part(b, u, Mc.name(ds, d0), all(ds, d0), ctx(ds, d0), List.length(&2, Bool, all(ds, d0)), w0),
  first: W.Values.own(ds, Mc.name(ds, d0), d0, E), calls: W.Entries(E)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, b):
  (+d, q) = h
  (+g, m) = q
  Mr.made.done(b, u, Dr.Def.part(Mc.name(ds, d0), d, u, all(ds, d0)), ctx(ds, d0), List.length(&2, Bool, all(ds, d0)), w, E, Wr.block.more(b, u, Dr.Def.part(Mc.name(ds, d0), d, u, all(ds, d0)), ctx(ds, d0), List.length(&2, Bool, all(ds, d0)), w0, w, gr, m), {==}, cm, own, calls, own.part(ds, d0, E, u, d, first, g), p)

# r: the blocks before the rounds; t0: any template
def values.of(r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d0: Bk.Def, +z: Nat, +t0: Dr.Tpl, s: Start(r, Mc.name(ds, d0), all(ds, d0), ctx(ds, d0), List.length(&2, Bool, all(ds, d0)), t0), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +e: {Dr.Rounds.run(Dr.Drive.depth(z), ctx(ds, d0), List.length(&2, Bool, all(ds, d0)), r) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env,
  +cm: W.Ctx.made(ctx(ds, d0), E), +own: W.Todos.own(W.World.todos(w), ctx(ds, d0), E), +hi: {D.Info.of(D.Env.book(E), Mc.name(ds, d0)) == Some{W.Def.info(ds, d0)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), Mc.name(ds, d0)) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}, first: W.Values.own(ds, Mc.name(ds, d0), d0, E), calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, b):
  match r:
    case Dr.Blocks{Some{+bs0}, +w0, +h0}:
      (+i, s1) = s
      (+d, s2) = s1
      (+q, s3) = s2
      (+l, s4) = s3
      (+g, s5) = s4
      (+eb, s6) = s5
      (+ps, f) = s6
      +n = {parts.length(q, i, Mc.name(ds, d0), all(ds, d0), ctx(ds, d0), List.length(&2, Bool, all(ds, d0)), w0, ps) : {List.length(&2, Fl.Block, q) == i : Nat}}
      Mr.rounds.done(Dr.Drive.depth(z), ctx(ds, d0), List.length(&2, Bool, all(ds, d0)), bs0, w0, h0, t0, f, bs, w, h, e,
        (%Equal.sym(List<&2, Fl.Block>, bs0, Con{last.block(Mc.name(ds, d0), d, i), q}, eb) : {List.length(&2, Fl.Block, _) == List.length(&2, Bool, all(ds, d0)) : Nat}; Equal.trans(Nat, 1n+List.length(&2, Fl.Block, q), 1n+i, List.length(&2, Bool, all(ds, d0)), Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Fl.Block, q), i, n), Equal.sym(Nat, List.length(&2, Bool, all(ds, d0)), 1n+i, l))),
        E, {==}, cm, own, calls, p, u, b, has,
        gr => e2 => calls2 => {\{True: eq2 => e3 => (%Ki.some.inj(Fl.Block, last.block(Mc.name(ds, d0), d, i), b, e3) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, _); %G.nat.eq(i, u, eq2) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), _}, last.block(Mc.name(ds, d0), d, i)); last.done(ds, d0, E, p, i, d, l, g, own.part(ds, d0, E, i, d, first, g), hi, hd, calls2)); \{False: eq2 => e3 => part.done(ds, d0, E, p, w0, w, u, b, gr, own, cm, part.find(q, i, u, b, Mc.name(ds, d0), all(ds, d0), ctx(ds, d0), List.length(&2, Bool, all(ds, d0)), w0, ps, e3), first, calls2); \{}}} : @hit2: Bool -> @eq2: {Nat.is_eq(i, u) == hit2 : Bool} -> @e3: {L.at.if(hit2, last.block(Mc.name(ds, d0), d, i), z2 => L.at(q, u)) == Some{b} : Maybe<&2, Fl.Block>} -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, b)}(Nat.is_eq(i, u), {==}, (%n : {L.at.if(Nat.is_eq(_, u), last.block(Mc.name(ds, d0), d, i), y => L.at(q, u)) == Some{b} : Maybe<&2, Fl.Block>}; (%eb : {L.at(_, u) == Some{b} : Maybe<&2, Fl.Block>}; e2))))
    case Dr.Blocks{None{}, +w0, +h0}:
      Mc.blocks.no(W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, Mc.name(ds, d0), u}, b), w0, h0, bs, w, h, e)

def values.known(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d0: Bk.Def, kn: R.P2(W.Def.at(ds, k, d0), Na.Known(ds, k, d0)), +o: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +e: {Dr.Def.values(W.Def.code(ds, d0), W.Def.info(ds, d0), ctx(ds, d0), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env, +book: {D.Env.book(E) == ds : List<&2, Bk.Def>}, own: W.Todos.own(W.World.todos(w), ctx(ds, d0), E), first: W.Values.own(ds, k, d0, E), calls: W.Entries(E),
  +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, k, u}, b):
  (at, kn1) = kn
  (+n, kn2) = kn1
  (hi, hd) = kn2
  +sb = Equal.sym(List<&2, Bk.Def>, D.Env.book(E), ds, book)
  %Equal.sym(List<&2, Word(8n)>, k, Mc.name(ds, d0), n) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, _, u}, b)
  values.of(Dr.Vals.run(all(ds, d0), 0n, Mc.name(ds, d0), all(ds, d0), ctx(ds, d0), Nil{}, Dr.Def.world(List.length(&2, Bool, all(ds, d0)), z), Dr.Chooser{o, Nil{}}), ds, d0, z, Dr.Def.part(Mc.name(ds, d0), False{}, 0n, all(ds, d0)),
    vals.run(all(ds, d0), 0n, Mc.name(ds, d0), all(ds, d0), ctx(ds, d0), Nil{}, Dr.Def.world(List.length(&2, Bool, all(ds, d0)), z), Dr.Chooser{o, Nil{}}, List.length(&2, Bool, all(ds, d0)), Dr.Def.part(Mc.name(ds, d0), False{}, 0n, all(ds, d0)), drop.none(all(ds, d0)), (Vn.nat.same(List.length(&2, Bool, all(ds, d0))), (Unit{}, Unit{})), Unit{}), bs, w, h, e, E,
    (k, (d0, (Nt.Side.value{}, (Mc.own.loop(D.Env.book(E), d0), ((%sb : W.Def.at(_, k, d0); at), Equal.cong(List<&2, Bk.Def>, Dr.Ctx, y => W.Def.ctx(y, Nt.Side.value{}, d0), ds, D.Env.book(E), sb)))))), own,
    (%n : {D.Info.of(D.Env.book(E), _) == Some{W.Def.info(ds, d0)} : Maybe<&2, Fc.Info>}; (%sb : {D.Info.of(_, k) == Some{W.Def.info(ds, d0)} : Maybe<&2, Fc.Info>}; hi)),
    (%n : {Cd.Def.find(D.Env.defs(E), _) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}; (%sb : {Cd.Def.find(Bw.Book.made(_), k) == Some{W.Def.code(ds, d0)} : Maybe<&2, Cd.Def>}; hd)),
    (%n : W.Values.own(ds, _, d0, E); first), calls, p, u, b, has)

def W.values.ok(ds, k, d, at, o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has):
  values.known(ds, k, d, Na.known.at(ds, k, d, at), o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has)
