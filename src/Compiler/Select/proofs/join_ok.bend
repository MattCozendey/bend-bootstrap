# selection: a program whose homes are joined is well formed
# ==========================================================
#
# It has the names of p, its jumps go to the same blocks, and a joined block fits in the room that
# Select looks at. So the laws of raw_spec.bend are true of it. It asks for no more words than p
# does, or than this room.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Link/spec.bend as Ls
import ../impl.bend as Sl
import ./join_blocks.bend as Jb
import ./join_jumps.bend as Jj
import ./join_spec.bend as J
import ./raw_spec.bend as Rs
import ./source.bend as So
import ./spec.bend as Ss

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# The functions
# -------------

def parts.source(ps: Pts()) -> {Rs.Parts.sel(J.Parts.join(ps)) == Ss.Parts.native(ps) : List<&2, Nt.Part>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Equal.cong(List<&2, Nt.Part>, List<&2, Nt.Part>, x => Con{Nt.Part{h, Sl.Home.funs(bs)}, x}, Rs.Parts.sel(J.Parts.join(rest)), Ss.Parts.native(rest), parts.source(rest))

# LAW: the functions of p are those of p joined, whose blocks are taken as they are
def source(p: Fs.Prog) -> {Rs.Prog.sel(J.Prog.join(p)) == Ss.Prog.source(p) : Ls.Source}:
  match p:
    case Fs.Prog{+st, +ps}:
      So.source.same(Rs.Prog.sel(J.Prog.join(Fs.Prog{st, ps})), Ss.Prog.source(Fs.Prog{st, ps}), ({==}, ({==}, parts.source(ps))))

# Names
# -----

def each.of(as: Bls(), bs: Bls(), +p: Fs.Prog, +h: Nt.Home, +u: Nat, e: Jb.Each(p, as, bs), +n: T(Fs.Blocks.are_of(as, h, u))) -> T(Fs.Blocks.are_of(bs, h, u)):
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+b, +s}:
      Empty.absurd(T(Fs.Blocks.are_of(Con{b, s}, h, u)), e)
    case Con{+a, +r} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = e
      (m, _) = x
      +f = Nt.Home.fn(h, u)
      K.and.i(Fl.Block.is_at(b, f), Fs.Blocks.are_of(s, h, 1n+u), (%Jb.is.same(a, b, f, m) : T(_); K.and.l(Fl.Block.is_at(a, f), Fs.Blocks.are_of(r, h, 1n+u), n)),
        each.of(r, s, p, h, 1n+u, y, K.and.r(Fl.Block.is_at(a, f), Fs.Blocks.are_of(r, h, 1n+u), n)))

def home.of(+bs: Bls(), +h: Nt.Home, +n: T(Fs.Blocks.are_of(bs, h, 0n))) -> T(Fs.Blocks.are_of(Sl.Home.blocks(bs), h, 0n)):
  +p = {Fs.Prog{Nil{}, [Fs.Part{h, bs}]} : Fs.Prog}
  each.of(bs, Sl.Home.blocks(bs), p, h, 0n, Jb.home.each(bs, p, h, n, Inl{({==}, {==})}), n)

def has.same(ps: Pts(), +h: Nt.Home) -> {Fs.Parts.has(ps, h) == Fs.Parts.has(J.Parts.join(ps), h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Nt.Home.is_eq(g, h), x), Fs.Parts.has(rest, h), Fs.Parts.has(J.Parts.join(rest), h), has.same(rest, h))

def parts.named(ps: Pts(), +n: T(Fs.Parts.are_named(ps))) -> T(Fs.Parts.are_named(J.Parts.join(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +a = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +b = Bool.not(Fs.Parts.has(J.Parts.join(rest), h))
      K.and.i(Bool.and(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.blocks(bs), h, 0n)), Fs.Parts.are_named(J.Parts.join(rest)),
        K.and.i(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.blocks(bs), h, 0n), (%has.same(rest, h) : T(Bool.and(a, Bool.not(_))); Jb.named.two(h, bs, rest, n)), home.of(bs, h, Jb.named.of(h, bs, rest, n))),
        parts.named(rest, Jb.named.rest(h, bs, rest, n)))

# Jumps
# -----

def takes.join(b: Fl.Block, +h: Nt.Home, +all: Bls(), +n: Nat) -> {Fs.Block.takes(Some{b}, n) == Fs.Block.takes(Some{Sl.Block.join(b, h, all)}, n) : Bool}:
  match b:
    case Fl.Block{_, Fl.Way.run{}, _, _}:
      {==}
    case Fl.Block{_, Fl.Way.fun{_}, _, _}:
      {==}
    case Fl.Block{_, Fl.Way.exp{}, _, _}:
      {==}
    case Fl.Block{_, Fl.Way.frame{}, _, _}:
      {==}

def takes.one(+p: Fs.Prog, +a: Fl.Block, +b: Fl.Block, +n: Nat, h: J.Becomes(p, a, b)) -> {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{b}, n) : Bool}:
  match h:
    case Inl{e}:
      Equal.cong(Fl.Block, Bool, x => Fs.Block.takes(Some{x}, n), a, b, e)
    case Inr{w}:
      (+g, w1) = w
      (+all, w2) = w1
      (_, e) = w2
      %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
      takes.join(a, g, all, n)

def takes.pair(a: Maybe<&2, Fl.Block>, b: Maybe<&2, Fl.Block>, +p: Fs.Prog, +n: Nat, h: J.Pairs(p, a, b)) -> {Fs.Block.takes(a, n) == Fs.Block.takes(b, n) : Bool}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{+y}:
      Empty.absurd({Fs.Block.takes(None{}, n) == Fs.Block.takes(Some{y}, n) : Bool}, h)
    case Some{+x} None{}:
      Empty.absurd({Fs.Block.takes(Some{x}, n) == Fs.Block.takes(None{}, n) : Bool}, h)
    case Some{+x} Some{+y}:
      takes.one(p, x, y, n, h)

def takes(+p: Fs.Prog, +A: Bls(), +B: Bls(), +e: Jb.Each(p, A, B), +f: Nt.Fn, +n: Nat) -> {Fs.Block.takes(Fl.Block.find(A, f), n) == Fs.Block.takes(Fl.Block.find(B, f), n) : Bool}:
  takes.pair(Fl.Block.find(A, f), Fl.Block.find(B, f), p, n, Jb.pairs(A, B, p, f, e))

# a code has the same jumps in the two programs
def move(c: Fl.Code, +p: Fs.Prog, +A: Bls(), +B: Bls(), +e: Jb.Each(p, A, B), +w: T(Fs.Code.jumps(c, A))) -> T(Fs.Code.jumps(c, B)):
  match c:
    case Fl.Code.op{_, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.push{_, _, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.open{_, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.split{_, _, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.unpair{_, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.pair{_, _, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.data{_, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.rfl{_, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.norm{_, +d}:
      move(d, p, A, B, e, w)
    case Fl.Code.mat{_, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, p, A, B, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, p, A, B, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.more{_, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, p, A, B, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, p, A, B, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.num{_, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, p, A, B, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, p, A, B, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.test{_, _, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, p, A, B, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, p, A, B, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.len{_, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, p, A, B, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, p, A, B, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.at{_, _, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, p, A, B, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, p, A, B, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.put{_, _, _, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, p, A, B, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, p, A, B, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      K.and.i(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), move(x, p, A, B, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A), K.and.l(Bool.and(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A)), Fs.Code.jumps(y, A), w))), move(o, p, A, B, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A), K.and.l(Bool.and(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A)), Fs.Code.jumps(y, A), w)))), move(y, p, A, B, e, K.and.r(Bool.and(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A)), Fs.Code.jumps(y, A), w)))
    case Fl.Code.jump{+f, +as}:
      %takes(p, A, B, e, f, List.length(&2, Fl.Atom, as)) : T(_)
      w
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

def move.block(b: Fl.Block, +p: Fs.Prog, +A: Bls(), +B: Bls(), +e: Jb.Each(p, A, B), w: T(Fs.Block.jumps(b, A))) -> T(Fs.Block.jumps(b, B)):
  match b:
    case Fl.Block{_, _, _, +c}:
      move(c, p, A, B, e, w)

def move.all(bs: Bls(), +p: Fs.Prog, +A: Bls(), +B: Bls(), +e: Jb.Each(p, A, B), +w: T(Fs.Blocks.are_ok(bs, A))) -> T(Fs.Blocks.are_ok(bs, B)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +f = Fl.Block.fits(b, Fs.Room.most())
      +o = K.and.l(Fs.Block.is_ok(b, A), Fs.Blocks.are_ok(rest, A), w)
      K.and.i(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(rest, B), K.and.i(f, Fs.Block.jumps(b, B), K.and.l(f, Fs.Block.jumps(b, A), o), move.block(b, p, A, B, e, K.and.r(f, Fs.Block.jumps(b, A), o))),
        move.all(rest, p, A, B, e, K.and.r(Fs.Block.is_ok(b, A), Fs.Blocks.are_ok(rest, A), w)))

# Joined homes
# ------------

def ok.jumps(bs: Bls(), +B: Bls(), +w: T(Fs.Blocks.are_ok(bs, B))) -> Jj.All(bs, B):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      (K.and.r(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, B), K.and.l(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(rest, B), w)), ok.jumps(rest, B, K.and.r(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(rest, B), w)))

def join.go(bs: Bls(), +h: Nt.Home, +all: Bls(), +B: Bls(), +g: Jj.All(all, B), w: Jj.All(bs, B), +f: T(Sl.Blocks.fit(Sl.Blocks.join.go(bs, h, all)))) -> T(Fs.Blocks.are_ok(Sl.Blocks.join.go(bs, h, all), B)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      (x, y) = w
      +b2 = Sl.Block.join(b, h, all)
      +r2 = Sl.Blocks.join.go(rest, h, all)
      K.and.i(Fs.Block.is_ok(b2, B), Fs.Blocks.are_ok(r2, B),
        K.and.i(Fl.Block.fits(b2, Fs.Room.most()), Fs.Block.jumps(b2, B), Fs.a_block_fits_in_more(b2, Sl.Join.room(), Fs.Room.most(), K.and.l(Fl.Block.fits(b2, Sl.Join.room()), Sl.Blocks.fit(r2), f), {==}), Jj.block(b, h, all, B, g, x)),
        join.go(rest, h, all, B, g, y, K.and.r(Fl.Block.fits(b2, Sl.Join.room()), Sl.Blocks.fit(r2), f)))

def joined.if(z: Bool, +bs: Bls(), +B: Bls(), +h: Nt.Home, +w: T(Fs.Blocks.are_ok(bs, B)), +f: {Sl.Blocks.fit(Sl.Blocks.join.go(bs, h, bs)) == z : Bool}) -> T(Fs.Blocks.are_ok(Sl.Joined.if(z, Sl.Blocks.join.go(bs, h, bs), bs), B)):
  match z:
    case True{}:
      +a = ok.jumps(bs, B, w)
      join.go(bs, h, bs, B, a, a, f)
    case False{}:
      w

def open.if(o: Bool, +bs: Bls(), +B: Bls(), +w: T(Fs.Blocks.are_ok(bs, B))) -> T(Fs.Blocks.are_ok(Sl.Open.blocks(o, bs), B)):
  match o:
    case True{}:
      joined.if(Sl.Blocks.fit(Sl.Blocks.join(bs)), bs, B, Sl.Blocks.home(bs), w, {==})
    case False{}:
      w

def home.ok(+bs: Bls(), +B: Bls(), +w: T(Fs.Blocks.are_ok(bs, B))) -> T(Fs.Blocks.are_ok(Sl.Home.blocks(bs), B)):
  open.if(Sl.Blocks.are_open(bs), bs, B, w)

def app.l(as: Bls(), +bs: Bls(), +B: Bls(), +w: T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, as, bs), B))) -> T(Fs.Blocks.are_ok(as, B)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      +q = Fs.Blocks.are_ok(List.append(&2, Fl.Block, r, bs), B)
      K.and.i(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(r, B), K.and.l(Fs.Block.is_ok(a, B), q, w), app.l(r, bs, B, K.and.r(Fs.Block.is_ok(a, B), q, w)))

def app.r(as: Bls(), +bs: Bls(), +B: Bls(), +w: T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, as, bs), B))) -> T(Fs.Blocks.are_ok(bs, B)):
  match as:
    case Nil{}:
      w
    case Con{+a, +r}:
      app.r(r, bs, B, K.and.r(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(List.append(&2, Fl.Block, r, bs), B), w))

def app.i(as: Bls(), +bs: Bls(), +B: Bls(), +v: T(Fs.Blocks.are_ok(as, B)), w: T(Fs.Blocks.are_ok(bs, B))) -> T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, as, bs), B)):
  match as:
    case Nil{}:
      w
    case Con{+a, +r}:
      K.and.i(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(List.append(&2, Fl.Block, r, bs), B), K.and.l(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(r, B), v), app.i(r, bs, B, K.and.r(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(r, B), v), w))

def parts.ok(ps: Pts(), +B: Bls(), +w: T(Fs.Blocks.are_ok(Fs.Parts.blocks(ps), B))) -> T(Fs.Blocks.are_ok(Fs.Parts.blocks(J.Parts.join(ps)), B)):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      app.i(Sl.Home.blocks(bs), Fs.Parts.blocks(J.Parts.join(rest)), B, home.ok(bs, B, app.l(bs, Fs.Parts.blocks(rest), B, w)), parts.ok(rest, B, app.r(bs, Fs.Parts.blocks(rest), B, w)))

def whole(+st: Bls(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps}))) -> T(Fs.Prog.is_ok(J.Prog.join(Fs.Prog{st, ps}))):
  +p = {Fs.Prog{st, ps} : Fs.Prog}
  +A = J.Raw(p)
  +B = J.New(p)
  +s2 = Sl.Home.blocks(st)
  +p2 = J.Parts.join(ps)
  +n = Jb.ok.start(st, ps, A, ok)
  +m = Jb.ok.parts(st, ps, A, ok)
  +l = Jb.ok.all(st, ps, A, ok)
  +e = Jb.whole(st, ps, n, m)
  K.and.i(Bool.and(Jb.Ok.names(s2, p2), Jb.Ok.first(B)), Jb.Ok.all(s2, p2, B),
    K.and.i(Jb.Ok.names(s2, p2), Jb.Ok.first(B),
      K.and.i(Fs.Blocks.are_of(s2, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(p2), (%Jb.start.same(st, Fs.Prog.start(), n) : T(Fs.Blocks.are_of(_, Nt.Home.rt{}, Fs.Prog.start())); n), parts.named(ps, m)),
      (%takes(p, A, B, e, Nt.Fn.rt{Fs.Prog.start()}, 1n) : T(_); Jb.ok.first(st, ps, A, ok))),
    move.all(List.append(&2, Fl.Block, s2, Fs.Parts.blocks(p2)), p, A, B, e,
      app.i(s2, Fs.Parts.blocks(p2), A, home.ok(st, A, app.l(st, Fs.Parts.blocks(ps), A, l)), parts.ok(ps, A, app.r(st, Fs.Parts.blocks(ps), A, l)))))

# LAW: p joined is well formed
def ok(p: Fs.Prog, +w: T(Fs.Prog.is_ok(p))) -> T(Fs.Prog.is_ok(J.Prog.join(p))):
  match p:
    case Fs.Prog{+st, +ps}:
      whole(st, ps, w)

# Room
# ----

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# the same facts, with their types written as Le: Bend does not unfold a type that is written
# alike, so it does not count up to a room
def le.refl(+a: Nat) -> Le(a, a):
  K.le.refl(a)

def le.trans(+a: Nat, +b: Nat, +c: Nat, h: Le(a, b), g: Le(b, c)) -> Le(a, c):
  K.le.trans(a, b, c, h, g)

def asks(+b: Fl.Block, +m: U32, h: T(Fl.Block.fits(b, m))) -> Le(Fs.Block.room(b), U32.to_nat(m)):
  Fs.a_block_asks_for_what_it_fits_in(b, m, h)

def max.l(a: Nat, b: Nat) -> Le(a, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+(+p) 0n:
      K.le.refl(1n+p)
    case 1n+p 1n+q:
      max.l(p, q)

def max.r(a: Nat, b: Nat) -> Le(b, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      K.le.refl(b0)
    case 1n+(+p) 0n:
      {==}
    case 1n+p 1n+q:
      max.r(p, q)

def max.le(a: Nat, b: Nat, m: Nat, h: Le(a, m), g: Le(b, m)) -> Le(Nat.max(a, b), m):
  match a b m:
    case 0n _ _:
      g
    case 1n+_ 0n _:
      h
    case 1n+_ 1n+_ 0n:
      h
    case 1n+p 1n+q 1n+r:
      max.le(p, q, r, h, g)

def left(+a: Nat, +b: Nat, +m: Nat, h: Le(Nat.max(a, b), m)) -> Le(a, m):
  le.trans(a, Nat.max(a, b), m, max.l(a, b), h)

def right(+a: Nat, +b: Nat, +m: Nat, h: Le(Nat.max(a, b), m)) -> Le(b, m):
  le.trans(b, Nat.max(a, b), m, max.r(a, b), h)

# the blocks bs ask for at most m words
def Low(+bs: Bls(), +m: Nat) -> Data:
  Le(Fs.Blocks.room(bs), m)

def low.l(as: Bls(), +bs: Bls(), +m: Nat, +w: Low(List.append(&2, Fl.Block, as, bs), m)) -> Low(as, m):
  match as:
    case Nil{}:
      K.le.of_zero(m)
    case Con{+a, +r}:
      +q = Fs.Blocks.room(List.append(&2, Fl.Block, r, bs))
      max.le(Fs.Block.room(a), Fs.Blocks.room(r), m, left(Fs.Block.room(a), q, m, w), low.l(r, bs, m, right(Fs.Block.room(a), q, m, w)))

def low.r(as: Bls(), +bs: Bls(), +m: Nat, w: Low(List.append(&2, Fl.Block, as, bs), m)) -> Low(bs, m):
  match as:
    case Nil{}:
      w
    case Con{+a, +r}:
      low.r(r, bs, m, right(Fs.Block.room(a), Fs.Blocks.room(List.append(&2, Fl.Block, r, bs)), m, w))

def low.i(as: Bls(), +bs: Bls(), +m: Nat, +v: Low(as, m), w: Low(bs, m)) -> Low(List.append(&2, Fl.Block, as, bs), m):
  match as:
    case Nil{}:
      w
    case Con{+a, +r}:
      max.le(Fs.Block.room(a), Fs.Blocks.room(List.append(&2, Fl.Block, r, bs)), m, left(Fs.Block.room(a), Fs.Blocks.room(r), m, v), low.i(r, bs, m, right(Fs.Block.room(a), Fs.Blocks.room(r), m, v), w))

# blocks that fit in lim words
def low.fit(bs: Bls(), +m: Nat, +l: Le(U32.to_nat(Sl.Join.room()), m), +f: T(Sl.Blocks.fit(bs))) -> Low(bs, m):
  match bs:
    case Nil{}:
      K.le.of_zero(m)
    case Con{+b, +r}:
      max.le(Fs.Block.room(b), Fs.Blocks.room(r), m, le.trans(Fs.Block.room(b), U32.to_nat(Sl.Join.room()), m, asks(b, Sl.Join.room(), K.and.l(Fl.Block.fits(b, Sl.Join.room()), Sl.Blocks.fit(r), f)), l),
        low.fit(r, m, l, K.and.r(Fl.Block.fits(b, Sl.Join.room()), Sl.Blocks.fit(r), f)))

def low.if(z: Bool, +js: Bls(), +bs: Bls(), +m: Nat, +l: Le(U32.to_nat(Sl.Join.room()), m), +f: {Sl.Blocks.fit(js) == z : Bool}, w: Low(bs, m)) -> Low(Sl.Joined.if(z, js, bs), m):
  match z:
    case True{}:
      low.fit(js, m, l, f)
    case False{}:
      w

def low.open(o: Bool, +bs: Bls(), +m: Nat, +l: Le(U32.to_nat(Sl.Join.room()), m), w: Low(bs, m)) -> Low(Sl.Open.blocks(o, bs), m):
  match o:
    case True{}:
      low.if(Sl.Blocks.fit(Sl.Blocks.join(bs)), Sl.Blocks.join(bs), bs, m, l, {==}, w)
    case False{}:
      w

def low.home(+bs: Bls(), +m: Nat, +l: Le(U32.to_nat(Sl.Join.room()), m), w: Low(bs, m)) -> Low(Sl.Home.blocks(bs), m):
  low.open(Sl.Blocks.are_open(bs), bs, m, l, w)

def low.parts(ps: Pts(), +m: Nat, +l: Le(U32.to_nat(Sl.Join.room()), m), +w: Low(Fs.Parts.blocks(ps), m)) -> Low(Fs.Parts.blocks(J.Parts.join(ps)), m):
  match ps:
    case Nil{}:
      K.le.of_zero(m)
    case Con{Fs.Part{+h, +bs}, +rest}:
      low.i(Sl.Home.blocks(bs), Fs.Parts.blocks(J.Parts.join(rest)), m, low.home(bs, m, l, low.l(bs, Fs.Parts.blocks(rest), m, w)), low.parts(rest, m, l, low.r(bs, Fs.Parts.blocks(rest), m, w)))

# the blocks that every program has
def Fixed() -> Bls():
  List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), [Fl.Rt.thunk()]))

def low.prog(+st: Bls(), +ps: Pts(), +m: Nat, +l: Le(U32.to_nat(Sl.Join.room()), m), +w: Low(J.Raw(Fs.Prog{st, ps}), m)) -> Low(J.New(Fs.Prog{st, ps}), m):
  +a = List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))
  +b = List.append(&2, Fl.Block, Sl.Home.blocks(st), Fs.Parts.blocks(J.Parts.join(ps)))
  +wa = low.r(Fixed(), a, m, w)
  low.i(Fixed(), b, m, low.l(Fixed(), a, m, w), low.i(Sl.Home.blocks(st), Fs.Parts.blocks(J.Parts.join(ps)), m, low.home(st, m, l, low.l(st, Fs.Parts.blocks(ps), m, wa)), low.parts(ps, m, l, low.r(st, Fs.Parts.blocks(ps), m, wa))))

# a: the room of the inputs
def room.le(+x: Nat, +y: Nat, +a: Nat, +j: Nat, f: @+l: Le(j, Nat.max(Nat.max(x, a), j)) -> @+w: Le(x, Nat.max(Nat.max(x, a), j)) -> Le(y, Nat.max(Nat.max(x, a), j))) -> Le(Nat.max(y, a), Nat.max(Nat.max(x, a), j)):
  +m = Nat.max(Nat.max(x, a), j)
  max.le(y, a, m, f(max.r(Nat.max(x, a), j), left(x, a, m, max.l(Nat.max(x, a), j))), right(x, a, m, max.l(Nat.max(x, a), j)))

# j: the room of a joined block, or more. It is a variable, so that Bend does not count up to it
def room.prog(p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +k: Le(U32.to_nat(Sl.Join.room()), j)) -> Le(Fs.Prog.room(J.Prog.join(p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), j)):
  match p:
    case Fs.Prog{+st, +ps}:
      +a = Fs.Inputs.room(Con{i, rs})
      +x = Fs.Blocks.room(J.Raw(Fs.Prog{st, ps}))
      room.le(x, Fs.Blocks.room(J.New(Fs.Prog{st, ps})), a, j, l => w => low.prog(st, ps, Nat.max(Nat.max(x, a), j), le.trans(U32.to_nat(Sl.Join.room()), j, Nat.max(Nat.max(x, a), j), k, l), w))

def limit() -> {Sl.Join.room() == 262144 : U32}:
  {==}

# LAW: p joined asks for no more words than p does, or than a joined block may
def room(+p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>) -> Le(Fs.Prog.room(J.Prog.join(p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144))):
  %limit() : Le(Fs.Prog.room(J.Prog.join(p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(_)))
  room.prog(p, i, rs, U32.to_nat(Sl.Join.room()), le.refl(U32.to_nat(Sl.Join.room())))
