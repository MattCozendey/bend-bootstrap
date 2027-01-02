# selection: a program with better codes is well formed
# ===================================================
#
# Sl.Home.recode puts a code in place of another when Rc.Same.code takes it and it fits in the room
# of a joined block. The program has the same names, its jumps go to the same blocks, and it asks
# for no more words than before, or than this room.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proof.bend as Fp
import ../../Flow/spec.bend as Fs
import ../../Recode/impl.bend as Rc
import ../../Recode/proofs/jumps.bend as Rj
import ../../Recode/proofs/twin.bend as Rt
import ../impl.bend as Sl
import ./join_blocks.bend as Jb
import ./join_ok.bend as Jo
import ./join_spec.bend as J
import ./raw_spec.bend as Rs
import ./source.bend as So
import ./spec.bend as Ss
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# Blocks
# ------

def Fits(+d: Fl.Code, +m: U32) -> Bool:
  Sl.Code.is_small(d, m)

# a small code in its block, for any number of words
def small.fits(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +d: Fl.Code, +m: U32, +v: K.Yes(Fl.Way.fits(w, n)), +t: K.Yes(Sl.Code.is_small(d, m))) -> K.Yes(Fl.Block.fits(Fl.Block{f, w, n, d}, m)):
  K.and.i(Fl.Way.fits(w, n), Fl.Code.fits(d, U32.to_nat(m)), v, t)

# b2 is b, or it has a code that Same.code takes and that fits in m words. m is a variable in what
# follows, so that Bend does not count up to it
def Better(b: Fl.Block, +b2: Fl.Block, +m: U32) -> Data:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      Either<&2, &2, {b == b2 : Fl.Block}, Sigma<&2, &2, Fl.Code, +d => K.P2(Rt.Good(c, d, n), K.P2(K.Yes(Fits(d, m)), {Fl.Block{f, w, n, d} == b2 : Fl.Block}))>>

def All(as: Bls(), bs: Bls(), +m: U32) -> Data:
  match as bs:
    case Nil{} Nil{}:
      Unit
    case Con{+x, xs} Con{+y, ys}:
      K.P2(Better(x, y, m), All(xs, ys, m))
    case _ _:
      Empty

def all.self(bs: Bls(), +m: U32) -> All(bs, bs, m):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      ({\{Fl.Block: _ => _ => _ => _ => Inl{{==}}; \{}} : @b2: Fl.Block -> Better(b2, b2, m)}(b), all.self(r, m))

def all.new(bs: Bls(), +m: U32) -> All(bs, Sl.Blocks.recode(bs, m), m):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      ({\{Fl.Block: +f => +w => +n => +c => (+t2 = Sl.Code.near(c, n); (+t1 = Rc.Same.code(c, Rc.Mode.same{}, t2, Rc.Levels.from(n, 0n), n, Nil{}); By.bool(Sl.Code.wraps(c), z => Better(Fl.Block{f, w, n, c}, Fl.Block{f, w, n, Sl.Code.near.if(z, c, n, m)}, m), By.bool(t1 && Fits(t2, m), z2 => @+e: {(t1 && Fits(t2, m)) == z2 : Bool} -> Better(Fl.Block{f, w, n, c}, Fl.Block{f, w, n, Sl.Code.or(z2, t2, c)}, m), +e => (+s = t1; Inr{(t2, (K.and.l(s, Fits(t2, m), e), (K.and.r(s, Fits(t2, m), e), {==})))}), e => Inl{{==}})({==}), Inl{{==}}))); \{}} : @b2: Fl.Block -> Better(b2, Sl.Block.recode(b2, m), m)}(b), all.new(r, m))

def all.home(+bs: Bls()) -> All(bs, Sl.Home.recode(bs), Sl.Join.room()):
  By.bool(Sl.Blocks.are_open(bs), o => All(bs, Sl.Open.recode(o, bs, Sl.Join.room()), Sl.Join.room()), all.new(bs, Sl.Join.room()), all.self(bs, Sl.Join.room()))

def all.app(as: Bls(), bs: Bls(), +cs: Bls(), +ds: Bls(), +m: U32, h: All(as, bs, m), k: All(cs, ds, m)) -> All(Te.append.of2(as, cs), Te.append.of2(bs, ds), m):
  match as bs:
    case Nil{} Nil{}:
      k
    case Con{_, +xs} Con{_, +ys}:
      (a, r) = h
      (a, all.app(xs, ys, cs, ds, m, r, k))
    case Nil{} Con{+y, +ys}:
      Empty.absurd(All(cs, Con{y, Te.append.of2(ys, ds)}, m), h)
    case Con{+x, +xs} Nil{}:
      Empty.absurd(All(Con{x, Te.append.of2(xs, cs)}, ds, m), h)

def all.parts(ps: Pts()) -> All(Fs.Parts.blocks(ps), Fs.Parts.blocks(J.Parts.recode(ps)), Sl.Join.room()):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{_, +bs}, +rest}:
      all.app(bs, Sl.Home.recode(bs), Fs.Parts.blocks(rest), Fs.Parts.blocks(J.Parts.recode(rest)), Sl.Join.room(), all.home(bs), all.parts(rest))

def Front(+a: Bls()) -> Bls():
  List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}))

def front(+st: Bls(), +ps: Pts()) -> {Front(Te2.append.of2(st, ps)) == J.Raw(Fs.Prog{st, ps}) : Bls()}:
  {==}

def all.prog(+st: Bls(), +ps: Pts()) -> All(J.Raw(Fs.Prog{st, ps}), J.Raw(Fs.Prog{Sl.Home.recode(st), J.Parts.recode(ps)}), Sl.Join.room()):
  +t3 = J.Parts.recode(ps)
  +t2 = Sl.Home.recode(st)
  +t1 = Sl.Join.room()
  +a = Te2.append.of2(st, ps)
  +b = List.append(&2, Fl.Block, t2, Fs.Parts.blocks(t3))
  %front(st, ps) : All(_, J.Raw(Fs.Prog{t2, t3}), t1)
  %front(t2, t3) : All(Front(a), _, t1)
  +l = {Con{Fl.Rt.thunk(), Nil{}} : Bls()}
  all.app(Fl.Rt.blocks(), Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), b}), t1, all.self(Fl.Rt.blocks(), t1), all.app(Fl.Rt.lists(), Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}, Con{Fl.Rt.thunk(), b}, t1, all.self(Fl.Rt.lists(), t1), all.app(l, l, a, b, t1, all.self(l, t1), all.app(st, t2, Fs.Parts.blocks(ps), Fs.Parts.blocks(t3), t1, all.home(st), all.parts(ps)))))

def all(p: Fs.Prog) -> All(J.Raw(p), J.Raw(J.Prog.recode(p)), Sl.Join.room()):
  match p:
    case Fs.Prog{+st, +ps}:
      %{{==} : {J.Raw(Fs.Prog{Sl.Home.recode(st), J.Parts.recode(ps)}) == J.Raw(J.Prog.recode(Fs.Prog{st, ps})) : Bls()}} : All(J.Raw(p), _, Sl.Join.room())
      all.prog(st, ps)

# as twin.bend says it
def becomes(b: Fl.Block, +b2: Fl.Block, +m: U32, h: Better(b, b2, m)) -> Rt.Becomes(b, b2):
  match b:
    case Fl.Block{_, _, _, _}:
      match h:
        case Inl{_}:
          h
        case Inr{Tuple{+d, Tuple{g, Tuple{_, e}}}}:
          Inr{(d, (g, e))}

def each(as: Bls(), bs: Bls(), +m: U32, h: All(as, bs, m)) -> Rt.Each(as, bs):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+x, +xs} Con{+y, +ys}:
      (a, r) = h
      (becomes(x, y, m, a), each(xs, ys, m, r))
    case Nil{} Con{_, _}:
      Empty.absurd(Rt.Each(as, bs), h)
    case Con{_, _} Nil{}:
      Empty.absurd(Rt.Each(as, bs), h)

# The functions
# -------------

def parts.source(ps: Pts()) -> {Rs.Parts.sel(J.Parts.join(ps)) == Ss.Parts.native(ps) : List<&2, Nt.Part>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      %parts.source(rest) : {Con{Nt.Part{h, Sl.Home.funs(bs)}, Rs.Parts.sel(J.Parts.join(rest))} == Con{Nt.Part{h, Sl.Home.funs(bs)}, _} : List<&2, Nt.Part>}
      {==}

# LAW: the functions of p are those of its compiled blocks, which are taken as they are
def source(p: Fs.Prog) -> {Rs.Prog.sel(J.Prog.join(p)) == Ss.Prog.source(p) : Rup.Source}:
  match p:
    case Fs.Prog{+st, +ps}:
      So.source.same(Rs.Prog.sel(J.Prog.join(p)), Ss.Prog.source(p), ({==}, ({==}, parts.source(ps))))

# Names
# -----

def of(as: Bls(), bs: Bls(), +h: Nt.Home, +u: Nat, +m: U32, e: All(as, bs, m), +n: K.Yes(Fs.Blocks.are_of(as, h, u))) -> K.Yes(Fs.Blocks.are_of(bs, h, u)):
  match as bs:
    case _ Nil{}:
      {==}
    case Nil{} Con{_, _}:
      Empty.absurd(K.Yes(Fs.Blocks.are_of(bs, h, u)), e)
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = e
      +f = Nt.Home.fn(h, u)
      K.and.i(Fl.Block.is_at(b, f), Fs.Blocks.are_of(s, h, 1n+u), (%Rt.becomes.at(a, b, f, becomes(a, b, m, x)) : K.Yes(_); K.and.l(Fl.Block.is_at(a, f), Fs.Blocks.are_of(r, h, 1n+u), n)),
        of(r, s, h, 1n+u, m, y, K.and.r(Fl.Block.is_at(a, f), Fs.Blocks.are_of(r, h, 1n+u), n)))

def home.of(+bs: Bls(), +h: Nt.Home, +u: Nat, +n: K.Yes(Fs.Blocks.are_of(bs, h, u))) -> K.Yes(Fs.Blocks.are_of(Sl.Home.recode(bs), h, u)):
  of(bs, Sl.Home.recode(bs), h, u, Sl.Join.room(), all.home(bs), n)

def has.same(ps: Pts(), +h: Nt.Home) -> {Fs.Parts.has(ps, h) == Fs.Parts.has(J.Parts.recode(ps), h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, _}, +rest}:
      %has.same(rest, h) : {Bool.or(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h)) == Bool.or(Nt.Home.is_eq(g, h), _) : Bool}
      {==}

def parts.named(ps: Pts(), +n: K.Yes(Fs.Parts.are_named(ps))) -> K.Yes(Fs.Parts.are_named(J.Parts.recode(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +a = Te2.not.rt(h)
      +b = Bool.not(Fs.Parts.has(J.Parts.recode(rest), h))
      K.and.i(Bool.and(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.recode(bs), h, 0n)), Fs.Parts.are_named(J.Parts.recode(rest)),
        K.and.i(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.recode(bs), h, 0n), (%has.same(rest, h) : K.Yes(Bool.and(a, Bool.not(_))); Jb.named.two(h, bs, rest, n)), home.of(bs, h, 0n, Jb.named.of(h, bs, rest, n))),
        parts.named(rest, Jb.named.rest(h, bs, rest, n)))

# Jumps
# -----

def takes.one(a: Fl.Block, +b: Fl.Block, +n: Nat, h: Rt.Becomes(a, b)) -> {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{b}, n) : Bool}:
  match a:
    case Fl.Block{_, Fl.Way.run{}, _, _}:
      match h:
        case Inl{e}:
          %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
        case Inr{Tuple{_, Tuple{_, e}}}:
          %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
    case Fl.Block{_, Fl.Way.fun{_}, _, _}:
      match h:
        case Inl{e}:
          %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
        case Inr{Tuple{_, Tuple{_, e}}}:
          %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
    case Fl.Block{_, Fl.Way.exp{}, _, _}:
      match h:
        case Inl{e}:
          %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
        case Inr{Tuple{_, Tuple{_, e}}}:
          %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
    case Fl.Block{_, Fl.Way.frame{}, _, _}:
      match h:
        case Inl{e}:
          %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
        case Inr{Tuple{_, Tuple{_, e}}}:
          %e : {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}

def takes.pair(a: Maybe<&2, Fl.Block>, b: Maybe<&2, Fl.Block>, +n: Nat, h: Rt.Pairs(a, b)) -> {Fs.Block.takes(a, n) == Fs.Block.takes(b, n) : Bool}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      Empty.absurd({Fs.Block.takes(a, n) == Fs.Block.takes(b, n) : Bool}, h)
    case Some{_} None{}:
      Empty.absurd({Fs.Block.takes(a, n) == Fs.Block.takes(b, n) : Bool}, h)
    case Some{+x} Some{+y}:
      takes.one(x, y, n, h)

def takes(+A: Bls(), +B: Bls(), +m: U32, +e: All(A, B, m), +f: Nt.Fn, +n: Nat) -> {Fs.Block.takes(Fl.Block.find(A, f), n) == Fs.Block.takes(Fl.Block.find(B, f), n) : Bool}:
  takes.pair(Fl.Block.find(A, f), Fl.Block.find(B, f), n, Rt.find(A, B, f, each(A, B, m, e)))

# a code has the same jumps in the two programs
def move(c: Fl.Code, +A: Bls(), +B: Bls(), +rm: U32, +e: All(A, B, rm), +w: K.Yes(Fs.Code.jumps(c, A))) -> K.Yes(Fs.Code.jumps(c, B)):
  match c:
    case Fl.Code.op{_, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.push{_, _, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.open{_, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.split{_, _, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.unpair{_, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.pair{_, _, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.data{_, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.rfl{_, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.norm{_, +d}:
      move(d, A, B, rm, e, w)
    case Fl.Code.mat{_, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.more{_, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.num{_, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.test{_, _, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.len{_, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.at{_, _, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.put{_, _, _, _, +x, +y}:
      K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)), move(y, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(y, A), w)))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      +t1 = K.and.l(Te2.and.jumps(x, A, o), Fs.Code.jumps(y, A), w)
      K.and.i(Te2.and.jumps(x, B, o), Fs.Code.jumps(y, B), K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A), t1)), move(o, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A), t1))), move(y, A, B, rm, e, K.and.r(Te2.and.jumps(x, A, o), Fs.Code.jumps(y, A), w)))
    case Fl.Code.jump{+f, +as}:
      %takes(A, B, rm, e, f, List.length(&2, Fl.Atom, as)) : K.Yes(_)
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

def move.all(bs: Bls(), +A: Bls(), +B: Bls(), +rm: U32, +e: All(A, B, rm), +w: K.Yes(Fs.Blocks.are_ok(bs, A))) -> K.Yes(Fs.Blocks.are_ok(bs, B)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +f = Te2.fits.most(b)
      +o = K.and.l(Fs.Block.is_ok(b, A), Fs.Blocks.are_ok(rest, A), w)
      K.and.i(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(rest, B), K.and.i(f, Fs.Block.jumps(b, B), K.and.l(f, Fs.Block.jumps(b, A), o), {\{Fl.Block: _ => _ => _ => c => w2 => move(c, A, B, rm, e, w2); \{}} : @b2: Fl.Block -> @w2: K.Yes(Fs.Block.jumps(b2, A)) -> K.Yes(Fs.Block.jumps(b2, B))}(b, K.and.r(f, Fs.Block.jumps(b, A), o))),
        move.all(rest, A, B, rm, e, K.and.r(Fs.Block.is_ok(b, A), Fs.Blocks.are_ok(rest, A), w)))

def blocks.ok(as: Bls(), bs: Bls(), +B: Bls(), +m: U32, +l: K.Yes(U32.is_le(m, Fs.Room.most())), h: All(as, bs, m), +w: K.Yes(Fs.Blocks.are_ok(as, B))) -> K.Yes(Fs.Blocks.are_ok(bs, B)):
  match as bs:
    case _ Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      K.and.i(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(s, B), {\{Fl.Block: +f => +v => +n => +c => \{Inl: e => w2 => (%e : K.Yes(Fs.Block.is_ok(_, B)); w2); \{Inr: \{Tuple: +d => \{Tuple: g => \{Tuple: t => e => +w2 => (%e : K.Yes(Fs.Block.is_ok(_, B)); +a0 = {Fl.Block{f, v, n, c} : Fl.Block}; +b0 = {Fl.Block{f, v, n, d} : Fl.Block}; K.and.i(Te2.fits.most(b0), Fs.Block.jumps(b0, B), Fs.a_block_fits_in_more(b0, m, Fs.Room.most(), small.fits(f, v, n, d, m, K.and.l(Fl.Way.fits(v, n), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), K.and.l(Te2.fits.most(a0), Fs.Block.jumps(a0, B), w2)), t), l), Rj.walk(c, Rc.Mode.same{}, B, d, Rc.Levels.from(n, 0n), n, Nil{}, g, K.and.r(Te2.fits.most(a0), Fs.Block.jumps(a0, B), w2)))); \{}}; \{}}; \{}}; \{}}}; \{}} : @a2: Fl.Block -> @h2: Better(a2, b, m) -> @+w2: K.Yes(Fs.Block.is_ok(a2, B)) -> K.Yes(Fs.Block.is_ok(b, B))}(a, x, K.and.l(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(r, B), w)), blocks.ok(r, s, B, m, l, y, K.and.r(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(r, B), w)))
    case Nil{} Con{_, _}:
      Empty.absurd(K.Yes(Fs.Blocks.are_ok(bs, B)), h)

def whole(+st: Bls(), +ps: Pts(), +ok: K.Yes(Fs.Prog.is_ok(Fs.Prog{st, ps}))) -> K.Yes(Fs.Prog.is_ok(J.Prog.recode(Fs.Prog{st, ps}))):
  +A = J.Raw(Fs.Prog{st, ps})
  +B = J.Raw(Fs.Prog{Sl.Home.recode(st), J.Parts.recode(ps)})
  +s2 = Sl.Home.recode(st)
  +p2 = J.Parts.recode(ps)
  +n = Jb.ok.start(st, ps, A, ok)
  +m = Jb.ok.parts(st, ps, A, ok)
  +e = {all.prog(st, ps) : All(A, B, Sl.Join.room())}
  +a1 = List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))
  +b1 = List.append(&2, Fl.Block, s2, Fs.Parts.blocks(p2))
  K.and.i(Bool.and(Jb.Ok.names(s2, p2), Jb.Ok.first(B)), Jb.Ok.all(s2, p2, B),
    K.and.i(Jb.Ok.names(s2, p2), Jb.Ok.first(B),
      K.and.i(Fs.Blocks.are_of(s2, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(p2), home.of(st, Nt.Home.rt{}, Fs.Prog.start(), n), parts.named(ps, m)),
      (%takes(A, B, Sl.Join.room(), e, Nt.Fn.rt{Fs.Prog.start()}, 1n) : K.Yes(_); Jb.ok.first(st, ps, A, ok))),
    move.all(b1, A, B, Sl.Join.room(), e, blocks.ok(a1, b1, A, Sl.Join.room(), {==}, all.app(st, s2, Fs.Parts.blocks(ps), Fs.Parts.blocks(p2), Sl.Join.room(), all.home(st), all.parts(ps)), Jb.ok.all(st, ps, A, ok))))

# LAW: what Select compiles is well formed
def ok(+p: Fs.Prog, +w: K.Yes(Fs.Prog.is_ok(p))) -> K.Yes(Fs.Prog.is_ok(J.Prog.join(p))):
  {\{Fs.Prog: +st => +ps => +w2 => whole(st, ps, w2); \{}} : @p2: Fs.Prog -> @+w2: K.Yes(Fs.Prog.is_ok(p2)) -> K.Yes(Fs.Prog.is_ok(J.Prog.recode(p2)))}(J.Prog.mid(p), Jo.ok(p, w))

def low(as: Bls(), bs: Bls(), +m: Nat, +z: U32, +l: Jo.Le(U32.to_nat(z), m), h: All(as, bs, z), +w: Jo.Low(as, m)) -> Jo.Low(bs, m):
  match as bs:
    case _ Nil{}:
      K.le.of_zero(m)
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      Jo.max.le(Fs.Block.room(b), Fs.Blocks.room(s), m, {\{Fl.Block: _ => _ => _ => _ => \{Inl: e => w2 => (%e : Jo.Le(Fs.Block.room(_), m); w2); \{Inr: \{Tuple: +d => \{Tuple: _ => \{Tuple: t => e => w2 => (%e : Jo.Le(Fs.Block.room(_), m); Jo.le.trans(Fl.Code.room(d), U32.to_nat(z), m, Fp.code.room(d, U32.to_nat(z), t), l)); \{}}; \{}}; \{}}; \{}}}; \{}} : @a2: Fl.Block -> @h2: Better(a2, b, z) -> @w2: Jo.Le(Fs.Block.room(a2), m) -> Jo.Le(Fs.Block.room(b), m)}(a, x, K.most_l(Fs.Block.room(a), Fs.Blocks.room(r), m, w)), low(r, s, m, z, l, y, K.most_r(Fs.Block.room(a), Fs.Blocks.room(r), m, w)))
    case Nil{} Con{_, _}:
      Empty.absurd(Jo.Low(bs, m), h)
def room.join(+p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +k: Jo.Le(U32.to_nat(Sl.Join.room()), j)) -> Jo.Le(Fs.Prog.room(J.Prog.join(p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), j)):
  Jo.le.trans(Fs.Prog.room(J.Prog.join(p), i, rs), Nat.max(Fs.Prog.room(J.Prog.mid(p), i, rs), j), Nat.max(Fs.Prog.room(p, i, rs), j), {\{Fs.Prog: +st => +ps => (+a = Fs.Inputs.room(Con{i, rs}); +A = J.Raw(Fs.Prog{st, ps}); +B = J.Raw(Fs.Prog{Sl.Home.recode(st), J.Parts.recode(ps)}); +x = Fs.Blocks.room(A); Jo.room.le(x, Fs.Blocks.room(B), a, j, l => w => low(A, B, Nat.max(Nat.max(x, a), j), Sl.Join.room(), Jo.le.trans(U32.to_nat(Sl.Join.room()), j, Nat.max(Nat.max(x, a), j), k, l), all.prog(st, ps), w))); \{}} : @p2: Fs.Prog -> Jo.Le(Fs.Prog.room(J.Prog.recode(p2), i, rs), Nat.max(Fs.Prog.room(p2, i, rs), j))}(J.Prog.mid(p)), Jo.max.le(Fs.Prog.room(J.Prog.mid(p), i, rs), j, Nat.max(Fs.Prog.room(p, i, rs), j), Jo.room.prog(p, i, rs, j, k), A1.max.r(Fs.Prog.room(p, i, rs), j)))

# LAW: it asks for no more words than p does, or than a joined block may
def room(+p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>) -> Jo.Le(Fs.Prog.room(J.Prog.join(p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144))):
  %Equal.sym(U32, 262144, 262144, {==}) : Jo.Le(Fs.Prog.room(J.Prog.join(p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(_)))
  room.join(p, i, rs, U32.to_nat(Sl.Join.room()), K.le.refl(U32.to_nat(Sl.Join.room())))
