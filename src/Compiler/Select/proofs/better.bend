# selection: a program with better codes is well formed
# ===================================================
#
# Sl.Home.recode puts a code in place of another when Rc.Same.code takes it and it fits in the room
# of a joined block. The program has the same names, its jumps go to the same blocks, and it asks
# for no more words than before, or than this room.

import Base
import ../../shared.bend as Cfg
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
import ../../Runtime/impl.bend as Run
import ../../Runtime/program.bend as Rup

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# Blocks
# ------

def Fits(+d: Fl.Code, +m: U32) -> Bool:
  Sl.Code.is_small(d, m)

# a small code in its block, for any number of words
def small.fits(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +d: Fl.Code, +m: U32, +v: T(Fl.Way.fits(w, n)), +t: T(Sl.Code.is_small(d, m))) -> T(Fl.Block.fits(Fl.Block{f, w, n, d}, m)):
  K.and.i(Fl.Way.fits(w, n), Fl.Code.fits(d, U32.to_nat(m)), v, t)

def small.room(+d: Fl.Code, +m: U32, +t: T(Sl.Code.is_small(d, m))) -> Jo.Le(Fl.Code.room(d), U32.to_nat(m)):
  Fp.code.room(d, U32.to_nat(m), t)

def way.of(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +m: U32, +t: T(Fl.Block.fits(Fl.Block{f, w, n, c}, m))) -> T(Fl.Way.fits(w, n)):
  K.and.l(Fl.Way.fits(w, n), Fl.Code.fits(c, U32.to_nat(m)), t)

# b2 is b, or it has a code that Same.code takes and that fits in m words. m is a variable in what
# follows, so that Bend does not count up to it
def Better(b: Fl.Block, +b2: Fl.Block, +m: U32) -> Data:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      Either<&2, &2, {Fl.Block{f, w, n, c} == b2 : Fl.Block}, Sigma<&2, &2, Fl.Code, +d => K.P2(Rt.Good(c, d, n), K.P2(T(Fits(d, m)), {Fl.Block{f, w, n, d} == b2 : Fl.Block}))>>

def code.or(z: Bool, +m: U32, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +d: Fl.Code, +e: {(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}) && Fits(d, m)) == z : Bool}) -> Better(Fl.Block{f, w, n, c}, Fl.Block{f, w, n, Sl.Code.or(z, d, c)}, m):
  match z:
    case True{}:
      +s = Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{})
      Inr{(d, (K.and.l(s, Fits(d, m), e), (K.and.r(s, Fits(d, m), e), {==})))}
    case False{}:
      Inl{{==}}

def code.of(+m: U32, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +d: Fl.Code) -> Better(Fl.Block{f, w, n, c}, Fl.Block{f, w, n, Sl.Code.recode(c, n, d, m)}, m):
  code.or(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}) && Fits(d, m), m, f, w, n, c, d, {==})

def near.if(z: Bool, +m: U32, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> Better(Fl.Block{f, w, n, c}, Fl.Block{f, w, n, Sl.Code.near.if(z, c, n, m)}, m):
  match z:
    case True{}:
      code.of(m, f, w, n, c, Sl.Code.near(c, n))
    case False{}:
      Inl{{==}}

# FACT: a block that is recoded is a better one
def block(b: Fl.Block, +m: U32) -> Better(b, Sl.Block.recode(b, m), m):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      near.if(Sl.Code.wraps(c, False{}), m, f, w, n, c)

def self(b: Fl.Block, +m: U32) -> Better(b, b, m):
  match b:
    case Fl.Block{_, _, _, _}:
      Inl{{==}}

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
      (self(b, m), all.self(r, m))

def all.new(bs: Bls(), +m: U32) -> All(bs, Sl.Blocks.recode(bs, m), m):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (block(b, m), all.new(r, m))

def all.open(o: Bool, +bs: Bls(), +m: U32) -> All(bs, Sl.Open.recode(o, bs, m), m):
  match o:
    case True{}:
      all.new(bs, m)
    case False{}:
      all.self(bs, m)

def all.home(+bs: Bls()) -> All(bs, Sl.Home.recode(bs), Sl.Join.room()):
  all.open(Sl.Blocks.are_open(bs), bs, Sl.Join.room())

def all.app(as: Bls(), bs: Bls(), +cs: Bls(), +ds: Bls(), +m: U32, h: All(as, bs, m), k: All(cs, ds, m)) -> All(List.append(&2, Fl.Block, as, cs), List.append(&2, Fl.Block, bs, ds), m):
  match as bs:
    case Nil{} Nil{}:
      k
    case Con{+x, +xs} Con{+y, +ys}:
      (a, r) = h
      (a, all.app(xs, ys, cs, ds, m, r, k))
    case Nil{} Con{+y, +ys}:
      Empty.absurd(All(cs, Con{y, List.append(&2, Fl.Block, ys, ds)}, m), h)
    case Con{+x, +xs} Nil{}:
      Empty.absurd(All(Con{x, List.append(&2, Fl.Block, xs, cs)}, ds, m), h)

def all.parts(ps: Pts()) -> All(Fs.Parts.blocks(ps), Fs.Parts.blocks(J.Parts.recode(ps)), Sl.Join.room()):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      all.app(bs, Sl.Home.recode(bs), Fs.Parts.blocks(rest), Fs.Parts.blocks(J.Parts.recode(rest)), Sl.Join.room(), all.home(bs), all.parts(rest))

def Front(+a: Bls()) -> Bls():
  List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}))

def all.front(+a: Bls(), +b: Bls(), +m: U32, h: All(a, b, m)) -> All(Front(a), Front(b), m):
  +l = {Con{Fl.Rt.thunk(), Nil{}} : Bls()}
  all.app(Fl.Rt.blocks(), Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), b}), m, all.self(Fl.Rt.blocks(), m), all.app(Fl.Rt.lists(), Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}, Con{Fl.Rt.thunk(), b}, m, all.self(Fl.Rt.lists(), m), all.app(l, l, a, b, m, all.self(l, m), h)))

def front(+st: Bls(), +ps: Pts()) -> {Front(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))) == J.Raw(Fs.Prog{st, ps}) : Bls()}:
  {==}

# the blocks of st and of the parts ps
def all.own(+st: Bls(), +ps: Pts()) -> All(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), List.append(&2, Fl.Block, Sl.Home.recode(st), Fs.Parts.blocks(J.Parts.recode(ps))), Sl.Join.room()):
  all.app(st, Sl.Home.recode(st), Fs.Parts.blocks(ps), Fs.Parts.blocks(J.Parts.recode(ps)), Sl.Join.room(), all.home(st), all.parts(ps))

def all.prog(+st: Bls(), +ps: Pts()) -> All(J.Raw(Fs.Prog{st, ps}), J.Raw(Fs.Prog{Sl.Home.recode(st), J.Parts.recode(ps)}), Sl.Join.room()):
  +a = List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))
  +b = List.append(&2, Fl.Block, Sl.Home.recode(st), Fs.Parts.blocks(J.Parts.recode(ps)))
  %front(st, ps) : All(_, J.Raw(Fs.Prog{Sl.Home.recode(st), J.Parts.recode(ps)}), Sl.Join.room())
  %front(Sl.Home.recode(st), J.Parts.recode(ps)) : All(Front(a), _, Sl.Join.room())
  all.front(a, b, Sl.Join.room(), all.own(st, ps))

def raw.new(+st: Bls(), +ps: Pts()) -> {J.Raw(Fs.Prog{Sl.Home.recode(st), J.Parts.recode(ps)}) == J.Raw(J.Prog.recode(Fs.Prog{st, ps})) : Bls()}:
  {==}

def all(p: Fs.Prog) -> All(J.Raw(p), J.Raw(J.Prog.recode(p)), Sl.Join.room()):
  match p:
    case Fs.Prog{+st, +ps}:
      %raw.new(st, ps) : All(J.Raw(Fs.Prog{st, ps}), _, Sl.Join.room())
      all.prog(st, ps)

# as twin.bend says it
def becomes(b: Fl.Block, +b2: Fl.Block, +m: U32, h: Better(b, b2, m)) -> Rt.Becomes(b, b2):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      match h:
        case Inl{e}:
          Inl{e}
        case Inr{Tuple{+d, Tuple{g, Tuple{_, e}}}}:
          Inr{(d, (g, e))}

def each(as: Bls(), bs: Bls(), +m: U32, h: All(as, bs, m)) -> Rt.Each(as, bs):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+x, +xs} Con{+y, +ys}:
      (a, r) = h
      (becomes(x, y, m, a), each(xs, ys, m, r))
    case Nil{} Con{+y, +ys}:
      Empty.absurd(Rt.Each(Nil{}, Con{y, ys}), h)
    case Con{+x, +xs} Nil{}:
      Empty.absurd(Rt.Each(Con{x, xs}, Nil{}), h)

# The functions
# -------------

def parts.source(~limits: Cfg.Limits, ps: Pts()) -> {Rs.Parts.sel(J.Parts.join(~limits, ps)) == Ss.Parts.native(~limits, ps) : List<&2, Nt.Part>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Equal.cong(List<&2, Nt.Part>, List<&2, Nt.Part>, x => Con{Nt.Part{h, Sl.Home.funs(~limits, bs)}, x}, Rs.Parts.sel(J.Parts.join(~limits, rest)), Ss.Parts.native(~limits, rest), parts.source(~limits, rest))

# LAW: the functions of p are those of its compiled blocks, which are taken as they are
def source(~memory: Run.Layout, ~limits: Cfg.Limits, p: Fs.Prog) -> {Rs.Prog.sel(~memory, J.Prog.join(~limits, p)) == Ss.Prog.source(~memory, ~limits, p) : Rup.Source}:
  match p:
    case Fs.Prog{+st, +ps}:
      So.source.same(Rs.Prog.sel(~memory, J.Prog.join(~limits, Fs.Prog{st, ps})), Ss.Prog.source(~memory, ~limits, Fs.Prog{st, ps}), ({==}, ({==}, parts.source(~limits, ps))))

# Names
# -----

def of(as: Bls(), bs: Bls(), +h: Nt.Home, +u: Nat, +m: U32, e: All(as, bs, m), +n: T(Fs.Blocks.are_of(as, h, u))) -> T(Fs.Blocks.are_of(bs, h, u)):
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+b, +s}:
      Empty.absurd(T(Fs.Blocks.are_of(Con{b, s}, h, u)), e)
    case Con{+a, +r} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = e
      +f = Nt.Home.fn(h, u)
      K.and.i(Fl.Block.is_at(b, f), Fs.Blocks.are_of(s, h, 1n+u), (%Rt.becomes.at(a, b, f, becomes(a, b, m, x)) : T(_); K.and.l(Fl.Block.is_at(a, f), Fs.Blocks.are_of(r, h, 1n+u), n)),
        of(r, s, h, 1n+u, m, y, K.and.r(Fl.Block.is_at(a, f), Fs.Blocks.are_of(r, h, 1n+u), n)))

def home.of(+bs: Bls(), +h: Nt.Home, +u: Nat, +n: T(Fs.Blocks.are_of(bs, h, u))) -> T(Fs.Blocks.are_of(Sl.Home.recode(bs), h, u)):
  of(bs, Sl.Home.recode(bs), h, u, Sl.Join.room(), all.home(bs), n)

def has.same(ps: Pts(), +h: Nt.Home) -> {Fs.Parts.has(ps, h) == Fs.Parts.has(J.Parts.recode(ps), h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Nt.Home.is_eq(g, h), x), Fs.Parts.has(rest, h), Fs.Parts.has(J.Parts.recode(rest), h), has.same(rest, h))

def parts.named(ps: Pts(), +n: T(Fs.Parts.are_named(ps))) -> T(Fs.Parts.are_named(J.Parts.recode(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +a = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +b = Bool.not(Fs.Parts.has(J.Parts.recode(rest), h))
      K.and.i(Bool.and(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.recode(bs), h, 0n)), Fs.Parts.are_named(J.Parts.recode(rest)),
        K.and.i(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.recode(bs), h, 0n), (%has.same(rest, h) : T(Bool.and(a, Bool.not(_))); Jb.named.two(h, bs, rest, n)), home.of(bs, h, 0n, Jb.named.of(h, bs, rest, n))),
        parts.named(rest, Jb.named.rest(h, bs, rest, n)))

# Jumps
# -----

def takes.one(a: Fl.Block, +b: Fl.Block, +n: Nat, h: Rt.Becomes(a, b)) -> {Fs.Block.takes(Some{a}, n) == Fs.Block.takes(Some{b}, n) : Bool}:
  match a:
    case Fl.Block{+f, Fl.Way.run{}, +m, +c}:
      match h:
        case Inl{e}:
          %e : {Fs.Block.takes(Some{Fl.Block{f, Fl.Way.run{}, m, c}}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
        case Inr{Tuple{+d, Tuple{_, e}}}:
          %e : {Fs.Block.takes(Some{Fl.Block{f, Fl.Way.run{}, m, c}}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
    case Fl.Block{+f, Fl.Way.fun{+z}, +m, +c}:
      match h:
        case Inl{e}:
          %e : {Fs.Block.takes(Some{Fl.Block{f, Fl.Way.fun{z}, m, c}}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
        case Inr{Tuple{+d, Tuple{_, e}}}:
          %e : {Fs.Block.takes(Some{Fl.Block{f, Fl.Way.fun{z}, m, c}}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
    case Fl.Block{+f, Fl.Way.exp{}, +m, +c}:
      match h:
        case Inl{e}:
          %e : {Fs.Block.takes(Some{Fl.Block{f, Fl.Way.exp{}, m, c}}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
        case Inr{Tuple{+d, Tuple{_, e}}}:
          %e : {Fs.Block.takes(Some{Fl.Block{f, Fl.Way.exp{}, m, c}}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
    case Fl.Block{+f, Fl.Way.frame{}, +m, +c}:
      match h:
        case Inl{e}:
          %e : {Fs.Block.takes(Some{Fl.Block{f, Fl.Way.frame{}, m, c}}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}
        case Inr{Tuple{+d, Tuple{_, e}}}:
          %e : {Fs.Block.takes(Some{Fl.Block{f, Fl.Way.frame{}, m, c}}, n) == Fs.Block.takes(Some{_}, n) : Bool}
          {==}

def takes.pair(a: Maybe<&2, Fl.Block>, b: Maybe<&2, Fl.Block>, +n: Nat, h: Rt.Pairs(a, b)) -> {Fs.Block.takes(a, n) == Fs.Block.takes(b, n) : Bool}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{+y}:
      Empty.absurd({Fs.Block.takes(None{}, n) == Fs.Block.takes(Some{y}, n) : Bool}, h)
    case Some{+x} None{}:
      Empty.absurd({Fs.Block.takes(Some{x}, n) == Fs.Block.takes(None{}, n) : Bool}, h)
    case Some{+x} Some{+y}:
      takes.one(x, y, n, h)

def takes(+A: Bls(), +B: Bls(), +m: U32, +e: All(A, B, m), +f: Nt.Fn, +n: Nat) -> {Fs.Block.takes(Fl.Block.find(A, f), n) == Fs.Block.takes(Fl.Block.find(B, f), n) : Bool}:
  takes.pair(Fl.Block.find(A, f), Fl.Block.find(B, f), n, Rt.find(A, B, f, each(A, B, m, e)))

# a code has the same jumps in the two programs
def move(c: Fl.Code, +A: Bls(), +B: Bls(), +rm: U32, +e: All(A, B, rm), +w: T(Fs.Code.jumps(c, A))) -> T(Fs.Code.jumps(c, B)):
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
      K.and.i(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), K.and.i(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), move(x, A, B, rm, e, K.and.l(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A), K.and.l(Bool.and(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A)), Fs.Code.jumps(y, A), w))), move(o, A, B, rm, e, K.and.r(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A), K.and.l(Bool.and(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A)), Fs.Code.jumps(y, A), w)))), move(y, A, B, rm, e, K.and.r(Bool.and(Fs.Code.jumps(x, A), Fs.Code.jumps(o, A)), Fs.Code.jumps(y, A), w)))
    case Fl.Code.jump{+f, +as}:
      %takes(A, B, rm, e, f, List.length(&2, Fl.Atom, as)) : T(_)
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

def move.block(b: Fl.Block, +A: Bls(), +B: Bls(), +rm: U32, +e: All(A, B, rm), w: T(Fs.Block.jumps(b, A))) -> T(Fs.Block.jumps(b, B)):
  match b:
    case Fl.Block{_, _, _, +c}:
      move(c, A, B, rm, e, w)

def move.all(bs: Bls(), +A: Bls(), +B: Bls(), +rm: U32, +e: All(A, B, rm), +w: T(Fs.Blocks.are_ok(bs, A))) -> T(Fs.Blocks.are_ok(bs, B)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +f = Fl.Block.fits(b, Fs.Room.most())
      +o = K.and.l(Fs.Block.is_ok(b, A), Fs.Blocks.are_ok(rest, A), w)
      K.and.i(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(rest, B), K.and.i(f, Fs.Block.jumps(b, B), K.and.l(f, Fs.Block.jumps(b, A), o), move.block(b, A, B, rm, e, K.and.r(f, Fs.Block.jumps(b, A), o))),
        move.all(rest, A, B, rm, e, K.and.r(Fs.Block.is_ok(b, A), Fs.Blocks.are_ok(rest, A), w)))

# the parts of Fs.Block.is_ok, for a variable block, so that Bend does not count up to a room
def ok.fits(+b: Fl.Block, +B: Bls(), +w: T(Fs.Block.is_ok(b, B))) -> T(Fl.Block.fits(b, Fs.Room.most())):
  K.and.l(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, B), w)

def ok.goes(+b: Fl.Block, +B: Bls(), +w: T(Fs.Block.is_ok(b, B))) -> T(Fs.Block.jumps(b, B)):
  K.and.r(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, B), w)

def ok.make(+b: Fl.Block, +B: Bls(), +m: U32, +l: T(U32.is_le(m, Fs.Room.most())), +t: T(Fl.Block.fits(b, m)), +g: T(Fs.Block.jumps(b, B))) -> T(Fs.Block.is_ok(b, B)):
  K.and.i(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, B), Fs.a_block_fits_in_more(b, m, Fs.Room.most(), t, l), g)

# a better block is well formed
def block.ok(a: Fl.Block, +b: Fl.Block, +B: Bls(), +m: U32, +l: T(U32.is_le(m, Fs.Room.most())), h: Better(a, b, m), +w: T(Fs.Block.is_ok(a, B))) -> T(Fs.Block.is_ok(b, B)):
  match a:
    case Fl.Block{+f, +v, +n, +c}:
      match h:
        case Inl{e}:
          %e : T(Fs.Block.is_ok(_, B))
          w
        case Inr{Tuple{+d, Tuple{+g, Tuple{+t, e}}}}:
          %e : T(Fs.Block.is_ok(_, B))
          +a0 = {Fl.Block{f, v, n, c} : Fl.Block}
          +b0 = {Fl.Block{f, v, n, d} : Fl.Block}
          ok.make(b0, B, m, l, small.fits(f, v, n, d, m, way.of(f, v, n, c, Fs.Room.most(), ok.fits(a0, B, w)), t),
            Rj.walk(c, Rc.Mode.same{}, B, d, Rc.Levels.from(n, 0n), n, Nil{}, g, ok.goes(a0, B, w)))

def blocks.ok(as: Bls(), bs: Bls(), +B: Bls(), +m: U32, +l: T(U32.is_le(m, Fs.Room.most())), h: All(as, bs, m), +w: T(Fs.Blocks.are_ok(as, B))) -> T(Fs.Blocks.are_ok(bs, B)):
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      K.and.i(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(s, B), block.ok(a, b, B, m, l, x, K.and.l(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(r, B), w)), blocks.ok(r, s, B, m, l, y, K.and.r(Fs.Block.is_ok(a, B), Fs.Blocks.are_ok(r, B), w)))
    case Nil{} Con{+b, +s}:
      Empty.absurd(T(Fs.Blocks.are_ok(Con{b, s}, B)), h)
    case Con{+a, +r} Nil{}:
      {==}

def whole(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps}))) -> T(Fs.Prog.is_ok(J.Prog.recode(Fs.Prog{st, ps}))):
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
      (%takes(A, B, Sl.Join.room(), e, Nt.Fn.rt{Fs.Prog.start()}, 1n) : T(_); Jb.ok.first(st, ps, A, ok))),
    move.all(b1, A, B, Sl.Join.room(), e, blocks.ok(a1, b1, A, Sl.Join.room(), {==}, all.app(st, s2, Fs.Parts.blocks(ps), Fs.Parts.blocks(p2), Sl.Join.room(), all.home(st), all.parts(ps)), Jb.ok.all(st, ps, A, ok))))

def recode.ok(~limits: Cfg.Limits, p: Fs.Prog, +w: T(Fs.Prog.is_ok(p))) -> T(Fs.Prog.is_ok(J.Prog.recode(p))):
  match p:
    case Fs.Prog{+st, +ps}:
      whole(~limits, st, ps, w)

# LAW: what Select compiles is well formed
def ok(~limits: Cfg.Limits, +p: Fs.Prog, +w: T(Fs.Prog.is_ok(p))) -> T(Fs.Prog.is_ok(J.Prog.join(~limits, p))):
  recode.ok(~limits, J.Prog.mid(~limits, p), Jo.ok(~limits, p, w))

# Room
# ----

def low.block(a: Fl.Block, +b: Fl.Block, +m: Nat, +y: U32, +l: Jo.Le(U32.to_nat(y), m), h: Better(a, b, y), w: Jo.Le(Fs.Block.room(a), m)) -> Jo.Le(Fs.Block.room(b), m):
  match a:
    case Fl.Block{+f, +v, +n, +c}:
      match h:
        case Inl{e}:
          %e : Jo.Le(Fs.Block.room(_), m)
          w
        case Inr{Tuple{+d, Tuple{_, Tuple{t, e}}}}:
          %e : Jo.Le(Fs.Block.room(_), m)
          Jo.le.trans(Fl.Code.room(d), U32.to_nat(y), m, small.room(d, y, t), l)

def low(as: Bls(), bs: Bls(), +m: Nat, +z: U32, +l: Jo.Le(U32.to_nat(z), m), h: All(as, bs, z), +w: Jo.Low(as, m)) -> Jo.Low(bs, m):
  match as bs:
    case Nil{} Nil{}:
      K.le.of_zero(m)
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      Jo.max.le(Fs.Block.room(b), Fs.Blocks.room(s), m, low.block(a, b, m, z, l, x, Jo.left(Fs.Block.room(a), Fs.Blocks.room(r), m, w)), low(r, s, m, z, l, y, Jo.right(Fs.Block.room(a), Fs.Blocks.room(r), m, w)))
    case Nil{} Con{+b, +s}:
      Empty.absurd(Jo.Low(Con{b, s}, m), h)
    case Con{+a, +r} Nil{}:
      K.le.of_zero(m)

# j: the room of a joined block, as in join_ok.bend
def room.recode(p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +k: Jo.Le(U32.to_nat(Sl.Join.room()), j)) -> Jo.Le(Fs.Prog.room(J.Prog.recode(p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), j)):
  match p:
    case Fs.Prog{+st, +ps}:
      +a = Fs.Inputs.room(Con{i, rs})
      +A = J.Raw(Fs.Prog{st, ps})
      +B = J.Raw(Fs.Prog{Sl.Home.recode(st), J.Parts.recode(ps)})
      +x = Fs.Blocks.room(A)
      Jo.room.le(x, Fs.Blocks.room(B), a, j, l => w => low(A, B, Nat.max(Nat.max(x, a), j), Sl.Join.room(), Jo.le.trans(U32.to_nat(Sl.Join.room()), j, Nat.max(Nat.max(x, a), j), k, l), all.prog(st, ps), w))

def room.both(+x: Nat, +y: Nat, +z: Nat, +j: Nat, h: Jo.Le(z, Nat.max(y, j)), k: Jo.Le(y, Nat.max(x, j))) -> Jo.Le(z, Nat.max(x, j)):
  Jo.le.trans(z, Nat.max(y, j), Nat.max(x, j), h, Jo.max.le(y, j, Nat.max(x, j), k, Jo.max.r(x, j)))

def room.join(~limits: Cfg.Limits, +p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +k: Jo.Le(U32.to_nat(Sl.Join.room()), j)) -> Jo.Le(Fs.Prog.room(J.Prog.join(~limits, p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), j)):
  room.both(Fs.Prog.room(p, i, rs), Fs.Prog.room(J.Prog.mid(~limits, p), i, rs), Fs.Prog.room(J.Prog.join(~limits, p), i, rs), j, room.recode(J.Prog.mid(~limits, p), i, rs, j, k), Jo.room.prog(~limits, p, i, rs, j, k))

# LAW: it asks for no more words than p does, or than a joined block may
def room(~limits: Cfg.Limits, +p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>) -> Jo.Le(Fs.Prog.room(J.Prog.join(~limits, p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144))):
  %Jo.limit() : Jo.Le(Fs.Prog.room(J.Prog.join(~limits, p), i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(_)))
  room.join(~limits, p, i, rs, U32.to_nat(Sl.Join.room()), Jo.le.refl(U32.to_nat(Sl.Join.room())))
