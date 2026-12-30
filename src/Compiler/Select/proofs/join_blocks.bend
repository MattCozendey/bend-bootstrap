# selection: the blocks of a program whose homes are joined
# =========================================================
#
# Joining a home keeps the names of its blocks and their order. So the block of a name is the one
# of p, as it was or joined.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/same.bend as Same
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/prog_find.bend as P
import ../../Drive/proofs/run_blocks.bend as Bs
import ../impl.bend as Sl
import ./join_env.bend as E
import ./join_spec.bend as J

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

# Homes
# -----

def home.fn(h: Nt.Home, +u: Nat) -> {P.Fn.home(Nt.Home.fn(h, u)) == h : Nt.Home}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def Name.of(b: Fl.Block) -> Nt.Fn:
  match b:
    case Fl.Block{f, _, _, _}:
      f

def at.name(b: Fl.Block, +f: Nt.Fn, h: T(Fl.Block.is_at(b, f))) -> {Name.of(b) == f : Nt.Fn}:
  match b:
    case Fl.Block{+g, _, _, _}:
      Same.fn.eq(g, f, h)

# an open list has the home of its first block
def open.home(bs: Bls(), +h: Nt.Home, +u: Nat, +n: T(Fs.Blocks.are_of(bs, h, u)), o: T(Sl.Blocks.are_open(bs))) -> {Sl.Blocks.home(bs) == h : Nt.Home}:
  match bs:
    case Nil{}:
      K.ff({Sl.Blocks.home(Nil{}) == h : Nt.Home}, o)
    case Con{Fl.Block{Nt.Fn.def{+s, +k, +i}, +w, +m, +c}, +rest}:
      +b = {Fl.Block{Nt.Fn.def{s, k, i}, w, m, c} : Fl.Block}
      Equal.trans(Nt.Home, Nt.Home.def{s, k}, P.Fn.home(Nt.Home.fn(h, u)), h,
        Equal.cong(Nt.Fn, Nt.Home, f => P.Fn.home(f), Nt.Fn.def{s, k, i}, Nt.Home.fn(h, u), at.name(b, Nt.Home.fn(h, u), K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n))),
        home.fn(h, u))
    case Con{Fl.Block{Nt.Fn.rt{_}, _, _, _}, _}:
      K.ff({Nt.Home.rt{} == h : Nt.Home}, o)

# the blocks of the start are not open
def start.shut(st: Bls(), +u: Nat, +n: T(Fs.Blocks.are_of(st, Nt.Home.rt{}, u))) -> {Sl.Blocks.are_open(st) == False{} : Bool}:
  match st:
    case Nil{}:
      {==}
    case Con{Fl.Block{Nt.Fn.def{+s, +k, +i}, +w, +m, +c}, +rest}:
      K.ff({Sl.Blocks.are_open(Con{Fl.Block{Nt.Fn.def{s, k, i}, w, m, c}, rest}) == False{} : Bool}, n)
    case Con{Fl.Block{Nt.Fn.rt{_}, _, _, _}, _}:
      {==}

def start.same(~limits: Cfg.Limits, +st: Bls(), +u: Nat, n: T(Fs.Blocks.are_of(st, Nt.Home.rt{}, u))) -> {st == Sl.Home.joined(~limits, st) : Bls()}:
  %Equal.sym(Bool, Sl.Blocks.are_open(st), False{}, start.shut(st, u, n)) : {st == Sl.Open.blocks(~limits, _, st) : Bls()}
  {==}

# Each block
# ----------

def One(~limits: Cfg.Limits, +p: Fs.Prog, +b: Fl.Block, +b2: Fl.Block) -> Data:
  K.P2({Name.of(b) == Name.of(b2) : Nt.Fn}, J.Becomes(~limits, p, b, b2))

def Each(~limits: Cfg.Limits, +p: Fs.Prog, as: Bls(), bs: Bls()) -> Data:
  match as bs:
    case Nil{} Nil{}:
      Unit
    case Con{+a, r} Con{+b, s}:
      K.P2(One(~limits, p, a, b), Each(~limits, p, r, s))
    case _ _:
      Empty

def each.refl(~limits: Cfg.Limits, as: Bls(), +p: Fs.Prog) -> Each(~limits, p, as, as):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +r}:
      (({==}, Inl{{==}}), each.refl(~limits, r, p))

def each.app(~limits: Cfg.Limits, as: Bls(), bs: Bls(), +cs: Bls(), +ds: Bls(), +p: Fs.Prog, h: Each(~limits, p, as, bs), k: Each(~limits, p, cs, ds)) -> Each(~limits, p, List.append(&2, Fl.Block, as, cs), List.append(&2, Fl.Block, bs, ds)):
  match as bs:
    case Nil{} Nil{}:
      k
    case Nil{} Con{+b, +s}:
      Empty.absurd(Each(~limits, p, cs, List.append(&2, Fl.Block, Con{b, s}, ds)), h)
    case Con{+a, +r} Nil{}:
      Empty.absurd(Each(~limits, p, List.append(&2, Fl.Block, Con{a, r}, cs), ds), h)
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      (x, each.app(~limits, r, s, cs, ds, p, y, k))

# more parts
def becomes.more(~limits: Cfg.Limits, +st: Bls(), +q: Fs.Part, +ps: Pts(), +a: Fl.Block, +b: Fl.Block, h: J.Becomes(~limits, Fs.Prog{st, ps}, a, b)) -> J.Becomes(~limits, Fs.Prog{st, Con{q, ps}}, a, b):
  match q h:
    case Fs.Part{_, _} Inl{e}:
      Inl{e}
    case Fs.Part{_, _} Inr{w}:
      (+h0, w1) = w
      (+all, w2) = w1
      (i, e) = w2
      Inr{(h0, (all, (Inr{i}, e)))}

def each.more(~limits: Cfg.Limits, as: Bls(), bs: Bls(), +st: Bls(), +q: Fs.Part, +ps: Pts(), h: Each(~limits, Fs.Prog{st, ps}, as, bs)) -> Each(~limits, Fs.Prog{st, Con{q, ps}}, as, bs):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{+b, +s}:
      h
    case Con{+a, +r} Nil{}:
      h
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      (n, z) = x
      ((n, becomes.more(~limits, st, q, ps, a, b, z)), each.more(~limits, r, s, st, q, ps, y))

# Joining a home
# --------------

def join.name(~limits: Cfg.Limits, b: Fl.Block, +h: Nt.Home, +all: Bls()) -> {Name.of(b) == Name.of(Sl.Block.join(~limits, b, h, all)) : Nt.Fn}:
  match b:
    case Fl.Block{_, _, _, _}:
      {==}

def each.join(~limits: Cfg.Limits, bs: Bls(), +p: Fs.Prog, +h: Nt.Home, +all: Bls(), +i: J.In(p, h, all)) -> Each(~limits, p, bs, Sl.Blocks.join.go(~limits, bs, h, all)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      ((join.name(~limits, b, h, all), Inr{(h, (all, (i, {==})))}), each.join(~limits, r, p, h, all, i))

def joined.if(~limits: Cfg.Limits, fit: Bool, +js: Bls(), +bs: Bls(), +p: Fs.Prog, h: Each(~limits, p, bs, js)) -> Each(~limits, p, bs, Sl.Joined.if(fit, js, bs)):
  match fit:
    case True{}:
      h
    case False{}:
      each.refl(~limits, bs, p)

def open.if(~limits: Cfg.Limits, o: Bool, +bs: Bls(), +p: Fs.Prog, +h: Nt.Home, +n: T(Fs.Blocks.are_of(bs, h, 0n)), +e: {Sl.Blocks.are_open(bs) == o : Bool}, +i: J.In(p, h, bs)) -> Each(~limits, p, bs, Sl.Open.blocks(~limits, o, bs)):
  match o:
    case True{}:
      joined.if(~limits, Sl.Blocks.fit(Sl.Blocks.join(~limits, bs)), Sl.Blocks.join(~limits, bs), bs, p,
        (%Equal.sym(Nt.Home, Sl.Blocks.home(bs), h, open.home(bs, h, 0n, n, e)) : Each(~limits, p, bs, Sl.Blocks.join.go(~limits, bs, _, bs)); each.join(~limits, bs, p, h, bs, i)))
    case False{}:
      each.refl(~limits, bs, p)

def home.each(~limits: Cfg.Limits, +bs: Bls(), +p: Fs.Prog, +h: Nt.Home, n: T(Fs.Blocks.are_of(bs, h, 0n)), i: J.In(p, h, bs)) -> Each(~limits, p, bs, Sl.Home.joined(~limits, bs)):
  open.if(~limits, Sl.Blocks.are_open(bs), bs, p, h, n, {==}, i)

def named.rest(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> T(Fs.Parts.are_named(rest)):
  K.and.r(Bool.and(Bool.and(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h))), Fs.Blocks.are_of(bs, h, 0n)), Fs.Parts.are_named(rest), n)

def named.three(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> T(Bool.and(Bool.and(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h))), Fs.Blocks.are_of(bs, h, 0n))):
  K.and.l(Bool.and(Bool.and(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h))), Fs.Blocks.are_of(bs, h, 0n)), Fs.Parts.are_named(rest), n)

def named.of(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> T(Fs.Blocks.are_of(bs, h, 0n)):
  K.and.r(Bool.and(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h))), Fs.Blocks.are_of(bs, h, 0n), named.three(h, bs, rest, n))

def named.two(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> T(Bool.and(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)))):
  K.and.l(Bool.and(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h))), Fs.Blocks.are_of(bs, h, 0n), named.three(h, bs, rest, n))

def named.rt(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))):
  K.and.l(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), named.two(h, bs, rest, n))

def named.new(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> {Fs.Parts.has(rest, h) == False{} : Bool}:
  P.not.false(Fs.Parts.has(rest, h), K.and.r(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), named.two(h, bs, rest, n)))

def parts.each(~limits: Cfg.Limits, ps: Pts(), +st: Bls(), +n: T(Fs.Parts.are_named(ps))) -> Each(~limits, Fs.Prog{st, ps}, Fs.Parts.blocks(ps), Fs.Parts.blocks(J.Parts.mid(~limits, ps))):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      each.app(~limits, bs, Sl.Home.joined(~limits, bs), Fs.Parts.blocks(rest), Fs.Parts.blocks(J.Parts.mid(~limits, rest)), Fs.Prog{st, Con{Fs.Part{h, bs}, rest}},
        home.each(~limits, bs, Fs.Prog{st, Con{Fs.Part{h, bs}, rest}}, h, named.of(h, bs, rest, n), Inl{({==}, {==})}),
        each.more(~limits, Fs.Parts.blocks(rest), Fs.Parts.blocks(J.Parts.mid(~limits, rest)), st, Fs.Part{h, bs}, rest, parts.each(~limits, rest, st, named.rest(h, bs, rest, n))))

# all blocks of a program
def whole(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +n: T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), m: T(Fs.Parts.are_named(ps))) -> Each(~limits, Fs.Prog{st, ps}, J.Raw(Fs.Prog{st, ps}), J.Mid(~limits, Fs.Prog{st, ps})):
  +p = {Fs.Prog{st, ps} : Fs.Prog}
  +a = List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))
  +b = List.append(&2, Fl.Block, Sl.Home.joined(~limits, st), Fs.Parts.blocks(J.Parts.mid(~limits, ps)))
  +l = {Con{Fl.Rt.thunk(), Nil{}} : Bls()}
  each.app(~limits, Fl.Rt.blocks(), Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), b}), p, each.refl(~limits, Fl.Rt.blocks(), p),
    each.app(~limits, Fl.Rt.lists(), Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}, Con{Fl.Rt.thunk(), b}, p, each.refl(~limits, Fl.Rt.lists(), p),
      each.app(~limits, l, l, a, b, p, each.refl(~limits, l, p),
        each.app(~limits, st, Sl.Home.joined(~limits, st), Fs.Parts.blocks(ps), Fs.Parts.blocks(J.Parts.mid(~limits, ps)), p, (%start.same(~limits, st, Fs.Prog.start(), n) : Each(~limits, p, st, _); each.refl(~limits, st, p)), parts.each(~limits, ps, st, m)))))

# Finding
# -------

def is.name(b: Fl.Block, +f: Nt.Fn) -> {Fl.Block.is_at(b, f) == Nt.Fn.is_eq(Name.of(b), f) : Bool}:
  match b:
    case Fl.Block{_, _, _, _}:
      {==}

def is.same(+a: Fl.Block, +b: Fl.Block, +f: Nt.Fn, e: {Name.of(a) == Name.of(b) : Nt.Fn}) -> {Fl.Block.is_at(a, f) == Fl.Block.is_at(b, f) : Bool}:
  %Equal.sym(Bool, Fl.Block.is_at(b, f), Nt.Fn.is_eq(Name.of(b), f), is.name(b, f)) : {Fl.Block.is_at(a, f) == _ : Bool}
  %e : {Fl.Block.is_at(a, f) == Nt.Fn.is_eq(_, f) : Bool}
  is.name(a, f)

def pairs.if(~limits: Cfg.Limits, hit: Bool, +p: Fs.Prog, +a: Fl.Block, +b: Fl.Block, +x: May(), +y: May(), h: J.Becomes(~limits, p, a, b), k: J.Pairs(~limits, p, x, y)) -> J.Pairs(~limits, p, Fl.Block.find.if(hit, a, u => x), Fl.Block.find.if(hit, b, u => y)):
  match hit:
    case True{}:
      h
    case False{}:
      k

def pairs(~limits: Cfg.Limits, as: Bls(), bs: Bls(), +p: Fs.Prog, +f: Nt.Fn, h: Each(~limits, p, as, bs)) -> J.Pairs(~limits, p, Fl.Block.find(as, f), Fl.Block.find(bs, f)):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{+b, +s}:
      Empty.absurd(J.Pairs(~limits, p, None{}, Fl.Block.find(Con{b, s}, f)), h)
    case Con{+a, +r} Nil{}:
      Empty.absurd(J.Pairs(~limits, p, Fl.Block.find(Con{a, r}, f), None{}), h)
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      (n, z) = x
      %is.same(a, b, f, n) : J.Pairs(~limits, p, Fl.Block.find.if(Fl.Block.is_at(a, f), a, u => Fl.Block.find(r, f)), Fl.Block.find.if(_, b, u => Fl.Block.find(s, f)))
      pairs.if(~limits, Fl.Block.is_at(a, f), p, a, b, Fl.Block.find(r, f), Fl.Block.find(s, f), z, pairs(~limits, r, s, p, f, y))

# Well formed programs
# --------------------

def Ok.names(+st: Bls(), +ps: Pts()) -> Bool:
  Bool.and(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(ps))

def Ok.first(+bs: Bls()) -> Bool:
  Fs.Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Fs.Prog.start()}), 1n)

def Ok.all(+st: Bls(), +ps: Pts(), +bs: Bls()) -> Bool:
  Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), bs)

def ok.start(+st: Bls(), +ps: Pts(), +bs: Bls(), ok: T(Fs.Prog.is_ok.of(st, ps, bs))) -> T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())):
  K.and.l(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(ps), K.and.l(Ok.names(st, ps), Ok.first(bs), K.and.l(Bool.and(Ok.names(st, ps), Ok.first(bs)), Ok.all(st, ps, bs), ok)))

def ok.parts(+st: Bls(), +ps: Pts(), +bs: Bls(), ok: T(Fs.Prog.is_ok.of(st, ps, bs))) -> T(Fs.Parts.are_named(ps)):
  K.and.r(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(ps), K.and.l(Ok.names(st, ps), Ok.first(bs), K.and.l(Bool.and(Ok.names(st, ps), Ok.first(bs)), Ok.all(st, ps, bs), ok)))

def ok.first(+st: Bls(), +ps: Pts(), +bs: Bls(), ok: T(Fs.Prog.is_ok.of(st, ps, bs))) -> T(Ok.first(bs)):
  K.and.r(Ok.names(st, ps), Ok.first(bs), K.and.l(Bool.and(Ok.names(st, ps), Ok.first(bs)), Ok.all(st, ps, bs), ok))

def ok.all(+st: Bls(), +ps: Pts(), +bs: Bls(), ok: T(Fs.Prog.is_ok.of(st, ps, bs))) -> T(Ok.all(st, ps, bs)):
  K.and.r(Bool.and(Ok.names(st, ps), Ok.first(bs)), Ok.all(st, ps, bs), ok)

def same(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +f: Nt.Fn) -> J.Pairs(~limits, Fs.Prog{st, ps}, Fl.Block.find(J.Raw(Fs.Prog{st, ps}), f), Fl.Block.find(J.Mid(~limits, Fs.Prog{st, ps}), f)):
  +p0 = {Fs.Prog{st, ps} : Fs.Prog}
  pairs(~limits, J.Raw(p0), J.Mid(~limits, p0), p0, f, whole(~limits, st, ps, ok.start(st, ps, J.Raw(p0), ok), ok.parts(st, ps, J.Raw(p0), ok)))

def J.a_joined_block_is_the_block(limits, p, ok, f):
  match p:
    case Fs.Prog{+st, +ps}:
      same(~limits, st, ps, ok, f)

# The blocks of a home
# --------------------

def or.right(a: Bool, -b: Bool, h: T(b)) -> T(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def among.has(ps: Pts(), +h: Nt.Home, +all: Bls(), i: J.Among(ps, h, all)) -> T(Fs.Parts.has(ps, h)):
  match ps:
    case Nil{}:
      Empty.absurd(T(Fs.Parts.has(Nil{}, h)), i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (e, _) = x
          %Equal.sym(Nt.Home, g, h, e) : T(Bool.or(Nt.Home.is_eq(_, h), Fs.Parts.has(rest, h)))
          %Equal.sym(Bool, Nt.Home.is_eq(h, h), True{}, Same.home.refl(h)) : T(Bool.or(_, Fs.Parts.has(rest, h)))
          {==}
        case Inr{j}:
          or.right(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), among.has(rest, h, all, j))

def among.of(ps: Pts(), +h: Nt.Home, +all: Bls(), i: J.Among(ps, h, all), +n: T(Fs.Parts.are_named(ps))) -> K.P2(T(Fs.Blocks.are_of(all, h, 0n)), T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))):
  match ps:
    case Nil{}:
      Empty.absurd(K.P2(T(Fs.Blocks.are_of(all, h, 0n)), T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))), i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (e, q) = x
          %e : K.P2(T(Fs.Blocks.are_of(all, _, 0n)), T(Bool.not(Nt.Home.is_eq(_, Nt.Home.rt{}))))
          %q : K.P2(T(Fs.Blocks.are_of(_, g, 0n)), T(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))))
          (named.of(g, bs, rest, n), named.rt(g, bs, rest, n))
        case Inr{j}:
          among.of(rest, h, all, j, named.rest(g, bs, rest, n))

# a home of the parts after g is another one
def other.go(z: Bool, +g: Nt.Home, +h: Nt.Home, +rest: Pts(), +e: {Nt.Home.is_eq(g, h) == z : Bool}, a: {Fs.Parts.has(rest, g) == False{} : Bool}, b: T(Fs.Parts.has(rest, h))) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Fs.Parts.has(rest, h), False{}, Equal.sym(Bool, Fs.Parts.has(rest, h), True{}, b),
        (%Same.home.eq(g, h, e) : {Fs.Parts.has(rest, _) == False{} : Bool}; a)))

def among.find(ps: Pts(), +h: Nt.Home, +all: Bls(), +u: Nat, i: J.Among(ps, h, all), +n: T(Fs.Parts.are_named(ps))) -> {Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)) == Fl.Block.find(all, Nt.Home.fn(h, u)) : May()}:
  match ps:
    case Nil{}:
      Empty.absurd({Fl.Block.find(Fs.Parts.blocks(Nil{}), Nt.Home.fn(h, u)) == Fl.Block.find(all, Nt.Home.fn(h, u)) : May()}, i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (e, q) = x
          %q : {Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), Nt.Home.fn(h, u)) == Fl.Block.find(_, Nt.Home.fn(h, u)) : May()}
          %e : {Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), Nt.Home.fn(_, u)) == Fl.Block.find(bs, Nt.Home.fn(_, u)) : May()}
          P.find.first(bs, Fs.Parts.blocks(rest), Nt.Home.fn(g, u), P.parts.none(rest, g, u, named.new(g, bs, rest, n), named.rest(g, bs, rest, n)))
        case Inr{+j}:
          Equal.trans(May(), Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), Nt.Home.fn(h, u)), Fl.Block.find(Fs.Parts.blocks(rest), Nt.Home.fn(h, u)), Fl.Block.find(all, Nt.Home.fn(h, u)),
            P.find.skip(bs, Fs.Parts.blocks(rest), Nt.Home.fn(h, u), P.find.other(bs, g, 0n, h, u, other.go(Nt.Home.is_eq(g, h), g, h, rest, {==}, named.new(g, bs, rest, n), among.has(rest, h, all, j)), named.of(g, bs, rest, n))),
            among.find(rest, h, all, u, j, named.rest(g, bs, rest, n)))

# the block at the place i of a home has the number i
def lt.add(+i: Nat, +m: Nat) -> {Nat.is_eq(m, 1n+Nat.add(i, m)) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      %Equal.sym(Nat, Nat.add(i, 1n+q), 1n+Nat.add(i, q), K.add.succ(i, q)) : {Nat.is_eq(q, _) == False{} : Bool}
      lt.add(i, q)

def get.find(bs: Bls(), +h: Nt.Home, +m: Nat, i: Nat, +b: Fl.Block, +n: T(Fs.Blocks.are_of(bs, h, m)), e: {List.get(&2, Fl.Block, bs, i) == Some{b} : May()}) -> {Fl.Block.find(bs, Nt.Home.fn(h, Nat.add(i, m))) == Some{b} : May()}:
  match bs i:
    case Nil{} _:
      e
    case Con{+c, +rest} 0n:
      %Equal.sym(Bool, Fl.Block.is_at(c, Nt.Home.fn(h, m)), True{}, K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, m)), Fs.Blocks.are_of(rest, h, 1n+m), n)) : {Fl.Block.find.if(_, c, u => Fl.Block.find(rest, Nt.Home.fn(h, m))) == Some{b} : May()}
      e
    case Con{+c, +rest} 1n+(+j):
      +f = Nt.Home.fn(h, 1n+Nat.add(j, m))
      %Equal.sym(Bool, Fl.Block.is_at(c, f), False{}, Equal.trans(Bool, Fl.Block.is_at(c, f), Nt.Fn.is_eq(Nt.Home.fn(h, m), f), False{},
        P.at.name(c, Nt.Home.fn(h, m), f, K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, m)), Fs.Blocks.are_of(rest, h, 1n+m), n)),
        Equal.trans(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, m), f), Nat.is_eq(m, 1n+Nat.add(j, m)), False{}, Bs.fn.number(h, m, 1n+Nat.add(j, m)), lt.add(j, m)))) : {Fl.Block.find.if(_, c, u => Fl.Block.find(rest, f)) == Some{b} : May()}
      %K.add.succ(j, m) : {Fl.Block.find(rest, Nt.Home.fn(h, _)) == Some{b} : May()}
      get.find(rest, h, 1n+m, j, b, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, m)), Fs.Blocks.are_of(rest, h, 1n+m), n), e)

# what Select finds in a home
def At(+all: Bls(), +f: Nt.Fn, +h: Nt.Home, +b: Fl.Block) -> Data:
  K.P2({f == Nt.Home.fn(h, Sl.Fn.num(f)) : Nt.Fn}, {List.get(&2, Fl.Block, all, Sl.Fn.num(f)) == Some{b} : May()})

def at.if(z: Bool, +all: Bls(), +f: Nt.Fn, +h: Nt.Home, +b: Fl.Block, +q: {Nt.Fn.is_eq(f, Nt.Home.fn(h, Sl.Fn.num(f))) == z : Bool}, e: {Sl.Block.at.if(z, List.get(&2, Fl.Block, all, Sl.Fn.num(f))) == Some{b} : May()}) -> At(all, f, h, b):
  match z:
    case True{}:
      (Same.fn.eq(f, Nt.Home.fn(h, Sl.Fn.num(f)), q), e)
    case False{}:
      K.none.some(Fl.Block, At(all, f, h, b), b, e)

def at.get(+all: Bls(), +f: Nt.Fn, +h: Nt.Home, +b: Fl.Block, e: {Sl.Block.at(all, f, h) == Some{b} : May()}) -> At(all, f, h, b):
  at.if(Nt.Fn.is_eq(f, Nt.Home.fn(h, Sl.Fn.num(f))), all, f, h, b, {==}, e)

# the blocks of a home of a def are not among those of the start
def raw.skip(h: Nt.Home, +st: Bls(), +ps: Pts(), +u: Nat, +a: T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) ->
  {Fl.Block.find(J.Raw(Fs.Prog{st, ps}), Nt.Home.fn(h, u)) == Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)) : May()}:
  match h:
    case Nt.Home.def{+s, +k}:
      P.find.skip(st, Fs.Parts.blocks(ps), Nt.Fn.def{s, k, u}, P.find.other(st, Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, a))
    case Nt.Home.rt{}:
      K.ff({Fl.Block.find(J.Raw(Fs.Prog{st, ps}), Nt.Fn.rt{u}) == Fl.Block.find(Fs.Parts.blocks(ps), Nt.Fn.rt{u}) : May()}, r)

def there(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +b: Fl.Block, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +i: J.Among(ps, h, all), at: At(all, f, h, b)) ->
  {Fl.Block.find(J.Raw(Fs.Prog{st, ps}), f) == Some{b} : May()}:
  (e, g) = at
  +a = ok.start(st, ps, J.Raw(Fs.Prog{st, ps}), ok)
  +n = ok.parts(st, ps, J.Raw(Fs.Prog{st, ps}), ok)
  +u = Sl.Fn.num(f)
  +o = among.of(ps, h, all, i, n)
  +o1 = K.p2.fst(T(Fs.Blocks.are_of(all, h, 0n)), T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), o)
  +o2 = K.p2.snd(T(Fs.Blocks.are_of(all, h, 0n)), T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), o)
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), e) : {Fl.Block.find(J.Raw(Fs.Prog{st, ps}), _) == Some{b} : May()}
  Equal.trans(May(), Fl.Block.find(J.Raw(Fs.Prog{st, ps}), Nt.Home.fn(h, u)), Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)), Some{b}, raw.skip(h, st, ps, u, a, o2),
    Equal.trans(May(), Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)), Fl.Block.find(all, Nt.Home.fn(h, u)), Some{b}, among.find(ps, h, all, u, i, n),
      (%K.add.zero(u) : {Fl.Block.find(all, Nt.Home.fn(h, _)) == Some{b} : May()}; get.find(all, h, 0n, u, b, o1, g))))

def J.a_block_of_a_home_is_there(p, ok, h, all, home, f, b, at):
  match p:
    case Fs.Prog{+st, +ps}:
      there(st, ps, h, all, f, b, ok, home, at.get(all, f, h, b, at))
