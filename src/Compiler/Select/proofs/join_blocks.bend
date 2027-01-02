# selection: the blocks of a program whose homes are joined
# =========================================================
#
# Joining a home keeps the names of its blocks and their order. So the block of a name is the one
# of p, as it was or joined.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/name_eq.bend as Ne
import ../../Drive/proofs/prog_find.bend as P
import ../../Drive/proofs/prog_opt.bend as O
import ../../Drive/proofs/run_blocks.bend as Bs
import ../impl.bend as Sl
import ./join_env.bend as E
import ./join_spec.bend as J
import ../../../Shared/proofs/split.bend as By
import ./find.bend as Sfind
import ../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Name.of(b: Fl.Block) -> Nt.Fn:
  match b:
    case Fl.Block{f, _, _, _}:
      f

# the blocks of the start are not open
def start.shut(st: Bls(), +u: Nat, +n: K.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, u))) -> K.No(Sl.Blocks.are_open(st)):
  match st:
    case Nil{}:
      {==}
    case Con{Fl.Block{Nt.Fn.def{_, _, _}, _, _, _}, _}:
      K.ff(K.No(Sl.Blocks.are_open(st)), n)
    case Con{Fl.Block{Nt.Fn.rt{_}, _, _, _}, _}:
      {==}

def start.same(+st: Bls(), +u: Nat, n: K.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, u))) -> {st == Sl.Home.joined(st) : Bls()}:
  %Equal.sym(Bool, Sl.Blocks.are_open(st), False{}, start.shut(st, u, n)) : {st == Sl.Open.blocks(_, st) : Bls()}
  {==}

def Each(+p: Fs.Prog, as: Bls(), bs: Bls()) -> Data:
  match as bs:
    case Nil{} Nil{}:
      Unit
    case Con{+a, r} Con{+b, s}:
      K.P2(K.P2({Name.of(a) == Name.of(b) : Nt.Fn}, J.Becomes(p, a, b)), Each(p, r, s))
    case _ _:
      Empty

def each.refl(as: Bls(), +p: Fs.Prog) -> Each(p, as, as):
  match as:
    case Nil{}:
      Unit{}
    case Con{_, +r}:
      (({==}, Inl{{==}}), each.refl(r, p))

def each.app(as: Bls(), bs: Bls(), +cs: Bls(), +ds: Bls(), +p: Fs.Prog, h: Each(p, as, bs), k: Each(p, cs, ds)) -> Each(p, Te.append.of2(as, cs), Te.append.of2(bs, ds)):
  match as bs:
    case Nil{} Nil{}:
      k
    case Nil{} Con{_, _}:
      Empty.absurd(Each(p, cs, Te.append.of2(bs, ds)), h)
    case Con{_, _} Nil{}:
      Empty.absurd(Each(p, Te.append.of2(as, cs), ds), h)
    case Con{_, +r} Con{_, +s}:
      (x, y) = h
      (x, each.app(r, s, cs, ds, p, y, k))

def each.more(as: Bls(), bs: Bls(), +st: Bls(), +q: Fs.Part, +ps: Pts(), h: Each(Fs.Prog{st, ps}, as, bs)) -> Each(Fs.Prog{st, Con{q, ps}}, as, bs):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      h
    case Con{_, _} Nil{}:
      h
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      (n, z) = x
      ((n, {\{Fs.Part: _ => _ => \{Inl: e => Inl{e}; \{Inr: \{Tuple: h0 => \{Tuple: all => \{Tuple: i => e => Inr{(h0, (all, (Inr{i}, e)))}; \{}}; \{}}; \{}}; \{}}}; \{}} : @+q2: Fs.Part -> @h2: J.Becomes(Fs.Prog{st, ps}, a, b) -> J.Becomes(Fs.Prog{st, Con{q2, ps}}, a, b)}(q, z)), each.more(r, s, st, q, ps, y))

def each.join(bs: Bls(), +p: Fs.Prog, +h: Nt.Home, +all: Bls(), +i: J.In(p, h, all)) -> Each(p, bs, Sl.Blocks.join.go(bs, h, all)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (({\{Fl.Block: _ => _ => _ => _ => {==}; \{}} : @b2: Fl.Block -> {Name.of(b2) == Name.of(Sl.Block.join(b2, h, all)) : Nt.Fn}}(b), Inr{(h, (all, (i, {==})))}), each.join(r, p, h, all, i))

def home.each(+bs: Bls(), +p: Fs.Prog, +h: Nt.Home, n: K.Yes(Fs.Blocks.are_of(bs, h, 0n)), i: J.In(p, h, bs)) -> Each(p, bs, Sl.Home.joined(bs)):
  By.bool.of(Sl.Blocks.are_open(bs), o => Each(p, bs, Sl.Open.blocks(o, bs)), +e => By.bool(Sl.Blocks.fit(Sl.Blocks.join(bs)), fit => Each(p, bs, Sl.Joined.if(fit, Sl.Blocks.join(bs), bs)), (%Equal.sym(Nt.Home, Sl.Blocks.home(bs), h, {\{Nil: n2 => o2 => K.ff({Sl.Blocks.home(Nil{}) == h : Nt.Home}, o2); \{Con: \{Fl.Block: \{Nt.Fn.def: +s => +k => +i2 => w => m => c => rest => n2 => o2 => (+b = {Fl.Block{Nt.Fn.def{s, k, i2}, w, m, c} : Fl.Block}; Equal.trans(Nt.Home, Nt.Home.def{s, k}, P.Fn.home(Nt.Home.fn(h, 0n)), h, (%Sfind.at.name(b, Nt.Home.fn(h, 0n), K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, 0n)), Fs.Blocks.are_of(rest, h, 1n+0n), n2)) : {P.Fn.home(Nt.Fn.def{s, k, i2}) == P.Fn.home(_) : Nt.Home}; {==}), {\{Nt.Home.def: _ => _ => {==}; \{Nt.Home.rt: {==}; \{}}} : @h2: Nt.Home -> {P.Fn.home(Nt.Home.fn(h2, 0n)) == h2 : Nt.Home}}(h))); \{Nt.Fn.rt: _ => _ => _ => _ => _ => n2 => o2 => K.ff({Nt.Home.rt{} == h : Nt.Home}, o2); \{}}}; \{}}; \{}}} : @bs2: Bls() -> @+n2: K.Yes(Fs.Blocks.are_of(bs2, h, 0n)) -> @o2: K.Yes(Sl.Blocks.are_open(bs2)) -> {Sl.Blocks.home(bs2) == h : Nt.Home}}(bs, n, e)) : Each(p, bs, Sl.Blocks.join.go(bs, _, bs)); each.join(bs, p, h, bs, i)), each.refl(bs, p)), e => each.refl(bs, p))

def named.rest(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: K.Yes(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> K.Yes(Fs.Parts.are_named(rest)):
  K.and.r(Bool.and(Bool.and(Te2.not.rt(h), Te2.not.of2(rest, h)), Fs.Blocks.are_of(bs, h, 0n)), Fs.Parts.are_named(rest), n)

def named.three(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: K.Yes(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> K.Yes(Bool.and(Bool.and(Te2.not.rt(h), Te2.not.of2(rest, h)), Fs.Blocks.are_of(bs, h, 0n))):
  K.and.l(Bool.and(Bool.and(Te2.not.rt(h), Te2.not.of2(rest, h)), Fs.Blocks.are_of(bs, h, 0n)), Fs.Parts.are_named(rest), n)

def named.of(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: K.Yes(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> K.Yes(Fs.Blocks.are_of(bs, h, 0n)):
  K.and.r(Bool.and(Te2.not.rt(h), Te2.not.of2(rest, h)), Fs.Blocks.are_of(bs, h, 0n), named.three(h, bs, rest, n))

def named.two(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: K.Yes(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> K.Yes(Bool.and(Te2.not.rt(h), Te2.not.of2(rest, h))):
  K.and.l(Bool.and(Te2.not.rt(h), Te2.not.of2(rest, h)), Fs.Blocks.are_of(bs, h, 0n), named.three(h, bs, rest, n))

def named.new(+h: Nt.Home, +bs: Bls(), +rest: Pts(), n: K.Yes(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> K.No(Fs.Parts.has(rest, h)):
  K.not.t(Fs.Parts.has(rest, h), K.and.r(Te2.not.rt(h), Te2.not.of2(rest, h), named.two(h, bs, rest, n)))

def parts.each(ps: Pts(), +st: Bls(), +n: K.Yes(Fs.Parts.are_named(ps))) -> Each(Fs.Prog{st, ps}, Fs.Parts.blocks(ps), Fs.Parts.blocks(J.Parts.mid(ps))):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      each.app(bs, Sl.Home.joined(bs), Fs.Parts.blocks(rest), Fs.Parts.blocks(J.Parts.mid(rest)), Fs.Prog{st, ps},
        home.each(bs, Fs.Prog{st, ps}, h, named.of(h, bs, rest, n), Inl{({==}, {==})}),
        each.more(Fs.Parts.blocks(rest), Fs.Parts.blocks(J.Parts.mid(rest)), st, Fs.Part{h, bs}, rest, parts.each(rest, st, named.rest(h, bs, rest, n))))

# all blocks of a program
def whole(+st: Bls(), +ps: Pts(), +n: K.Yes(Te2.are_of.rt(st)), m: K.Yes(Fs.Parts.are_named(ps))) -> Each(Fs.Prog{st, ps}, J.Raw(Fs.Prog{st, ps}), J.Mid(Fs.Prog{st, ps})):
  +p = {Fs.Prog{st, ps} : Fs.Prog}
  +a = Te2.append.of2(st, ps)
  +b = List.append(&2, Fl.Block, Sl.Home.joined(st), Fs.Parts.blocks(J.Parts.mid(ps)))
  +l = {Con{Fl.Rt.thunk(), Nil{}} : Bls()}
  each.app(Fl.Rt.blocks(), Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), b}), p, each.refl(Fl.Rt.blocks(), p),
    each.app(Fl.Rt.lists(), Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}, Con{Fl.Rt.thunk(), b}, p, each.refl(Fl.Rt.lists(), p),
      each.app(l, l, a, b, p, each.refl(l, p),
        each.app(st, Sl.Home.joined(st), Fs.Parts.blocks(ps), Fs.Parts.blocks(J.Parts.mid(ps)), p, (%start.same(st, Fs.Prog.start(), n) : Each(p, st, _); each.refl(st, p)), parts.each(ps, st, m)))))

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

def pairs(as: Bls(), bs: Bls(), +p: Fs.Prog, +f: Nt.Fn, h: Each(p, as, bs)) -> J.Pairs(p, Fl.Block.find(as, f), Fl.Block.find(bs, f)):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      Empty.absurd(J.Pairs(p, None{}, Fl.Block.find(bs, f)), h)
    case Con{_, _} Nil{}:
      Empty.absurd(J.Pairs(p, Fl.Block.find(as, f), None{}), h)
    case Con{+a, +r} Con{+b, +s}:
      (x, y) = h
      (n, z) = x
      %is.same(a, b, f, n) : J.Pairs(p, Fl.Block.find.if(Fl.Block.is_at(a, f), a, u => Fl.Block.find(r, f)), Fl.Block.find.if(_, b, u => Fl.Block.find(s, f)))
      By.bool(Fl.Block.is_at(a, f), hit => J.Pairs(p, Fl.Block.find.if(hit, a, u2 => Fl.Block.find(r, f)), Fl.Block.find.if(hit, b, u2 => Fl.Block.find(s, f))), z, pairs(r, s, p, f, y))

# Well formed programs
# --------------------

def Ok.names(+st: Bls(), +ps: Pts()) -> Bool:
  Bool.and(Te2.are_of.rt(st), Fs.Parts.are_named(ps))

def Ok.first(+bs: Bls()) -> Bool:
  Fs.Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Fs.Prog.start()}), 1n)

def Ok.all(+st: Bls(), +ps: Pts(), +bs: Bls()) -> Bool:
  Fs.Blocks.are_ok(Te2.append.of2(st, ps), bs)

def ok.start(+st: Bls(), +ps: Pts(), +bs: Bls(), ok: K.Yes(Fs.Prog.is_ok.of(st, ps, bs))) -> K.Yes(Te2.are_of.rt(st)):
  K.and.l(Te2.are_of.rt(st), Fs.Parts.are_named(ps), K.and.l(Ok.names(st, ps), Ok.first(bs), K.and.l(Bool.and(Ok.names(st, ps), Ok.first(bs)), Ok.all(st, ps, bs), ok)))

def ok.parts(+st: Bls(), +ps: Pts(), +bs: Bls(), ok: K.Yes(Fs.Prog.is_ok.of(st, ps, bs))) -> K.Yes(Fs.Parts.are_named(ps)):
  K.and.r(Te2.are_of.rt(st), Fs.Parts.are_named(ps), K.and.l(Ok.names(st, ps), Ok.first(bs), K.and.l(Bool.and(Ok.names(st, ps), Ok.first(bs)), Ok.all(st, ps, bs), ok)))

def ok.first(+st: Bls(), +ps: Pts(), +bs: Bls(), ok: K.Yes(Fs.Prog.is_ok.of(st, ps, bs))) -> K.Yes(Ok.first(bs)):
  K.and.r(Ok.names(st, ps), Ok.first(bs), K.and.l(Bool.and(Ok.names(st, ps), Ok.first(bs)), Ok.all(st, ps, bs), ok))

def ok.all(+st: Bls(), +ps: Pts(), +bs: Bls(), ok: K.Yes(Fs.Prog.is_ok.of(st, ps, bs))) -> K.Yes(Ok.all(st, ps, bs)):
  K.and.r(Bool.and(Ok.names(st, ps), Ok.first(bs)), Ok.all(st, ps, bs), ok)

def same(+st: Bls(), +ps: Pts(), +ok: K.Yes(Fs.Prog.is_ok(Fs.Prog{st, ps})), +f: Nt.Fn) -> J.Pairs(Fs.Prog{st, ps}, Fl.Block.find(J.Raw(Fs.Prog{st, ps}), f), Fl.Block.find(J.Mid(Fs.Prog{st, ps}), f)):
  +p0 = {Fs.Prog{st, ps} : Fs.Prog}
  pairs(J.Raw(p0), J.Mid(p0), p0, f, whole(st, ps, ok.start(st, ps, J.Raw(p0), ok), ok.parts(st, ps, J.Raw(p0), ok)))

def J.a_joined_block_is_the_block(p, ok, f):
  match p:
    case Fs.Prog{+st, +ps}:
      same(st, ps, ok, f)

def among.has(ps: Pts(), +h: Nt.Home, +all: Bls(), i: J.Among(ps, h, all)) -> K.Yes(Fs.Parts.has(ps, h)):
  match ps:
    case Nil{}:
      Empty.absurd(K.Yes(Fs.Parts.has(ps, h)), i)
    case Con{Fs.Part{+g, _}, +rest}:
      match i:
        case Inl{x}:
          (e, _) = x
          %Equal.sym(Nt.Home, g, h, e) : K.Yes(Bool.or(Nt.Home.is_eq(_, h), Fs.Parts.has(rest, h)))
          %Equal.sym(Bool, Nt.Home.is_eq(h, h), True{}, O.fn.refl(Nt.Home.fn(h, 0n))) : K.Yes(Bool.or(_, Fs.Parts.has(rest, h)))
          {==}
        case Inr{j}:
          By.bool(Nt.Home.is_eq(g, h), a => K.Yes(Bool.or(a, Fs.Parts.has(rest, h))), {==}, among.has(rest, h, all, j))

def among.of(ps: Pts(), +h: Nt.Home, +all: Bls(), i: J.Among(ps, h, all), +n: K.Yes(Fs.Parts.are_named(ps))) -> K.P2(K.Yes(Fs.Blocks.are_of(all, h, 0n)), K.Yes(Te2.not.rt(h))):
  match ps:
    case Nil{}:
      Empty.absurd(K.P2(K.Yes(Fs.Blocks.are_of(all, h, 0n)), K.Yes(Te2.not.rt(h))), i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (e, q) = x
          %e : K.P2(K.Yes(Fs.Blocks.are_of(all, _, 0n)), K.Yes(Bool.not(Nt.Home.is_eq(_, Nt.Home.rt{}))))
          %q : K.P2(K.Yes(Fs.Blocks.are_of(_, g, 0n)), K.Yes(Te2.not.rt(g)))
          (named.of(g, bs, rest, n), K.and.l(Te2.not.rt(g), Te2.not.of2(rest, g), named.two(g, bs, rest, n)))
        case Inr{j}:
          among.of(rest, h, all, j, named.rest(g, bs, rest, n))

def among.find(ps: Pts(), +h: Nt.Home, +all: Bls(), +u: Nat, i: J.Among(ps, h, all), +n: K.Yes(Fs.Parts.are_named(ps))) -> {Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)) == Te.find.fn(all, h, u) : May()}:
  match ps:
    case Nil{}:
      Empty.absurd({Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)) == Te.find.fn(all, h, u) : May()}, i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (e, q) = x
          %q : {Fl.Block.find(Te2.append.of2(bs, rest), Nt.Home.fn(h, u)) == Fl.Block.find(_, Nt.Home.fn(h, u)) : May()}
          %e : {Fl.Block.find(Te2.append.of2(bs, rest), Nt.Home.fn(_, u)) == Fl.Block.find(bs, Nt.Home.fn(_, u)) : May()}
          P.find.first(bs, Fs.Parts.blocks(rest), Nt.Home.fn(g, u), P.parts.none(rest, g, u, named.new(g, bs, rest, n), named.rest(g, bs, rest, n)))
        case Inr{+j}:
          %among.find(rest, h, all, u, j, named.rest(g, bs, rest, n)) : {Fl.Block.find(Te2.append.of2(bs, rest), Nt.Home.fn(h, u)) == _ : May()}
          P.find.skip(bs, Fs.Parts.blocks(rest), Nt.Home.fn(h, u), P.find.other(bs, g, 0n, h, u, By.bool.of(Nt.Home.is_eq(g, h), z => K.No(z), +e2 => K.ft(K.No(True{}), (%among.has(rest, h, all, j) : {_ == False{} : Bool}; (%P.home.eq(g, h, e2) : K.No(Fs.Parts.has(rest, _)); named.new(g, bs, rest, n)))), e2 => {==}), named.of(g, bs, rest, n)))

# the block at the place i of a home has the number i
def lt.add(+i: Nat, +m: Nat) -> K.No(Nat.is_eq(m, 1n+Nat.add(i, m))):
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      %Equal.sym(Nat, Nat.add(i, 1n+q), 1n+Nat.add(i, q), K.add.succ(i, q)) : K.No(Nat.is_eq(q, _))
      lt.add(i, q)

def get.find(bs: Bls(), +h: Nt.Home, +m: Nat, i: Nat, +b: Fl.Block, +n: K.Yes(Fs.Blocks.are_of(bs, h, m)), e: {List.get(&2, Fl.Block, bs, i) == Some{b} : May()}) -> {Fl.Block.find(bs, Nt.Home.fn(h, Nat.add(i, m))) == Some{b} : May()}:
  match bs i:
    case Nil{} _:
      e
    case Con{+c, +rest} 0n:
      %Equal.sym(Bool, Te.is_at.fn(c, h, m), True{}, K.and.l(Te.is_at.fn(c, h, m), Fs.Blocks.are_of(rest, h, 1n+m), n)) : {Fl.Block.find.if(_, c, u => Te.find.fn(rest, h, m)) == Some{b} : May()}
      e
    case Con{+c, +rest} 1n+(+j):
      +f = Nt.Home.fn(h, 1n+Nat.add(j, m))
      %Equal.sym(Bool, Fl.Block.is_at(c, f), False{}, (%lt.add(j, m) : {Fl.Block.is_at(c, f) == _ : Bool}; %Bs.fn.number(h, m, 1n+Nat.add(j, m)) : {Fl.Block.is_at(c, f) == _ : Bool}; P.at.name(c, Nt.Home.fn(h, m), f, K.and.l(Te.is_at.fn(c, h, m), Fs.Blocks.are_of(rest, h, 1n+m), n)))) : {Fl.Block.find.if(_, c, u => Fl.Block.find(rest, f)) == Some{b} : May()}
      %K.add.succ(j, m) : {Fl.Block.find(rest, Nt.Home.fn(h, _)) == Some{b} : May()}
      get.find(rest, h, 1n+m, j, b, K.and.r(Te.is_at.fn(c, h, m), Fs.Blocks.are_of(rest, h, 1n+m), n), e)

# what Select finds in a home
def At(+all: Bls(), +f: Nt.Fn, +h: Nt.Home, +b: Fl.Block) -> Data:
  K.P2({f == Nt.Home.fn(h, Sl.Fn.num(f)) : Nt.Fn}, {List.get(&2, Fl.Block, all, Sl.Fn.num(f)) == Some{b} : May()})

def at.get(+all: Bls(), +f: Nt.Fn, +h: Nt.Home, +b: Fl.Block, e: {Sl.Block.at(all, f, h) == Some{b} : May()}) -> At(all, f, h, b):
  By.bool.of(Nt.Fn.is_eq(f, Nt.Home.fn(h, Sl.Fn.num(f))), z => @e2: {Sl.Block.at.if(z, List.get(&2, Fl.Block, all, Sl.Fn.num(f))) == Some{b} : May()} -> At(all, f, h, b), +q => e2 => (Ne.fn.eq(f, Nt.Home.fn(h, Sl.Fn.num(f)), q), e2), q => e2 => K.none.some(Fl.Block, At(all, f, h, b), b, e2))(e)

def there(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +b: Fl.Block, +ok: K.Yes(Fs.Prog.is_ok(Fs.Prog{st, ps})), +i: J.Among(ps, h, all), at: At(all, f, h, b)) ->
  {Fl.Block.find(J.Raw(Fs.Prog{st, ps}), f) == Some{b} : May()}:
  (e, g) = at
  +t2 = Fs.Parts.blocks(ps)
  +t1 = J.Raw(Fs.Prog{st, ps})
  +a = ok.start(st, ps, t1, ok)
  +n = ok.parts(st, ps, t1, ok)
  +u = Sl.Fn.num(f)
  +o = among.of(ps, h, all, i, n)
  +o1 = K.p2.fst(K.Yes(Fs.Blocks.are_of(all, h, 0n)), K.Yes(Te2.not.rt(h)), o)
  +o2 = K.p2.snd(K.Yes(Fs.Blocks.are_of(all, h, 0n)), K.Yes(Te2.not.rt(h)), o)
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), e) : {Fl.Block.find(t1, _) == Some{b} : May()}
  %Equal.trans(May(), Fl.Block.find(t2, Nt.Home.fn(h, u)), Te.find.fn(all, h, u), Some{b}, among.find(ps, h, all, u, i, n),
      (%K.add.zero(u) : {Fl.Block.find(all, Nt.Home.fn(h, _)) == Some{b} : May()}; get.find(all, h, 0n, u, b, o1, g))) : {Fl.Block.find(t1, Nt.Home.fn(h, u)) == _ : May()}
  {\{Nt.Home.def: +s => +k => r2 => P.find.skip(st, t2, Nt.Fn.def{s, k, u}, P.find.other(st, Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, a)); \{Nt.Home.rt: r2 => K.ff({Fl.Block.find(t1, Nt.Fn.rt{u}) == Fl.Block.find(t2, Nt.Fn.rt{u}) : May()}, r2); \{}}} : @h2: Nt.Home -> @r2: K.Yes(Te2.not.rt(h2)) -> {Fl.Block.find(t1, Nt.Home.fn(h2, u)) == Fl.Block.find(t2, Nt.Home.fn(h2, u)) : May()}}(h, o2)

def J.a_block_of_a_home_is_there(p, ok, h, all, home, f, b, at):
  match p:
    case Fs.Prog{+st, +ps}:
      there(st, ps, h, all, f, b, ok, home, at.get(all, f, h, b, at))
