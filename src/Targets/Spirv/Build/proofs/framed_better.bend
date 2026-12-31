# frames in time: Select keeps the frames of a home
# =================================================
#
# A joined or recoded block has the name, the way and the number of values that it had. So what is true of a frame stays true.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Recode/impl.bend as Rc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ./hoist_spec.bend as H
import ./framed_join.bend as Jn
import ./framed_recode.bend as Re

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

# Blocks with other codes
# -----------------------

def Alike(a: Fl.Block, b: Fl.Block) -> Data:
  match a:
    case Fl.Block{+f, +w, +n, _}:
      Sigma<&2, &2, Fl.Code, +d => {b == Fl.Block{f, w, n, d} : Fl.Block}>

def All(as: Bls(), bs: Bls()) -> Data:
  match as bs:
    case Nil{} Nil{}:
      Unit
    case Con{a, r} Con{b, s}:
      K.P2(Alike(a, b), All(r, s))
    case _ _:
      Empty

def alike.self(b: Fl.Block) -> Alike(b, b):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      (c, {==})

def holds.if(z: Bool, +g: Nt.Fn, w: Fl.Way, +m: Nat, +c: Fl.Code, +d: Fl.Code, +n: Nat, -x: Maybe<&2, Fl.Block>, -y: Maybe<&2, Fl.Block>, k: {H.Frame.holds(x, n) == H.Frame.holds(y, n) : Bool}) ->
  {H.Frame.holds(Fl.Block.find.if(z, Fl.Block{g, w, m, c}, u => x), n) == H.Frame.holds(Fl.Block.find.if(z, Fl.Block{g, w, m, d}, u => y), n) : Bool}:
  match z w:
    case True{} Fl.Way.frame{}:
      {==}
    case True{} Fl.Way.run{}:
      {==}
    case True{} Fl.Way.exp{}:
      {==}
    case True{} Fl.Way.fun{+q}:
      {==}
    case False{} +w0:
      k

def holds.head(a: Fl.Block, +b: Fl.Block, +f: Nt.Fn, +n: Nat, -x: Maybe<&2, Fl.Block>, -y: Maybe<&2, Fl.Block>, h: Alike(a, b), k: {H.Frame.holds(x, n) == H.Frame.holds(y, n) : Bool}) ->
  {H.Frame.holds(Fl.Block.find.if(Fl.Block.is_at(a, f), a, u => x), n) == H.Frame.holds(Fl.Block.find.if(Fl.Block.is_at(b, f), b, u => y), n) : Bool}:
  match a:
    case Fl.Block{+g, +w, +m, +c}:
      (+d, e) = h
      %Equal.sym(Fl.Block, b, Fl.Block{g, w, m, d}, e) : {H.Frame.holds(Fl.Block.find.if(Nt.Fn.is_eq(g, f), Fl.Block{g, w, m, c}, u => x), n) == H.Frame.holds(Fl.Block.find.if(Fl.Block.is_at(_, f), _, u => y), n) : Bool}
      holds.if(Nt.Fn.is_eq(g, f), g, w, m, c, d, n, x, y, k)

def holds(as: Bls(), bs: Bls(), +f: Nt.Fn, +n: Nat, s: All(as, bs)) -> {H.Frame.holds(Fl.Block.find(as, f), n) == H.Frame.holds(Fl.Block.find(bs, f), n) : Bool}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +t}:
      (i, j) = s
      holds.head(a, b, f, n, Fl.Block.find(r, f), Fl.Block.find(t, f), i, holds(r, t, f, n, j))
    case Nil{} Con{+b, +t}:
      Empty.absurd({H.Frame.holds(None{}, n) == H.Frame.holds(Fl.Block.find(Con{b, t}, f), n) : Bool}, s)
    case Con{+a, +r} Nil{}:
      Empty.absurd({H.Frame.holds(Fl.Block.find(Con{a, r}, f), n) == H.Frame.holds(None{}, n) : Bool}, s)

def push.move(+f: Nt.Fn, +n: Nat, +as: Bls(), +bs: Bls(), +h: Nt.Home, s: All(as, bs), w: T(H.Push.is_framed(f, n, h, as))) -> T(H.Push.is_framed(f, n, h, bs)):
  %holds(as, bs, f, n, s) : T(Bool.or(H.Fn.is_rt(f), Bool.and(H.Fn.is_of(f, h), _)))
  w

def move(c: Fl.Code, +as: Bls(), +bs: Bls(), +h: Nt.Home, +s: All(as, bs), +w: T(H.Code.is_framed(c, h, as))) -> T(H.Code.is_framed(c, h, bs)):
  match c:
    case Fl.Code.open{_, +d}:
      move(d, as, bs, h, s, w)
    case Fl.Code.split{_, _, +d}:
      move(d, as, bs, h, s, w)
    case Fl.Code.unpair{_, +d}:
      move(d, as, bs, h, s, w)
    case Fl.Code.pair{_, _, +d}:
      move(d, as, bs, h, s, w)
    case Fl.Code.data{_, +d}:
      move(d, as, bs, h, s, w)
    case Fl.Code.rfl{_, +d}:
      move(d, as, bs, h, s, w)
    case Fl.Code.norm{_, +d}:
      move(d, as, bs, h, s, w)
    case Fl.Code.op{_, +d}:
      move(d, as, bs, h, s, w)
    case Fl.Code.push{+f, +xs, +d}:
      +e = K.and.l(H.Push.is_framed(f, List.length(&2, Fl.Atom, xs), h, as), H.Code.is_framed(d, h, as), w)
      K.and.i(H.Push.is_framed(f, List.length(&2, Fl.Atom, xs), h, bs), H.Code.is_framed(d, h, bs), push.move(f, List.length(&2, Fl.Atom, xs), as, bs, h, s, e), move(d, as, bs, h, s, K.and.r(H.Push.is_framed(f, List.length(&2, Fl.Atom, xs), h, as), H.Code.is_framed(d, h, as), w)))
    case Fl.Code.mat{_, _, +x, +y}:
      K.and.i(H.Code.is_framed(x, h, bs), H.Code.is_framed(y, h, bs), move(x, as, bs, h, s, K.and.l(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)), move(y, as, bs, h, s, K.and.r(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)))
    case Fl.Code.more{_, +x, +y}:
      K.and.i(H.Code.is_framed(x, h, bs), H.Code.is_framed(y, h, bs), move(x, as, bs, h, s, K.and.l(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)), move(y, as, bs, h, s, K.and.r(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)))
    case Fl.Code.num{_, _, +x, +y}:
      K.and.i(H.Code.is_framed(x, h, bs), H.Code.is_framed(y, h, bs), move(x, as, bs, h, s, K.and.l(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)), move(y, as, bs, h, s, K.and.r(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)))
    case Fl.Code.test{_, _, _, +x, +y}:
      K.and.i(H.Code.is_framed(x, h, bs), H.Code.is_framed(y, h, bs), move(x, as, bs, h, s, K.and.l(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)), move(y, as, bs, h, s, K.and.r(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)))
    case Fl.Code.len{_, +x, +y}:
      K.and.i(H.Code.is_framed(x, h, bs), H.Code.is_framed(y, h, bs), move(x, as, bs, h, s, K.and.l(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)), move(y, as, bs, h, s, K.and.r(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)))
    case Fl.Code.at{_, _, _, +x, +y}:
      K.and.i(H.Code.is_framed(x, h, bs), H.Code.is_framed(y, h, bs), move(x, as, bs, h, s, K.and.l(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)), move(y, as, bs, h, s, K.and.r(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)))
    case Fl.Code.put{_, _, _, _, +x, +y}:
      K.and.i(H.Code.is_framed(x, h, bs), H.Code.is_framed(y, h, bs), move(x, as, bs, h, s, K.and.l(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)), move(y, as, bs, h, s, K.and.r(H.Code.is_framed(x, h, as), H.Code.is_framed(y, h, as), w)))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      +w2 = K.and.r(H.Code.is_framed(x, h, as), Bool.and(H.Code.is_framed(o, h, as), H.Code.is_framed(y, h, as)), w)
      K.and.i(H.Code.is_framed(x, h, bs), Bool.and(H.Code.is_framed(o, h, bs), H.Code.is_framed(y, h, bs)), move(x, as, bs, h, s, K.and.l(H.Code.is_framed(x, h, as), Bool.and(H.Code.is_framed(o, h, as), H.Code.is_framed(y, h, as)), w)), K.and.i(H.Code.is_framed(o, h, bs), H.Code.is_framed(y, h, bs), move(o, as, bs, h, s, K.and.l(H.Code.is_framed(o, h, as), H.Code.is_framed(y, h, as), w2)), move(y, as, bs, h, s, K.and.r(H.Code.is_framed(o, h, as), H.Code.is_framed(y, h, as), w2))))
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.jump{_, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def move.all(xs: Bls(), +as: Bls(), +bs: Bls(), +h: Nt.Home, +s: All(as, bs), +w: T(H.Blocks.are_framed(xs, h, as))) -> T(H.Blocks.are_framed(xs, h, bs)):
  match xs:
    case Nil{}:
      {==}
    case Con{Fl.Block{+f, +k, +n, +c}, +rest}:
      K.and.i(H.Code.is_framed(c, h, bs), H.Blocks.are_framed(rest, h, bs), move(c, as, bs, h, s, K.and.l(H.Code.is_framed(c, h, as), H.Blocks.are_framed(rest, h, as), w)), move.all(rest, as, bs, h, s, K.and.r(H.Code.is_framed(c, h, as), H.Blocks.are_framed(rest, h, as), w)))

# Joined homes
# ------------

def jn.all(bs: Bls(), +h: Nt.Home, +B: Bls(), +w: T(H.Blocks.are_framed(bs, h, B))) -> Jn.All(bs, h, B):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      (K.and.l(H.Block.is_framed(b, h, B), H.Blocks.are_framed(rest, h, B), w), jn.all(rest, h, B, K.and.r(H.Block.is_framed(b, h, B), H.Blocks.are_framed(rest, h, B), w)))

def go.alike(~limits: Cfg.Limits, bs: Bls(), +g: Nt.Home, +all: Bls()) -> All(bs, Sl.Blocks.join.go(~limits, bs, g, all)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      ((Sl.Walk.code(Sl.Walk.of(g, all, Fl.Block{f, w, n, c}), Sl.Code.join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, g, all)), {==}), go.alike(~limits, rest, g, all))

def go.codes(~limits: Cfg.Limits, bs: Bls(), +g: Nt.Home, +all: Bls(), +h: Nt.Home, +i: Jn.All(all, h, all), +w: T(H.Blocks.are_framed(bs, h, all))) -> T(H.Blocks.are_framed(Sl.Blocks.join.go(~limits, bs, g, all), h, all)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(H.Block.is_framed(Sl.Block.join(~limits, b, g, all), h, all), H.Blocks.are_framed(Sl.Blocks.join.go(~limits, rest, g, all), h, all),
        Jn.block(~limits, b, g, all, h, all, i, K.and.l(H.Block.is_framed(b, h, all), H.Blocks.are_framed(rest, h, all), w)),
        go.codes(~limits, rest, g, all, h, i, K.and.r(H.Block.is_framed(b, h, all), H.Blocks.are_framed(rest, h, all), w)))

# the blocks bs of the home h are fine
def Home(+bs: Bls(), +h: Nt.Home) -> Data:
  T(H.Blocks.are_framed(bs, h, bs))

def joined.if(z: Bool, +js: Bls(), +bs: Bls(), +h: Nt.Home, a: Home(js, h), b: Home(bs, h)) -> Home(Sl.Joined.if(z, js, bs), h):
  match z:
    case True{}:
      a
    case False{}:
      b

def join.all(~limits: Cfg.Limits, +bs: Bls(), +h: Nt.Home, +w: Home(bs, h)) -> Home(Sl.Blocks.join(~limits, bs), h):
  +g = Sl.Blocks.home(bs)
  +js = Sl.Blocks.join.go(~limits, bs, g, bs)
  move.all(js, bs, js, h, go.alike(~limits, bs, g, bs), go.codes(~limits, bs, g, bs, h, jn.all(bs, h, bs, w), w))

def open.join(~limits: Cfg.Limits, z: Bool, +bs: Bls(), +h: Nt.Home, +w: Home(bs, h)) -> Home(Sl.Open.blocks(~limits, z, bs), h):
  match z:
    case True{}:
      joined.if(Sl.Blocks.fit(Sl.Blocks.join(~limits, bs)), Sl.Blocks.join(~limits, bs), bs, h, join.all(~limits, bs, h, w), w)
    case False{}:
      w

# Recoded homes
# -------------

def code.or(z: Bool, +n: Nat, +c: Fl.Code, +d: Fl.Code, +m: U32, +h: Nt.Home, +B: Bls(), +e: {(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}) && Sl.Code.is_small(d, m)) == z : Bool}, w: T(H.Code.is_framed(c, h, B))) -> T(H.Code.is_framed(Sl.Code.or(z, d, c), h, B)):
  match z:
    case True{}:
      Re.walk(c, Rc.Mode.same{}, h, B, d, Rc.Levels.from(n, 0n), n, Nil{}, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}), Sl.Code.is_small(d, m), e), w)
    case False{}:
      w

def near.if(z: Bool, +n: Nat, +c: Fl.Code, +m: U32, +h: Nt.Home, +B: Bls(), w: T(H.Code.is_framed(c, h, B))) -> T(H.Code.is_framed(Sl.Code.near.if(z, c, n, m), h, B)):
  match z:
    case True{}:
      +d = Sl.Code.near(c, n)
      code.or(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}) && Sl.Code.is_small(d, m), n, c, d, m, h, B, {==}, w)
    case False{}:
      w

def re.codes(bs: Bls(), +m: U32, +h: Nt.Home, +B: Bls(), +w: T(H.Blocks.are_framed(bs, h, B))) -> T(H.Blocks.are_framed(Sl.Blocks.recode(bs, m), h, B)):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{+f, +k, +n, +c}, +rest}:
      K.and.i(H.Code.is_framed(Sl.Code.near.if(Sl.Code.wraps(c, False{}), c, n, m), h, B), H.Blocks.are_framed(Sl.Blocks.recode(rest, m), h, B),
        near.if(Sl.Code.wraps(c, False{}), n, c, m, h, B, K.and.l(H.Code.is_framed(c, h, B), H.Blocks.are_framed(rest, h, B), w)), re.codes(rest, m, h, B, K.and.r(H.Code.is_framed(c, h, B), H.Blocks.are_framed(rest, h, B), w)))

def re.alike(bs: Bls(), +m: U32) -> All(bs, Sl.Blocks.recode(bs, m)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +k, +n, +c}, +rest}:
      ((Sl.Code.near.if(Sl.Code.wraps(c, False{}), c, n, m), {==}), re.alike(rest, m))

def open.recode(z: Bool, +bs: Bls(), +m: U32, +h: Nt.Home, +w: Home(bs, h)) -> Home(Sl.Open.recode(z, bs, m), h):
  match z:
    case True{}:
      move.all(Sl.Blocks.recode(bs, m), bs, Sl.Blocks.recode(bs, m), h, re.alike(bs, m), re.codes(bs, m, h, bs, w))
    case False{}:
      w

# Programs
# --------

def home(~limits: Cfg.Limits, +bs: Bls(), +h: Nt.Home, +w: Home(bs, h)) -> Home(Sl.Home.recode(Sl.Home.joined(~limits, bs)), h):
  +js = Sl.Home.joined(~limits, bs)
  open.recode(Sl.Blocks.are_open(js), js, Sl.Join.room(), h, open.join(~limits, Sl.Blocks.are_open(bs), bs, h, w))

def parts(~limits: Cfg.Limits, ps: List<&2, Fs.Part>, +w: T(H.Parts.are_framed(ps))) -> T(H.Parts.are_framed(J.Parts.join(~limits, ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +js = Sl.Home.recode(Sl.Home.joined(~limits, bs))
      K.and.i(H.Blocks.are_framed(js, h, js), H.Parts.are_framed(J.Parts.join(~limits, rest)), home(~limits, bs, h, K.and.l(H.Blocks.are_framed(bs, h, bs), H.Parts.are_framed(rest), w)), parts(~limits, rest, K.and.r(H.Blocks.are_framed(bs, h, bs), H.Parts.are_framed(rest), w)))

# FACT: when the frames of p are fine, those of the program that Select compiles are so too
def prog(~limits: Cfg.Limits, p: Fs.Prog, +w: T(H.Prog.is_framed(p))) -> T(H.Prog.is_framed(J.Prog.join(~limits, p))):
  match p:
    case Fs.Prog{+st, +ps}:
      +js = Sl.Home.recode(Sl.Home.joined(~limits, st))
      K.and.i(H.Blocks.are_framed(js, Nt.Home.rt{}, js), H.Parts.are_framed(J.Parts.join(~limits, ps)), home(~limits, st, Nt.Home.rt{}, K.and.l(H.Blocks.are_framed(st, Nt.Home.rt{}, st), H.Parts.are_framed(ps), w)), parts(~limits, ps, K.and.r(H.Blocks.are_framed(st, Nt.Home.rt{}, st), H.Parts.are_framed(ps), w)))
