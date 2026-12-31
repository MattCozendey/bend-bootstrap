# A function that only calls functions of a set runs alike in two programs that have them
# ======================================================================================
#
# us: the numbers of functions of the runtime. Neither a role nor the compiler changes them. A code is within us when it
# calls and goes on with no other function, names none by a word, and writes no byte.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Us() -> Data:
  List<&2, Nat>

def Funs() -> Data:
  List<&2, Nt.Fun>

def has(us: Us(), +u: Nat) -> Bool:
  match us:
    case Nil{}:
      False{}
    case Con{v, rest}:
      Nat.is_eq(v, u) || has(rest, u)

def Fn.in(f: Nt.Fn, us: Us()) -> Bool:
  match f:
    case Nt.Fn.rt{u}:
      has(us, u)
    case Nt.Fn.def{_, _, _}:
      False{}

def within(c: Nt.Ins, +us: Us()) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      within(d, us)
    case Nt.Ins.if{_, _, _, h, m}:
      within(h, us) && within(m, us)
    case Nt.Ins.cell{_, _, d}:
      within(d, us)
    case Nt.Ins.call{u, _, d}:
      has(us, u) && within(d, us)
    case Nt.Ins.fix{_, _, _, _, u, _, d}:
      has(us, u) && within(d, us)
    case Nt.Ins.store{_, _, _, d}:
      within(d, us)
    case Nt.Ins.set{_, _, d}:
      within(d, us)
    case Nt.Ins.put{_, _, _, _}:
      False{}
    case Nt.Ins.grow{_, d}:
      within(d, us)
    case Nt.Ins.flat_get{_, d}:
      within(d, us)
    case Nt.Ins.flat_set{_, _, d}:
      within(d, us)
    case Nt.Ins.flat_grow{_, d}:
      within(d, us)
    case Nt.Ins.jump{f, _}:
      Fn.in(f, us)
    case Nt.Ins.goto{_, _}:
      False{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def Code.within(d: Maybe<&2, Nt.Fun>, +us: Us()) -> Bool:
  match d:
    case Some{Nt.Fun{_, _, c}}:
      within(c, us)
    case None{}:
      True{}

# fs and gs have the same functions us, and these are within ws
def Agree(us: Us(), +ws: Us(), +fs: Funs(), +gs: Funs()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, rest}:
      K.P2(K.P2({Nt.Fun.find(fs, Nt.Fn.rt{u}) == Nt.Fun.find(gs, Nt.Fn.rt{u}) : Maybe<&2, Nt.Fun>}, T(Code.within(Nt.Fun.find(fs, Nt.Fn.rt{u}), ws))), Agree(rest, ws, fs, gs))

def One(+u: Nat, +ws: Us(), +fs: Funs(), +gs: Funs()) -> Data:
  K.P2({Nt.Fun.find(fs, Nt.Fn.rt{u}) == Nt.Fun.find(gs, Nt.Fn.rt{u}) : Maybe<&2, Nt.Fun>}, T(Code.within(Nt.Fun.find(fs, Nt.Fn.rt{u}), ws)))

def agree.if(z: Bool, +v: Nat, +u: Nat, +rest: Us(), +ws: Us(), +fs: Funs(), +gs: Funs(), +e: {Nat.is_eq(v, u) == z : Bool}, +a: One(v, ws, fs, gs), k: @x: T(has(rest, u)) -> One(u, ws, fs, gs), h: T(Bool.or(z, has(rest, u)))) -> One(u, ws, fs, gs):
  match z:
    case True{}:
      %K.eq.nat(v, u, e) : One(_, ws, fs, gs)
      a
    case False{}:
      k(h)

def agree.at(us: Us(), +u: Nat, +ws: Us(), +fs: Funs(), +gs: Funs(), +a: Agree(us, ws, fs, gs), h: T(has(us, u))) -> One(u, ws, fs, gs):
  match us:
    case Nil{}:
      K.ff(One(u, ws, fs, gs), h)
    case Con{+v, +rest}:
      (+b, +c) = a
      agree.if(Nat.is_eq(v, u), v, u, rest, ws, fs, gs, {==}, b, x => agree.at(rest, u, ws, fs, gs, c, x), h)

# Both ways of going on give the same
# -----------------------------------

def Eq(+r: Nt.Res, +s: Nt.Res) -> Data:
  {r == s : Nt.Res}


def word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> Eq(f(x), g(x))) -> Eq(Nt.Res.word(w, x => f(x)), Nt.Res.word(w, x => g(x))):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, h: @+x: List<&2, Nt.Wd> -> Eq(f(x), g(x))) -> Eq(Nt.Res.words(w, x => f(x)), Nt.Res.words(w, x => g(x))):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def test(b: Maybe<&2, Bool>, -f: Nt.Res, -g: Nt.Res, -f2: Nt.Res, -g2: Nt.Res, h: Eq(f, f2), k: Eq(g, g2)) -> Eq(Nt.Res.if(b, u => f, u => g), Nt.Res.if(b, u => f2, u => g2)):
  match b:
    case Some{True{}}:
      h
    case Some{False{}}:
      k
    case None{}:
      {==}

def made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Eq(f(x)(s), g(x)(s))) -> Eq(Nt.Res.made(r, x => s => f(x)(s)), Nt.Res.made(r, x => s => g(x)(s))):
  match r:
    case Nt.Made{+w, +s}:
      h(w)(s)
    case Nt.Made.wrong{}:
      {==}

def state(m: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, h: @+s: Nt.State -> Eq(f(s), g(s))) -> Eq(Nt.Res.state(m, s => f(s)), Nt.Res.state(m, s => g(s))):
  match m:
    case Some{+s}:
      h(s)
    case None{}:
      {==}

def adr(m: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: @+a: Nat -> Eq(f(a), g(a))) -> Eq(Nt.Res.adr(m, a => f(a)), Nt.Res.adr(m, a => g(a))):
  match m:
    case Some{+a}:
      h(a)
    case None{}:
      {==}

def place(m: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, h: @+a: Nt.Place -> Eq(f(a), g(a))) -> Eq(Nt.Res.place(m, a => f(a)), Nt.Res.place(m, a => g(a))):
  match m:
    case Some{+a}:
      h(a)
    case None{}:
      {==}

def code(m: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: @+a: Nt.Ins -> @e: {m == Some{a} : Maybe<&2, Nt.Ins>} -> Eq(f(a), g(a))) -> Eq(Nt.Res.code(m, a => f(a)), Nt.Res.code(m, a => g(a))):
  match m:
    case Some{+a}:
      h(a)({==})
    case None{}:
      {==}

def num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: @+x: Nat -> Eq(f(x), g(x))) -> Eq(Nt.Res.num(w, x => f(x)), Nt.Res.num(w, x => g(x))):
  match w:
    case None{}:
      {==}
    case Some{Nt.Wd.num{+n}}:
      h(n)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}

def then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Eq(f(x)(s), g(x)(s))) -> Eq(Nt.Res.then(r, x => s => f(x)(s)), Nt.Res.then(r, x => s => g(x)(s))):
  match r:
    case Nt.Res.ret{+w, +s}:
      h(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def need.if(z: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: Eq(f(w)(s), g(w)(s))) -> Eq(Nt.Res.need.if(z, w, s, x => t => f(x)(t)), Nt.Res.need.if(z, w, s, x => t => g(x)(t))):
  match z:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      h
    case None{}:
      {==}

def need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Eq(f(x)(s), g(x)(s))) -> Eq(Nt.Res.need(r, x => s => f(x)(s)), Nt.Res.need(r, x => s => g(x)(s))):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, x => t => f(x)(t), x => t => g(x)(t), h(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def fix(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, -k: Nt.Res, -l: Nt.Res, h: @+x: Nt.Wd -> Eq(f(x), g(x)), e: Eq(k, l)) -> Eq(Nt.Res.fix(b, w, x => f(x), u => k), Nt.Res.fix(b, w, x => g(x), u => l)):
  match b:
    case Some{True{}}:
      word(w, x => f(x), x => g(x), h)
    case Some{False{}}:
      e
    case None{}:
      {==}

# A call
# ------

def code.if(z: Bool, +c: Nt.Ins, +b: Nt.Ins, +us: Us(), e: {Nt.Fun.code.if(z, c) == Some{b} : Maybe<&2, Nt.Ins>}, w: T(within(c, us))) -> T(within(b, us)):
  match z:
    case True{}:
      %K.some.inj(Nt.Ins, c, b, e) : T(within(_, us))
      w
    case False{}:
      K.none.some(Nt.Ins, T(within(b, us)), b, e)

def code.in(d: Maybe<&2, Nt.Fun>, +n: Nat, +b: Nt.Ins, +us: Us(), e: {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}, w: T(Code.within(d, us))) -> T(within(b, us)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      code.if(Nat.is_eq(m, n), c, b, us, e, w)
    case None{}:
      K.none.some(Nt.Ins, T(within(b, us)), b, e)

# the code of the function d gets the words ws, with a bound p
def Enter(d: Maybe<&2, Nt.Fun>, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: Funs(), k: Nt.Res -> Nt.Res) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => k(Nt.Ins.run(p, b, ws, s, fs)))

def enter(+u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +us: Us(), +fs: Funs(), +gs: Funs(), o: One(u, us, fs, gs), -k: Nt.Res -> Nt.Res, -l: Nt.Res -> Nt.Res,
  go: @+b: Nt.Ins -> @+hb: T(within(b, us)) -> Eq(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs)), same: @+r: Nt.Res -> Eq(k(r), l(r))) ->
  Eq(Enter(Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => k(r)), Enter(Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => l(r))):
  (+e, +w) = o
  +d = Nt.Fun.find(fs, Nt.Fn.rt{u})
  %e : Eq(Enter(d, p, ws, s, fs, r => k(r)), Enter(_, p, ws, s, gs, r => l(r)))
  code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => k(Nt.Ins.run(p, b, ws, s, fs)), b => l(Nt.Ins.run(p, b, ws, s, gs)), +b => q =>
    (%go(b)(code.in(d, List.length(&2, Nt.Wd, ws), b, us, q, w)) : Eq(k(Nt.Ins.run(p, b, ws, s, fs)), l(_)); same(Nt.Ins.run(p, b, ws, s, fs))))

# FACT: with functions us that are the same in fs and gs, a code within us gives the same
def goes(n: Nat, c: Nt.Ins, +us: Us(), +fs: Funs(), +gs: Funs(), +a: Agree(us, us, fs, gs), +ls: List<&2, Nt.Wd>, +s: Nt.State, +h: T(within(c, us))) -> Eq(Nt.Ins.run(n, c, ls, s, fs), Nt.Ins.run(n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => goes(n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s, h))
    case +n0 Nt.Ins.if{+o, +x, +y, +t, +m}:
      test(Nt.State.test(s, o, x, y, ls), Nt.Ins.run(n0, t, ls, s, fs), Nt.Ins.run(n0, m, ls, s, fs), Nt.Ins.run(n0, t, ls, s, gs), Nt.Ins.run(n0, m, ls, s, gs),
        goes(n0, t, us, fs, gs, a, ls, s, K.and.l(within(t, us), within(m, us), h)), goes(n0, m, us, fs, gs, a, ls, s, K.and.r(within(t, us), within(m, us), h)))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws =>
        made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => goes(n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, h)))
    case +n0 Nt.Ins.store{+b, +i, +e, +d}:
      adr(Nt.Wd.plus(Nt.State.exp(s, b, ls), i), q => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, gs))), +q =>
        word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +w =>
          state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => goes(n0, d, us, fs, gs, a, ls, s2, h))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), gs), +w => goes(n0, d, us, fs, gs, a, ls, Nt.State.set(s, i, w), h))
    case +n0 Nt.Ins.put{+b, +x, +e, +d}:
      K.ff(Eq(Nt.Ins.run(n0, Nt.Ins.put{b, x, e, d}, ls, s, fs), Nt.Ins.run(n0, Nt.Ins.put{b, x, e, d}, ls, s, gs)), h)
    case +n0 Nt.Ins.grow{+e, +d}:
      num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k =>
        made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => goes(n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, h)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => goes(n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s, h))
    case +n0 Nt.Ins.flat_set{+b, +e, +d}:
      word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, b, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, b, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +w =>
        state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, b, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => goes(n0, d, us, fs, gs, a, ls, s2, h)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k =>
        made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => goes(n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, h)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      +o = agree.at(us, u, us, fs, gs, a, K.and.l(has(us, u), within(d, us), h))
      words(Nt.State.exps(s, es, ls), ws => Enter(Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => Nt.Res.then(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
        ws => Enter(Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => Nt.Res.then(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws =>
          enter(u, p, ws, s, us, fs, gs, o, r => Nt.Res.then(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), r => Nt.Res.then(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)),
            +b => +hb => goes(p, b, us, fs, gs, a, ws, s, hb), +r => then(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 =>
              goes(1n+p, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, K.and.r(has(us, u), within(d, us), h)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +b, +u, _, +d}:
      fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, gs), Nt.Res.more{}, Nt.Res.more{},
        +w => goes(0n, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s, K.and.r(has(us, u), within(d, us), h)), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +b, +u, +es, +d}:
      +q = agree.at(us, u, us, fs, gs, a, K.and.l(has(us, u), within(d, us), h))
      +hd = K.and.r(has(us, u), within(d, us), h)
      fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, gs),
        Nt.Res.words(Nt.State.exps(s, es, ls), ws => Enter(Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => Nt.Res.need(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
        Nt.Res.words(Nt.State.exps(s, es, ls), ws => Enter(Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => Nt.Res.need(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))),
        +w => goes(1n+p, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s, hd),
        words(Nt.State.exps(s, es, ls), ws => Enter(Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => Nt.Res.need(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
          ws => Enter(Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => Nt.Res.need(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws =>
            enter(u, p, ws, s, us, fs, gs, q, r => Nt.Res.need(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), r => Nt.Res.need(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)),
              +v => +hv => goes(p, v, us, fs, gs, a, ws, s, hv), +r => need(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 =>
                goes(1n+p, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, hd)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.rt{+u}, +es}:
      +o = agree.at(us, u, us, fs, gs, a, h)
      words(Nt.State.exps(s, es, ls), ws => Enter(Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => r), ws => Enter(Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => r), +ws =>
        enter(u, p, ws, s, us, fs, gs, o, r => r, r => r, +b => +hb => goes(p, b, us, fs, gs, a, ws, s, hb), +r => {==}))
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.def{+t, +k, +i}, +es}:
      K.ff(Eq(Nt.Ins.run(1n+p, Nt.Ins.jump{Nt.Fn.def{t, k, i}, es}, ls, s, fs), Nt.Ins.run(1n+p, Nt.Ins.jump{Nt.Fn.def{t, k, i}, es}, ls, s, gs)), h)
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      K.ff(Eq(Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs), Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, s, gs)), h)
    case _ Nt.Ins.ret{_}:
      {==}
    case _ Nt.Ins.trap{}:
      {==}

# FACT: so a function of us gives the same
def helper(+n: Nat, +u: Nat, +us: Us(), +fs: Funs(), +gs: Funs(), +a: Agree(us, us, fs, gs), +ws: List<&2, Nt.Wd>, +s: Nt.State, +h: T(has(us, u))) -> Eq(Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, fs), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs)):
  enter(u, n, ws, s, us, fs, gs, agree.at(us, u, us, fs, gs, a, h), r => r, r => r, +b => +hb => goes(n, b, us, fs, gs, a, ws, s, hb), +r => {==})
