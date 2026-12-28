# collector: more steps do not change how a run ends
# ==================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp

# b is the run a with more steps
def Same(a: Nt.Res, b: Nt.Res) -> Data:
  Sp.Alt({a == Nt.Res.more{} : Nt.Res}, {b == a : Nt.Res})

def same.refl(-a: Nt.Res) -> Same(a, a):
  Inr{{==}}

# Parts of a run
# --------------
#
# Two runs that go on in the same way after the same value are the same.

def same.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> Same(f(x), g(x))) -> Same(Nt.Res.word(w, f), Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      same.refl(Nt.Res.wrong{})

def same.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, h: @+x: List<&2, Nt.Wd> -> Same(f(x), g(x))) -> Same(Nt.Res.words(w, f), Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      same.refl(Nt.Res.wrong{})

def same.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, h: @+x: Nt.State -> Same(f(x), g(x))) -> Same(Nt.Res.state(w, f), Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      same.refl(Nt.Res.wrong{})

def same.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: @+x: Nat -> Same(f(x), g(x))) -> Same(Nt.Res.adr(w, f), Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      same.refl(Nt.Res.wrong{})

def same.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, h: @+x: Nt.Place -> Same(f(x), g(x))) -> Same(Nt.Res.place(w, f), Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      same.refl(Nt.Res.wrong{})

def same.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: @+x: Nt.Ins -> Same(f(x), g(x))) -> Same(Nt.Res.code(w, f), Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      same.refl(Nt.Res.wrong{})

def same.made(w: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Same(f(x, s), g(x, s))) -> Same(Nt.Res.made(w, f), Nt.Res.made(w, g)):
  match w:
    case Nt.Made{+x, +s}:
      h(x, s)
    case Nt.Made.wrong{}:
      same.refl(Nt.Res.wrong{})

def same.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: @+x: Nat -> Same(f(x), g(x))) -> Same(Nt.Res.num(w, f), Nt.Res.num(w, g)):
  match w:
    case None{}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.num{+n}}:
      h(n)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.ctor{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.odd{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.lab{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.rfl{}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.opq{}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.nil{}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.nat{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.u32{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.fun{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.exp{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.none{}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.hdr{_, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.fwd{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.adr{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.slot{_, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.raw{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{_, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.flat{_, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.arr{_, _, _, _}}:
      same.refl(Nt.Res.wrong{})

def same.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, h: @+x: Word(8n) -> Same(f(x), g(x))) -> Same(Nt.Res.byte(w, f), Nt.Res.byte(w, g)):
  match w:
    case None{}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{8n, +b}}:
      h(b)
    case Some{Nt.Wd.word{9n+_, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{0n, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{1n, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{2n, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{3n, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{4n, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{5n, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{6n, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.word{7n, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.ctor{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.odd{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.lab{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.rfl{}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.opq{}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.nil{}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.nat{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.u32{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.fun{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.exp{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.none{}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.hdr{_, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.fwd{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.adr{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.slot{_, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.raw{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.num{_}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.flat{_, _}}:
      same.refl(Nt.Res.wrong{})
    case Some{Nt.Wd.arr{_, _, _, _}}:
      same.refl(Nt.Res.wrong{})

def same.goto.if(b: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: @+x: Nt.Ins -> Same(f(x), g(x))) -> Same(Nt.Res.goto.if(b, c, f), Nt.Res.goto.if(b, c, g)):
  match b:
    case True{}:
      h(c)
    case False{}:
      same.refl(Nt.Res.trap{})

def same.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: @+x: Nt.Ins -> Same(f(x), g(x))) -> Same(Nt.Res.goto(d, n, f), Nt.Res.goto(d, n, g)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      same.goto.if(Nat.is_eq(m, n), c, f, g, h)
    case None{}:
      same.refl(Nt.Res.wrong{})

# of two ways on, a run takes one
def Two(f: Unit -> Nt.Res, g: Unit -> Nt.Res, f2: Unit -> Nt.Res, g2: Unit -> Nt.Res, b: Bool) -> Type:
  match b:
    case True{}:
      Same(f(Unit{}), f2(Unit{}))
    case False{}:
      Same(g(Unit{}), g2(Unit{}))

def same.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, h: @b: Bool -> Two(f, g, f2, g2, b)) -> Same(Nt.Res.if(b, f, g), Nt.Res.if(b, f2, g2)):
  match b:
    case Some{True{}}:
      h(True{})
    case Some{False{}}:
      h(False{})
    case None{}:
      same.refl(Nt.Res.wrong{})

def Ways(f: Nt.Wd -> Nt.Res, g: Unit -> Nt.Res, f2: Nt.Wd -> Nt.Res, g2: Unit -> Nt.Res, +w: Maybe<&2, Nt.Wd>, b: Bool) -> Type:
  match b:
    case True{}:
      Same(Nt.Res.word(w, f), Nt.Res.word(w, f2))
    case False{}:
      Same(g(Unit{}), g2(Unit{}))

def same.fix(b: Maybe<&2, Bool>, -w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, h: @b: Bool -> Ways(f, g, f2, g2, w, b)) ->
  Same(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, f2, g2)):
  match b:
    case Some{True{}}:
      h(True{})
    case Some{False{}}:
      h(False{})
    case None{}:
      same.refl(Nt.Res.wrong{})

# the run of a call, and what comes after it
def then.go(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Same(f(x, s), g(x, s))) -> Same(Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      h(w, s)
    case Nt.Res.trap{}:
      same.refl(Nt.Res.trap{})
    case Nt.Res.wrong{}:
      same.refl(Nt.Res.wrong{})
    case Nt.Res.more{}:
      same.refl(Nt.Res.more{})

def same.then(+r: Nt.Res, -q: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, e: Same(r, q), h: @+x: Nt.Wd -> @+s: Nt.State -> Same(f(x, s), g(x, s))) -> Same(Nt.Res.then(r, f), Nt.Res.then(q, g)):
  match e:
    case Inl{e0}:
      %Equal.sym(Nt.Res, r, Nt.Res.more{}, e0) : Same(Nt.Res.then(_, f), Nt.Res.then(q, g))
      Inl{{==}}
    case Inr{e0}:
      %Equal.sym(Nt.Res, q, r, e0) : Same(Nt.Res.then(r, f), Nt.Res.then(_, g))
      then.go(r, f, g, h)

def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Same(f(x, s), g(x, s))) ->
  Same(Nt.Res.need.if(b, w, s, f), Nt.Res.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      same.refl(Nt.Res.ret{Nt.Status.none(), s})
    case Some{False{}}:
      h(w, s)
    case None{}:
      same.refl(Nt.Res.wrong{})

def need.go(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Same(f(x, s), g(x, s))) -> Same(Nt.Res.need(r, f), Nt.Res.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, h)
    case Nt.Res.trap{}:
      same.refl(Nt.Res.trap{})
    case Nt.Res.wrong{}:
      same.refl(Nt.Res.wrong{})
    case Nt.Res.more{}:
      same.refl(Nt.Res.more{})

def same.need(+r: Nt.Res, -q: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, e: Same(r, q), h: @+x: Nt.Wd -> @+s: Nt.State -> Same(f(x, s), g(x, s))) -> Same(Nt.Res.need(r, f), Nt.Res.need(q, g)):
  match e:
    case Inl{e0}:
      %Equal.sym(Nt.Res, r, Nt.Res.more{}, e0) : Same(Nt.Res.need(_, f), Nt.Res.need(q, g))
      Inl{{==}}
    case Inr{e0}:
      %Equal.sym(Nt.Res, q, r, e0) : Same(Nt.Res.need(r, f), Nt.Res.need(_, g))
      need.go(r, f, g, h)

# Runs
# ----

# one of two facts, for the way that a run takes
def ways.go(+w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, b: Bool, h: @+x: Nt.Wd -> Same(f(x), f2(x)), k: @u: Unit -> Same(g(Unit{}), g2(Unit{}))) ->
  Ways(f, g, f2, g2, w, b):
  match b:
    case True{}:
      same.word(w, f, f2, h)
    case False{}:
      k(Unit{})

def two.go(-f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, b: Bool, h: @u: Unit -> Same(f(Unit{}), f2(Unit{})), k: @u: Unit -> Same(g(Unit{}), g2(Unit{}))) -> Two(f, g, f2, g2, b):
  match b:
    case True{}:
      h(Unit{})
    case False{}:
      k(Unit{})

def more.go(n: Nat, c: Nt.Ins, k: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Same(Nt.Ins.run(n, c, ls, s, fs), Nt.Ins.run(Nat.add(n, k), c, ls, s, fs)):
  match n c k:
    case 0n +c0 0n:
      same.refl(Nt.Ins.run(0n, c0, ls, s, fs))
    case 0n Nt.Ins.let{+e, +d} 1n+(+j):
      same.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s, fs), +w => more.go(0n, d, 1n+j, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.if{+o, +x, +y, +h, +m} 1n+(+j):
      same.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(0n, h, ls, s, fs), u => Nt.Ins.run(0n, m, ls, s, fs), u => Nt.Ins.run(1n+j, h, ls, s, fs), u => Nt.Ins.run(1n+j, m, ls, s, fs),
        b => two.go(u => Nt.Ins.run(0n, h, ls, s, fs), u => Nt.Ins.run(0n, m, ls, s, fs), u => Nt.Ins.run(1n+j, h, ls, s, fs), u => Nt.Ins.run(1n+j, m, ls, s, fs), b, u => more.go(0n, h, 1n+j, ls, s, fs), u => more.go(0n, m, 1n+j, ls, s, fs)))
    case 0n Nt.Ins.cell{+t, +es, +d} 1n+(+j):
      same.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => same.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => more.go(0n, d, 1n+j, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.store{+a, +i, +e, +d} 1n+(+j):
      same.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+j, d, ls, s2, fs))), +b => same.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+j, d, ls, s2, fs)), +w => same.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs), s2 => Nt.Ins.run(1n+j, d, ls, s2, fs), +s2 => more.go(0n, d, 1n+j, ls, s2, fs))))
    case 0n Nt.Ins.set{+i, +e, +d} 1n+(+j):
      same.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(1n+j, d, ls, Nt.State.set(s, i, w), fs), +w => more.go(0n, d, 1n+j, ls, Nt.State.set(s, i, w), fs))
    case 0n Nt.Ins.put{+a, +x, +e, +d} 1n+(+j):
      same.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(0n, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(1n+j, d, ls, s2, fs))), +q => same.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(1n+j, d, ls, s2, fs)), +b => same.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(0n, d, ls, s2, fs), s2 => Nt.Ins.run(1n+j, d, ls, s2, fs), +s2 => more.go(0n, d, 1n+j, ls, s2, fs))))
    case 0n Nt.Ins.grow{+e, +d} 1n+(+j):
      same.num(Nt.State.exp(s, e, ls), i => Nt.Res.made(Nt.State.grow(s, i), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)), i => Nt.Res.made(Nt.State.grow(s, i), w => s2 => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s2, fs)), +i => same.made(Nt.State.grow(s, i), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => more.go(0n, d, 1n+j, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.flat_get{+e, +d} 1n+(+j):
      same.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s, fs), +w => more.go(0n, d, 1n+j, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.flat_set{+a, +e, +d} 1n+(+j):
      same.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(1n+j, d, ls, s2, fs)), +w => same.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(0n, d, ls, s2, fs), s2 => Nt.Ins.run(1n+j, d, ls, s2, fs), +s2 => more.go(0n, d, 1n+j, ls, s2, fs)))
    case 0n Nt.Ins.flat_grow{+e, +d} 1n+(+j):
      same.num(Nt.State.exp(s, e, ls), i => Nt.Res.made(Nt.State.flat.grow(s, i), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)), i => Nt.Res.made(Nt.State.flat.grow(s, i), w => s2 => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s2, fs)), +i => same.made(Nt.State.flat.grow(s, i), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => more.go(0n, d, 1n+j, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.ret{+e} 1n+(+j):
      same.refl(Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}))
    case 0n Nt.Ins.trap{} 1n+(+j):
      same.refl(Nt.Res.trap{})
    case 0n Nt.Ins.call{_, _, _} 1n+(+j):
      Inl{{==}}
    case 0n Nt.Ins.jump{_, _} 1n+(+j):
      Inl{{==}}
    case 0n Nt.Ins.goto{_, _} 1n+(+j):
      Inl{{==}}
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} 1n+(+j):
      same.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.more{}, w => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(j, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s2, fs)))), 
        b => ways.go(Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.more{}, w => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(j, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+j, d, Nt.Wds.snoc(ls, w), s2, fs)))), b, +w => more.go(0n, d, 1n+j, Nt.Wds.snoc(ls, w), s, fs), u => Inl{{==}}))
    case 1n+(+p) Nt.Ins.let{+e, +d} +k0:
      same.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s, fs), +w => more.go(1n+p, d, k0, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.if{+o, +x, +y, +h, +m} +k0:
      same.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(1n+p, h, ls, s, fs), u => Nt.Ins.run(1n+p, m, ls, s, fs), u => Nt.Ins.run(1n+Nat.add(p, k0), h, ls, s, fs), u => Nt.Ins.run(1n+Nat.add(p, k0), m, ls, s, fs),
        b => two.go(u => Nt.Ins.run(1n+p, h, ls, s, fs), u => Nt.Ins.run(1n+p, m, ls, s, fs), u => Nt.Ins.run(1n+Nat.add(p, k0), h, ls, s, fs), u => Nt.Ins.run(1n+Nat.add(p, k0), m, ls, s, fs), b, u => more.go(1n+p, h, k0, ls, s, fs), u => more.go(1n+p, m, k0, ls, s, fs)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d} +k0:
      same.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => same.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => more.go(1n+p, d, k0, Nt.Wds.snoc(ls, w), s2, fs)))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d} +k0:
      same.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+p, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, s2, fs))), +b => same.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+p, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, s2, fs)), +w => same.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+p, d, ls, s2, fs), s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, s2, fs), +s2 => more.go(1n+p, d, k0, ls, s2, fs))))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d} +k0:
      same.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(1n+p, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, Nt.State.set(s, i, w), fs), +w => more.go(1n+p, d, k0, ls, Nt.State.set(s, i, w), fs))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d} +k0:
      same.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(1n+p, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, s2, fs))), +q => same.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(1n+p, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, s2, fs)), +b => same.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(1n+p, d, ls, s2, fs), s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, s2, fs), +s2 => more.go(1n+p, d, k0, ls, s2, fs))))
    case 1n+(+p) Nt.Ins.grow{+e, +d} +k0:
      same.num(Nt.State.exp(s, e, ls), i => Nt.Res.made(Nt.State.grow(s, i), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), i => Nt.Res.made(Nt.State.grow(s, i), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs)), +i => same.made(Nt.State.grow(s, i), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => more.go(1n+p, d, k0, Nt.Wds.snoc(ls, w), s2, fs)))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d} +k0:
      same.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s, fs), +w => more.go(1n+p, d, k0, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d} +k0:
      same.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(1n+p, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, s2, fs)), +w => same.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(1n+p, d, ls, s2, fs), s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, ls, s2, fs), +s2 => more.go(1n+p, d, k0, ls, s2, fs)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d} +k0:
      same.num(Nt.State.exp(s, e, ls), i => Nt.Res.made(Nt.State.flat.grow(s, i), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), i => Nt.Res.made(Nt.State.flat.grow(s, i), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs)), +i => same.made(Nt.State.flat.grow(s, i), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => more.go(1n+p, d, k0, Nt.Wds.snoc(ls, w), s2, fs)))
    case 1n+(+p) Nt.Ins.ret{+e} +k0:
      same.refl(Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}))
    case 1n+(+p) Nt.Ins.trap{} +k0:
      same.refl(Nt.Res.trap{})
    case 1n+(+p) Nt.Ins.call{+u, +es, +d} +k0:
      same.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => same.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs)), +b => same.then(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs), more.go(p, b, k0, ws, s, fs), +w => +s2 => more.go(1n+p, d, k0, Nt.Wds.snoc(ls, w), s2, fs))))
    case 1n+(+p) Nt.Ins.jump{+f, +es} +k0:
      same.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs)), +ws => same.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs), b => Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), +b => more.go(p, b, k0, ws, s, fs)))
    case 1n+(+p) Nt.Ins.goto{+i, +es} +k0:
      same.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs))), +ws => same.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs)), +x => same.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs), b => Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), +b => more.go(p, b, k0, ws, s, fs))))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} +k0:
      same.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs)))),
        b => ways.go(Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs)))), b, +w => more.go(1n+p, d, k0, Nt.Wds.snoc(ls, w), s, fs), z => same.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => same.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.need(Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs)), +b => same.need(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+Nat.add(p, k0), d, Nt.Wds.snoc(ls, w), s2, fs), more.go(p, b, k0, ws, s, fs), +w => +s2 => more.go(1n+p, d, k0, Nt.Wds.snoc(ls, w), s2, fs))))))

def flip(-n: Nat, -k: Nat, -c: Nt.Ins, -ls: List<&2, Nt.Wd>, -s: Nt.State, -fs: List<&2, Nt.Fun>, e: {Nat.add(n, k) == Nat.add(k, n) : Nat}, h: Same(Nt.Ins.run(n, c, ls, s, fs), Nt.Ins.run(Nat.add(n, k), c, ls, s, fs))) ->
  Same(Nt.Ins.run(n, c, ls, s, fs), Nt.Ins.run(Nat.add(k, n), c, ls, s, fs)):
  %e : Same(Nt.Ins.run(n, c, ls, s, fs), Nt.Ins.run(_, c, ls, s, fs))
  h

def Hp.more(n, k, c, ls, s, fs):
  flip(n, k, c, ls, s, fs, K.add.comm(n, k), more.go(n, c, k, ls, s, fs))
