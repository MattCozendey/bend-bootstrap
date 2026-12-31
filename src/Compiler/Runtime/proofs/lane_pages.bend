# a run of Native in a memory with more pages
# ===========================================
#
# A lane is given the pages of its piece, and can get no more. It sees words past them, which other lanes showed. So its state has more pages, but not more to get: its most stays.
# LEMMA (run): a run that is not wrong on the pages of the piece is the same run on more pages. It speaks of code that asks for at least one page (Grows).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L

def Words() -> Data:
  List<&2, Nt.Wd>

# States
# ------

# s with q pages. The most that it may have stays
def State.paged(s: Nt.State, q: Nat) -> Nt.State:
  match s:
    case Nt.State{m, gs, _, max, oks}:
      Nt.State{m, gs, q, max, oks}

# s has p pages, and can get no more
def Full(s: Nt.State, +p: Nat) -> Data:
  match s:
    case Nt.State{_, _, pages, max, _}:
      Sp.And({pages == p : Nat}, {max == p : Nat})

def Res.paged(r: Nt.Res, q: Nat) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{w, State.paged(s, q)}
    case Nt.Res.trap{}:
      Nt.Res.trap{}
    case Nt.Res.wrong{}:
      Nt.Res.wrong{}
    case Nt.Res.more{}:
      Nt.Res.more{}

# a is the result b with q pages, or b is wrong
def Wide(a: Nt.Res, b: Nt.Res, +q: Nat, +p: Nat) -> Data:
  match b:
    case Nt.Res.ret{w, +t}:
      Sp.And({a == Nt.Res.ret{w, State.paged(t, q)} : Nt.Res}, Full(t, p))
    case Nt.Res.trap{}:
      {a == Nt.Res.trap{} : Nt.Res}
    case Nt.Res.wrong{}:
      Unit
    case Nt.Res.more{}:
      {a == Nt.Res.more{} : Nt.Res}

# Code
# ----

# e is a number of pages, and not 0
def Some.pages(+e: Nt.Exp) -> Data:
  Hp.Ex(Nat, n => Sp.And({e == Nt.Exp.imm{Nt.Wd.num{n}} : Nt.Exp}, Sp.Le(1n, n)))

def Grows(c: Nt.Ins) -> Data:
  match c:
    case Nt.Ins.let{_, d}:
      Grows(d)
    case Nt.Ins.if{_, _, _, h, m}:
      Sp.And(Grows(h), Grows(m))
    case Nt.Ins.cell{_, _, d}:
      Grows(d)
    case Nt.Ins.call{_, _, d}:
      Grows(d)
    case Nt.Ins.fix{_, _, _, _, _, _, d}:
      Grows(d)
    case Nt.Ins.store{_, _, _, d}:
      Grows(d)
    case Nt.Ins.set{_, _, d}:
      Grows(d)
    case Nt.Ins.put{_, _, _, d}:
      Grows(d)
    case Nt.Ins.grow{+e, d}:
      Sp.And(Some.pages(e), Grows(d))
    case Nt.Ins.flat_get{_, d}:
      Grows(d)
    case Nt.Ins.flat_set{_, _, d}:
      Grows(d)
    case Nt.Ins.flat_grow{_, d}:
      Grows(d)
    case Nt.Ins.jump{_, _}:
      Unit
    case Nt.Ins.goto{_, _}:
      Unit
    case Nt.Ins.ret{_}:
      Unit
    case Nt.Ins.trap{}:
      Unit

def All(fs: List<&2, Nt.Fun>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{_, _, c}, rest}:
      Sp.And(Grows(c), All(rest))

def Found(m: Maybe<&2, Nt.Fun>) -> Data:
  match m:
    case Some{Nt.Fun{_, _, c}}:
      Grows(c)
    case None{}:
      Unit

def Coded(m: Maybe<&2, Nt.Ins>) -> Data:
  match m:
    case Some{c}:
      Grows(c)
    case None{}:
      Unit

def find.if(b: Bool, d: Nt.Fun, -rest: Unit -> Maybe<&2, Nt.Fun>, h: Found(Some{d}), g: Found(rest(Unit{}))) -> Found(Nt.Fun.find.if(b, d, rest)):
  match b:
    case True{}:
      h
    case False{}:
      g

def find(fs: List<&2, Nt.Fun>, +f: Nt.Fn, h: All(fs)) -> Found(Nt.Fun.find(fs, f)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+g, +n, +c}, +rest} Tuple{a, b}:
      find.if(Nt.Fun.is_at(Nt.Fun{g, n, c}, f), Nt.Fun{g, n, c}, u => Nt.Fun.find(rest, f), a, find(rest, f, b))

def code.if(b: Bool, c: Nt.Ins, h: Grows(c)) -> Coded(Nt.Fun.code.if(b, c)):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def code(m: Maybe<&2, Nt.Fun>, +n: Nat, h: Found(m)) -> Coded(Nt.Fun.code(m, n)):
  match m h:
    case Some{Nt.Fun{_, +k, +c}} h0:
      code.if(Nat.is_eq(k, n), c, h0)
    case None{} _:
      Unit{}

def named(fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>, h: All(fs)) -> Found(Nt.Fun.named(fs, m)):
  match m:
    case Some{+g}:
      find(fs, g, h)
    case None{}:
      Unit{}

# Words
# -----

# a is b, when b is there
def Mono(-A: Data, +a: Maybe<&2, A>, b: Maybe<&2, A>) -> Data:
  match b:
    case Some{+x}:
      {a == Some{x} : Maybe<&2, A>}
    case None{}:
      Unit

def mono.refl(-A: Data, a: Maybe<&2, A>) -> Mono(A, a, a):
  match a:
    case Some{_}:
      {==}
    case None{}:
      Unit{}

# what is there goes on in the same way
def mono.map(-A: Data, -B: Data, +a: Maybe<&2, A>, b: Maybe<&2, A>, -f: Maybe<&2, A> -> Maybe<&2, B>, m: Mono(A, a, b), h: @+x: A -> Mono(B, f(Some{x}), f(Some{x})), g: Mono(B, f(a), f(None{}))) -> Mono(B, f(a), f(b)):
  match b m:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, A>, a, Some{x}, e) : Mono(B, f(_), f(Some{x}))
      h(x)
    case None{} _:
      g

def has.more(+a: Nat, +p: Nat, +q: Nat, +le: Sp.Le(p, q), h: {Nt.Mem.has(a, p) == True{} : Bool}) -> {Nt.Mem.has(a, q) == True{} : Bool}:
  K.lt.le.lt(a, Nat.mul(p, Nt.Page.words()), Nat.mul(q, Nt.Page.words()), h, L.le.mul(p, q, Nt.Page.words(), le))

def load.if(b: Bool, c: Bool, +m: Words(), +a: Nat, h: {b == True{} : Bool} -> {c == True{} : Bool}) -> Mono(Nt.Wd, Nt.Mem.load.if(c, m, a), Nt.Mem.load.if(b, m, a)):
  match b:
    case True{}:
      %Equal.sym(Bool, c, True{}, h({==})) : {Nt.Mem.load.if(_, m, a) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}
      {==}
    case False{}:
      Unit{}

def load.at(+m: Words(), +a: Nat, +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Mono(Nt.Wd, Nt.Mem.load.if(Nt.Mem.has(a, q), m, a), Nt.Mem.load.if(Nt.Mem.has(a, p), m, a)):
  load.if(Nt.Mem.has(a, p), Nt.Mem.has(a, q), m, a, h => has.more(a, p, q, le, h))

def load(+m: Words(), w: Nt.Wd, +i: Nat, +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Mono(Nt.Wd, Nt.Mem.load(m, q, w, i), Nt.Mem.load(m, p, w, i)):
  match w:
    case Nt.Wd.ptr{_, _, +a, _}:
      load.at(m, Nat.add(i, a), p, q, le)
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{+a}:
      load.at(m, Nat.add(i, a), p, q, le)
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def field.if(b: Bool, +m: Words(), w: Nt.Wd, +i: Nat, +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Mono(Nt.Wd, Nt.Exp.field.if(b, m, q, w, i), Nt.Exp.field.if(b, m, p, w, i)):
  match b w:
    case False{} _:
      Unit{}
    case True{} Nt.Wd.ptr{+x0, +x1, +x2, +x3}:
      load(m, Nt.Wd.ptr{x0, x1, x2, x3}, i, p, q, le)
    case True{} Nt.Wd.ctor{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.ctor{x0}, i))
    case True{} Nt.Wd.odd{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.odd{x0}, i))
    case True{} Nt.Wd.lab{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.lab{x0}, i))
    case True{} Nt.Wd.rfl{}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.rfl{}, i))
    case True{} Nt.Wd.opq{}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.opq{}, i))
    case True{} Nt.Wd.nil{}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.nil{}, i))
    case True{} Nt.Wd.nat{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.nat{x0}, i))
    case True{} Nt.Wd.word{+x0, +x1}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.word{x0, x1}, i))
    case True{} Nt.Wd.u32{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.u32{x0}, i))
    case True{} Nt.Wd.fun{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.fun{x0}, i))
    case True{} Nt.Wd.exp{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.exp{x0}, i))
    case True{} Nt.Wd.none{}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.none{}, i))
    case True{} Nt.Wd.hdr{+x0, +x1}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.hdr{x0, x1}, i))
    case True{} Nt.Wd.fwd{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.fwd{x0}, i))
    case True{} Nt.Wd.adr{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.adr{x0}, i))
    case True{} Nt.Wd.num{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.num{x0}, i))
    case True{} Nt.Wd.arr{+x0, +x1, +x2, +x3}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.arr{x0, x1, x2, x3}, i))
    case True{} Nt.Wd.flat{+x0, +x1}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.flat{x0, x1}, i))
    case True{} Nt.Wd.slot{+x0, +x1}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.slot{x0, x1}, i))
    case True{} Nt.Wd.raw{+x0}:
      mono.refl(Nt.Wd, Nt.Wd.part(Nt.Wd.raw{x0}, i))

# Expressions
# -----------

def two(-A: Data, -B: Data, -C: Data, +a: Maybe<&2, A>, b: Maybe<&2, A>, +c: Maybe<&2, B>, d: Maybe<&2, B>, -f: Maybe<&2, A> -> Maybe<&2, B> -> Maybe<&2, C>, m: Mono(A, a, b), n: Mono(B, c, d), l: @x: Maybe<&2, B> -> {f(None{}, x) == None{} : Maybe<&2, C>}, r: @+x: A -> {f(Some{x}, None{}) == None{} : Maybe<&2, C>}, h: @+x: A -> @+y: B -> Mono(C, f(Some{x}, Some{y}), f(Some{x}, Some{y}))) ->
  Mono(C, f(a, c), f(b, d)):
  match b d m n:
    case Some{+x} Some{+y} e g:
      %Equal.sym(Maybe<&2, A>, a, Some{x}, e) : Mono(C, f(_, c), f(Some{x}, Some{y}))
      %Equal.sym(Maybe<&2, B>, c, Some{y}, g) : Mono(C, f(Some{x}, _), f(Some{x}, Some{y}))
      h(x, y)
    case Some{+x} None{} _ _:
      %Equal.sym(Maybe<&2, C>, f(Some{x}, None{}), None{}, r(x)) : Mono(C, f(a, c), _)
      Unit{}
    case None{} d0 _ _:
      %Equal.sym(Maybe<&2, C>, f(None{}, d0), None{}, l(d0)) : Mono(C, f(a, c), _)
      Unit{}

def op.none(o: Nt.Op, x: Maybe<&2, Nt.Wd>) -> {Nt.Exp.op.run(o, None{}, x) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def test.none(o: Nt.Test, x: Maybe<&2, Nt.Wd>) -> {Nt.Exp.test.run(o, None{}, x) == None{} : Maybe<&2, Bool>}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def cons.none(x: Maybe<&2, Words()>) -> {Nt.Wds.cons(None{}, x) == None{} : Maybe<&2, Words()>}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def test.mono(+o: Nt.Test, +a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +c: Maybe<&2, Nt.Wd>, +d: Maybe<&2, Nt.Wd>, m: Mono(Nt.Wd, a, b), n: Mono(Nt.Wd, c, d)) -> Mono(Bool, Nt.Exp.test.run(o, a, c), Nt.Exp.test.run(o, b, d)):
  two(Nt.Wd, Nt.Wd, Bool, a, b, c, d, x => y => Nt.Exp.test.run(o, x, y), m, n, x => test.none(o, x), +x => {==}, +x => +y => mono.refl(Bool, Nt.Test.run(o, x, y)))

def if.mono(+t: Maybe<&2, Bool>, u: Maybe<&2, Bool>, +a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +c: Maybe<&2, Nt.Wd>, +d: Maybe<&2, Nt.Wd>, m: Mono(Bool, t, u), h: Mono(Nt.Wd, a, b), g: Mono(Nt.Wd, c, d)) -> Mono(Nt.Wd, Nt.Exp.if.run(t, a, c), Nt.Exp.if.run(u, b, d)):
  match u m:
    case Some{True{}} e:
      %Equal.sym(Maybe<&2, Bool>, t, Some{True{}}, e) : Mono(Nt.Wd, Nt.Exp.if.run(_, a, c), b)
      h
    case Some{False{}} e:
      %Equal.sym(Maybe<&2, Bool>, t, Some{False{}}, e) : Mono(Nt.Wd, Nt.Exp.if.run(_, a, c), d)
      g
    case None{} _:
      Unit{}

def byte.mono(+m: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), pl: Nt.Place) -> Mono(Nt.Wd, Nt.Mem.byte(m, q, pl), Nt.Mem.byte(m, p, pl)):
  match pl:
    case Nt.Place{+a, +i}:
      mono.map(Nt.Wd, Nt.Wd, Nt.Mem.load(m, q, Nt.Wd.adr{a}, 0n), Nt.Mem.load(m, p, Nt.Wd.adr{a}, 0n), w => Nt.Raw.get(w, i), load(m, Nt.Wd.adr{a}, 0n, p, q, le), +x => mono.refl(Nt.Wd, Nt.Raw.get(Some{x}, i)), Unit{})

def load.run(+m: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), +i: Nat, +a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, n: Mono(Nt.Wd, a, b)) -> Mono(Nt.Wd, Nt.Exp.load.run(m, q, a, i), Nt.Exp.load.run(m, p, b, i)):
  match b n:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Mono(Nt.Wd, Nt.Exp.load.run(m, q, _, i), Nt.Mem.load(m, p, x, i))
      load(m, x, i, p, q, le)
    case None{} _:
      Unit{}

def field.run(+m: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), +k: List<&2, Word(8n)>, +i: Nat, +a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, n: Mono(Nt.Wd, a, b)) -> Mono(Nt.Wd, Nt.Exp.field.run(m, q, k, a, i), Nt.Exp.field.run(m, p, k, b, i)):
  match b n:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Mono(Nt.Wd, Nt.Exp.field.run(m, q, k, _, i), Nt.Exp.field.run(m, p, k, Some{x}, i))
      field.if(Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, x, i, p, q, le)
    case None{} _:
      Unit{}

def byte.num(+m: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), +b: Nat, y: Nt.Wd) -> Mono(Nt.Wd, Nt.Exp.byte.run(m, q, Some{Nt.Wd.adr{b}}, Some{y}), Nt.Exp.byte.run(m, p, Some{Nt.Wd.adr{b}}, Some{y})):
  match y:
    case Nt.Wd.num{+n}:
      byte.mono(m, p, q, le, Nt.Place.of(n, b))
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def byte.adr(+m: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), x: Nt.Wd, +y: Nt.Wd) -> Mono(Nt.Wd, Nt.Exp.byte.run(m, q, Some{x}, Some{y}), Nt.Exp.byte.run(m, p, Some{x}, Some{y})):
  match x:
    case Nt.Wd.adr{+b}:
      byte.num(m, p, q, le, b, y)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def byte.half(+m: Words(), +p: Nat, x: Nt.Wd) -> {Nt.Exp.byte.run(m, p, Some{x}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def byte.run(+m: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), +a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, +c: Maybe<&2, Nt.Wd>, d: Maybe<&2, Nt.Wd>, n: Mono(Nt.Wd, a, b), o: Mono(Nt.Wd, c, d)) -> Mono(Nt.Wd, Nt.Exp.byte.run(m, q, a, c), Nt.Exp.byte.run(m, p, b, d)):
  match b d n o:
    case Some{+x} Some{+y} e f:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Mono(Nt.Wd, Nt.Exp.byte.run(m, q, _, c), Nt.Exp.byte.run(m, p, Some{x}, Some{y}))
      %Equal.sym(Maybe<&2, Nt.Wd>, c, Some{y}, f) : Mono(Nt.Wd, Nt.Exp.byte.run(m, q, Some{x}, _), Nt.Exp.byte.run(m, p, Some{x}, Some{y}))
      byte.adr(m, p, q, le, x, y)
    case Some{+x} None{} _ _:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.byte.run(m, p, Some{x}, None{}), None{}, byte.half(m, p, x)) : Mono(Nt.Wd, Nt.Exp.byte.run(m, q, a, c), _)
      Unit{}
    case None{} _ _ _:
      Unit{}

def exp(e: Nt.Exp, +ls: Words(), +m: Words(), +gs: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Mono(Nt.Wd, Nt.Exp.run(e, ls, m, gs, q), Nt.Exp.run(e, ls, m, gs, p)):
  match e:
    case Nt.Exp.loc{+i}:
      mono.refl(Nt.Wd, Nt.Wds.get(ls, i))
    case Nt.Exp.imm{_}:
      {==}
    case Nt.Exp.reg{+i}:
      mono.refl(Nt.Wd, Nt.Wds.get(gs, i))
    case Nt.Exp.load{+x, +i}:
      load.run(m, p, q, le, i, Nt.Exp.run(x, ls, m, gs, q), Nt.Exp.run(x, ls, m, gs, p), exp(x, ls, m, gs, p, q, le))
    case Nt.Exp.field{+k, +x, +i}:
      field.run(m, p, q, le, k, i, Nt.Exp.run(x, ls, m, gs, q), Nt.Exp.run(x, ls, m, gs, p), exp(x, ls, m, gs, p, q, le))
    case Nt.Exp.byte{+x, +z}:
      byte.run(m, p, q, le, Nt.Exp.run(x, ls, m, gs, q), Nt.Exp.run(x, ls, m, gs, p), Nt.Exp.run(z, ls, m, gs, q), Nt.Exp.run(z, ls, m, gs, p), exp(x, ls, m, gs, p, q, le), exp(z, ls, m, gs, p, q, le))
    case Nt.Exp.op{+o, +x, +z}:
      two(Nt.Wd, Nt.Wd, Nt.Wd, Nt.Exp.run(x, ls, m, gs, q), Nt.Exp.run(x, ls, m, gs, p), Nt.Exp.run(z, ls, m, gs, q), Nt.Exp.run(z, ls, m, gs, p), u => v => Nt.Exp.op.run(o, u, v), exp(x, ls, m, gs, p, q, le), exp(z, ls, m, gs, p, q, le),
        u => op.none(o, u), +u => {==}, +u => +v => mono.refl(Nt.Wd, Nt.Op.run(o, u, v)))
    case Nt.Exp.if{+o, +x, +z, +a, +b}:
      if.mono(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, q), Nt.Exp.run(z, ls, m, gs, q)), Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, p), Nt.Exp.run(z, ls, m, gs, p)), Nt.Exp.run(a, ls, m, gs, q), Nt.Exp.run(a, ls, m, gs, p), Nt.Exp.run(b, ls, m, gs, q), Nt.Exp.run(b, ls, m, gs, p),
        test.mono(o, Nt.Exp.run(x, ls, m, gs, q), Nt.Exp.run(x, ls, m, gs, p), Nt.Exp.run(z, ls, m, gs, q), Nt.Exp.run(z, ls, m, gs, p), exp(x, ls, m, gs, p, q, le), exp(z, ls, m, gs, p, q, le)), exp(a, ls, m, gs, p, q, le), exp(b, ls, m, gs, p, q, le))

def exps(es: List<&2, Nt.Exp>, +ls: Words(), +m: Words(), +gs: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q)) -> Mono(Words(), Nt.Exp.runs(es, ls, m, gs, q), Nt.Exp.runs(es, ls, m, gs, p)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      two(Nt.Wd, Words(), Words(), Nt.Exp.run(e, ls, m, gs, q), Nt.Exp.run(e, ls, m, gs, p), Nt.Exp.runs(rest, ls, m, gs, q), Nt.Exp.runs(rest, ls, m, gs, p), u => v => Nt.Wds.cons(u, v), exp(e, ls, m, gs, p, q, le), exps(rest, ls, m, gs, p, q, le), u => cons.none(u), +u => {==}, +u => +v => {==})
