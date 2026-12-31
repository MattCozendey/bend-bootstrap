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

# Steps of a state
# ----------------

def more(+pages: Nat, +p: Nat, +q: Nat, e: {pages == p : Nat}, le: Sp.Le(p, q)) -> Sp.Le(pages, q):
  %Equal.sym(Nat, pages, p, e) : Sp.Le(_, q)
  le

def expr(+e: Nt.Exp, +ls: Words(), s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Full(s, p)) -> Mono(Nt.Wd, Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls)):
  match s f:
    case Nt.State{+m, +gs, +pages, _, _} Tuple{x, _}:
      exp(e, ls, m, gs, pages, q, more(pages, p, q, x, le))

def exprs(+es: List<&2, Nt.Exp>, +ls: Words(), s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Full(s, p)) -> Mono(Words(), Nt.State.exps(State.paged(s, q), es, ls), Nt.State.exps(s, es, ls)):
  match s f:
    case Nt.State{+m, +gs, +pages, _, _} Tuple{x, _}:
      exps(es, ls, m, gs, pages, q, more(pages, p, q, x, le))

def tests(+o: Nt.Test, +x: Nt.Exp, +z: Nt.Exp, +ls: Words(), +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +f: Full(s, p)) -> Mono(Bool, Nt.State.test(State.paged(s, q), o, x, z, ls), Nt.State.test(s, o, x, z, ls)):
  test.mono(o, Nt.State.exp(State.paged(s, q), x, ls), Nt.State.exp(s, x, ls), Nt.State.exp(State.paged(s, q), z, ls), Nt.State.exp(s, z, ls), expr(x, ls, s, p, q, le, f), expr(z, ls, s, p, q, le, f))

# a is the state b with q pages, when b is there
def Next.maybe(+a: Maybe<&2, Nt.State>, b: Maybe<&2, Nt.State>, +q: Nat, +p: Nat) -> Data:
  match b:
    case Some{+u}:
      Sp.And({a == Some{State.paged(u, q)} : Maybe<&2, Nt.State>}, Full(u, p))
    case None{}:
      Unit

def Next.made(+a: Nt.Made, b: Nt.Made, +q: Nat, +p: Nat) -> Data:
  match b:
    case Nt.Made{+w, +u}:
      Sp.And({a == Nt.Made{w, State.paged(u, q)} : Nt.Made}, Full(u, p))
    case Nt.Made.wrong{}:
      Unit

def store.if(b: Bool, +c: Bool, +a: Nat, +w: Nt.Wd, +m: Words(), +gs: Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +p: Nat, +q: Nat, h: {b == True{} : Bool} -> {c == True{} : Bool}, f: Sp.And({pages == p : Nat}, {max == p : Nat})) ->
  Next.maybe(Nt.State.store.if(c, a, w, m, gs, q, max, oks), Nt.State.store.if(b, a, w, m, gs, pages, max, oks), q, p):
  match b:
    case True{}:
      ((%Equal.sym(Bool, c, True{}, h({==})) : {Nt.State.store.if(_, a, w, m, gs, q, max, oks) == Some{Nt.State{Nt.Wds.set(m, a, w), gs, q, max, oks}} : Maybe<&2, Nt.State>}; {==}), f)
    case False{}:
      Unit{}

def store.ok(+a: Nat, +pages: Nat, +q: Nat, +x: Bool, le: Sp.Le(pages, q), +h: {Bool.and(Nt.Mem.has(a, pages), x) == True{} : Bool}) -> {Bool.and(Nt.Mem.has(a, q), x) == True{} : Bool}:
  K.and.i(Nt.Mem.has(a, q), x, has.more(a, pages, q, le, K.and.l(Nt.Mem.has(a, pages), x, h)), K.and.r(Nt.Mem.has(a, pages), x, h))

def store.next(s: Nt.State, +a: Nat, +w: Nt.Wd, +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Full(s, p)) -> Next.maybe(Nt.State.store(State.paged(s, q), a, w), Nt.State.store(s, a, w), q, p):
  match s f:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+x, y}:
      +nf = Bool.not(Nat.is_eq(a, Nt.Flat.at()))
      store.if(Nt.Mem.has(a, pages) && nf, Nt.Mem.has(a, q) && nf, a, w, m, gs, pages, max, oks, p, q, h => store.ok(a, pages, q, nf, more(pages, p, q, x, le), h), (x, y))

def put.of(w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat, +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Full(s, p)) -> Next.maybe(Nt.State.put.of(w, State.paged(s, q), a), Nt.State.put.of(w, s, a), q, p):
  match w:
    case Some{+x}:
      store.next(s, a, x, p, q, le, f)
    case None{}:
      Unit{}

def put.next(s: Nt.State, pl: Nt.Place, +b: Word(8n), +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Full(s, p)) -> Next.maybe(Nt.State.put(State.paged(s, q), pl, b), Nt.State.put(s, pl, b), q, p):
  match s pl f:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.Place{+a, +i} f0:
      put.of(Nt.Raw.put(i, Nt.Mem.get(m, a), b), Nt.State{m, gs, pages, max, oks}, a, p, q, le, f0)

def set.next(s: Nt.State, +i: Nat, +w: Nt.Wd, +p: Nat, +q: Nat, f: Full(s, p)) -> Sp.And({Nt.State.set(State.paged(s, q), i, w) == State.paged(Nt.State.set(s, i, w), q) : Nt.State}, Full(Nt.State.set(s, i, w), p)):
  match s f:
    case Nt.State{_, _, _, _, _} f0:
      ({==}, f0)

def cell.if(b: Bool, +c: Bool, +t: Nt.Cell, +ws: Words(), +h: Nat, +m: Words(), +gs: Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +p: Nat, +q: Nat, i: {b == True{} : Bool} -> {c == True{} : Bool}, f: Sp.And({pages == p : Nat}, {max == p : Nat})) ->
  Next.made(Nt.State.cell.if(c, t, ws, h, m, gs, q, max, oks), Nt.State.cell.if(b, t, ws, h, m, gs, pages, max, oks), q, p):
  match b:
    case True{}:
      ((%Equal.sym(Bool, c, True{}, i({==})) : {Nt.State.cell.if(_, t, ws, h, m, gs, q, max, oks) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), h, True{}}, Nt.State{Nt.Mem.put(ws, m, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, ws), h)}, gs}, q, max, oks}} : Nt.Made}; {==}), f)
    case False{}:
      Unit{}

def cell.ok(+a: Bool, +n: Nat, +pages: Nat, +q: Nat, +x: Bool, le: Sp.Le(pages, q), +h: {Bool.and(Bool.and(a, Nat.is_le(n, Nat.mul(pages, Nt.Page.words()))), x) == True{} : Bool}) -> {Bool.and(Bool.and(a, Nat.is_le(n, Nat.mul(q, Nt.Page.words()))), x) == True{} : Bool}:
  +b = Nat.is_le(n, Nat.mul(pages, Nt.Page.words()))
  +c = Nat.is_le(n, Nat.mul(q, Nt.Page.words()))
  +ab = K.and.l(Bool.and(a, b), x, h)
  K.and.i(Bool.and(a, c), x, K.and.i(a, c, K.and.l(a, b, ab), K.le.trans(n, Nat.mul(pages, Nt.Page.words()), Nat.mul(q, Nt.Page.words()), K.and.r(a, b, ab), L.le.mul(pages, q, Nt.Page.words(), le))), K.and.r(Bool.and(a, b), x, h))

def cell.next(s: Nt.State, +t: Nt.Cell, +ws: Words(), +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Full(s, p)) -> Next.made(Nt.State.cell(State.paged(s, q), t, ws), Nt.State.cell(s, t, ws), q, p):
  match s f:
    case Nt.State{+m, Con{Nt.Wd.adr{+h}, +gs}, +pages, +max, +oks} Tuple{+x, y}:
      +n = List.length(&2, Nt.Wd, ws)
      +a = Nat.is_lt(Nt.Flat.at(), h)
      +e = Nt.Cell.fits(t, n, ws)
      cell.if(Bool.and(Bool.and(a, Nat.is_le(Nat.add(n, h), Nat.mul(pages, Nt.Page.words()))), e), Bool.and(Bool.and(a, Nat.is_le(Nat.add(n, h), Nat.mul(q, Nt.Page.words()))), e), t, ws, h, m, gs, pages, max, oks, p, q,
        i => cell.ok(a, Nat.add(n, h), pages, q, e, more(pages, p, q, x, le), i), (x, y))
    case Nt.State{_, Nil{}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.ptr{_, _, _, _}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.ctor{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.odd{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.lab{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.rfl{}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.opq{}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.nil{}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.nat{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.word{_, _}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.u32{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.fun{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.exp{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.none{}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.hdr{_, _}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.fwd{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.num{_}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.arr{_, _, _, _}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.flat{_, _}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.slot{_, _}, _}, _, _, _} _:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.raw{_}, _}, _, _, _} _:
      Unit{}

# no page is given, on few pages and on more
def grow.no(+b: Bool, +c: Bool, oks: List<&2, Bool>, +n: Nat, +m: Words(), +gs: Words(), +pages: Nat, +max: Nat, +p: Nat, +q: Nat, +eb: {b == False{} : Bool}, +ec: {c == False{} : Bool}, +f: Sp.And({pages == p : Nat}, {max == p : Nat})) ->
  Next.made(Nt.State.grow.if(c, n, m, gs, q, max, oks), Nt.State.grow.if(b, n, m, gs, pages, max, oks), q, p):
  %Equal.sym(Bool, b, False{}, eb) : Next.made(Nt.State.grow.if(c, n, m, gs, q, max, oks), Nt.State.grow.if(_, n, m, gs, pages, max, oks), q, p)
  %Equal.sym(Bool, c, False{}, ec) : Next.made(Nt.State.grow.if(_, n, m, gs, q, max, oks), Nt.State.grow.if(False{}, n, m, gs, pages, max, oks), q, p)
  ({==}, f)

def past.of(b: Bool, +n: Nat, +r: Nat, +max: Nat, +some: Sp.Le(1n, n), h: Sp.Le(max, r), +e: {Nat.is_le(Nat.add(n, r), max) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, L.lin([n, r, max], L.C{1n}, L.C{0n}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.V{2n}, L.V{1n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (some, (h, (e, Unit{}))), {==}))
    case False{}:
      {==}

def past(+n: Nat, +r: Nat, +max: Nat, +some: Sp.Le(1n, n), h: Sp.Le(max, r)) -> {Nat.is_le(Nat.add(n, r), max) == False{} : Bool}:
  past.of(Nat.is_le(Nat.add(n, r), max), n, r, max, some, h, {==})

def grow.next(s: Nt.State, +n: Nat, +some: Sp.Le(1n, n), +p: Nat, +q: Nat, +le: Sp.Le(p, q), f: Full(s, p)) -> Next.made(Nt.State.grow(State.paged(s, q), n), Nt.State.grow(s, n), q, p):
  match s f:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+x, +y}:
      +mp = {(%Equal.sym(Nat, max, p, y) : Sp.Le(_, pages); %Equal.sym(Nat, pages, p, x) : Sp.Le(p, _); K.le.refl(p)) : Sp.Le(max, pages)}
      +mq = {(%Equal.sym(Nat, max, p, y) : Sp.Le(_, q); le) : Sp.Le(max, q)}
      grow.no(Nat.is_le(Nat.add(n, pages), max), Nat.is_le(Nat.add(n, q), max), oks, n, m, gs, pages, max, p, q, past(n, pages, max, some, mp), past(n, q, max, some, mq), (x, y))

def flat.if(in: Bool, oks: List<&2, Bool>, +n: Nat, +w: Nt.Wd, +m: Words(), +gs: Words(), +pages: Nat, +max: Nat, +p: Nat, +q: Nat, f: Sp.And({pages == p : Nat}, {max == p : Nat})) ->
  Next.made(Nt.State.flat.grow.if(in, n, w, m, gs, q, max, oks), Nt.State.flat.grow.if(in, n, w, m, gs, pages, max, oks), q, p):
  match in oks:
    case True{} Con{True{}, _}:
      ({==}, f)
    case True{} Con{False{}, _}:
      ({==}, f)
    case True{} Nil{}:
      ({==}, f)
    case False{} Con{_, _}:
      ({==}, f)
    case False{} Nil{}:
      ({==}, f)

def flat.next(s: Nt.State, +n: Nat, +p: Nat, +q: Nat, f: Full(s, p)) -> Next.made(Nt.State.flat.grow(State.paged(s, q), n), Nt.State.flat.grow(s, n), q, p):
  match s f:
    case Nt.State{+m, +gs, +pages, +max, +oks} f0:
      +w = Nt.Mem.get(m, Nt.Flat.at())
      flat.if(Nat.is_le(Nat.add(n, Nt.Flat.pages(w)), max), oks, n, w, m, gs, pages, max, p, q, f0)

def flat.word(s: Nt.State, +q: Nat) -> {Nt.State.flat(State.paged(s, q)) == Nt.State.flat(s) : Nt.Wd}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def flat.set(w: Maybe<&2, Nt.Wd>, s: Nt.State, +p: Nat, +q: Nat, f: Full(s, p)) -> Next.maybe(Nt.State.flat.of(w, State.paged(s, q)), Nt.State.flat.of(w, s), q, p):
  match w s f:
    case Some{_} Nt.State{_, _, _, _, _} f0:
      ({==}, f0)
    case None{} _ _:
      Unit{}

# Results
# -------

def same.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +q: Nat, +p: Nat, h: @+x: Nat -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.num(w, f), Nt.Res.num(w, g), q, p):
  match w:
    case Some{Nt.Wd.num{+n}}:
      h(n)
    case None{}:
      Unit{}
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.word{_, _}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}

def same.byte.word(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +q: Nat, +p: Nat, h: @+x: Word(8n) -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g), q, p):
  match n b:
    case 8n +b0:
      h(b0)
    case 0n _:
      Unit{}
    case 1n _:
      Unit{}
    case 2n _:
      Unit{}
    case 3n _:
      Unit{}
    case 4n _:
      Unit{}
    case 5n _:
      Unit{}
    case 6n _:
      Unit{}
    case 7n _:
      Unit{}
    case 9n+_ _:
      Unit{}

def same.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +q: Nat, +p: Nat, h: @+x: Word(8n) -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.byte(w, f), Nt.Res.byte(w, g), q, p):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      same.byte.word(n, b, f, g, q, p, h)
    case None{}:
      Unit{}
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.num{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}

def word(+a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +q: Nat, +p: Nat, m: Mono(Nt.Wd, a, b), h: @+x: Nt.Wd -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.word(a, f), Nt.Res.word(b, g), q, p):
  match b m:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Wide(Nt.Res.word(_, f), g(x), q, p)
      h(x)
    case None{} _:
      Unit{}

def words(+a: Maybe<&2, Words()>, b: Maybe<&2, Words()>, -f: Words() -> Nt.Res, -g: Words() -> Nt.Res, +q: Nat, +p: Nat, m: Mono(Words(), a, b), h: @+x: Words() -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.words(a, f), Nt.Res.words(b, g), q, p):
  match b m:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Words()>, a, Some{x}, e) : Wide(Nt.Res.words(_, f), g(x), q, p)
      h(x)
    case None{} _:
      Unit{}

def adr(+a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +q: Nat, +p: Nat, m: Mono(Nat, a, b), h: @+x: Nat -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.adr(a, f), Nt.Res.adr(b, g), q, p):
  match b m:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nat>, a, Some{x}, e) : Wide(Nt.Res.adr(_, f), g(x), q, p)
      h(x)
    case None{} _:
      Unit{}

def place(+a: Maybe<&2, Nt.Place>, b: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, +q: Nat, +p: Nat, m: Mono(Nt.Place, a, b), h: @+x: Nt.Place -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.place(a, f), Nt.Res.place(b, g), q, p):
  match b m:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Place>, a, Some{x}, e) : Wide(Nt.Res.place(_, f), g(x), q, p)
      h(x)
    case None{} _:
      Unit{}

def num(+a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +q: Nat, +p: Nat, m: Mono(Nt.Wd, a, b), h: @+x: Nat -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.num(a, f), Nt.Res.num(b, g), q, p):
  match b m:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Wide(Nt.Res.num(_, f), Nt.Res.num(Some{x}, g), q, p)
      same.num(Some{x}, f, g, q, p, h)
    case None{} _:
      Unit{}

def byte(+a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +q: Nat, +p: Nat, m: Mono(Nt.Wd, a, b), h: @+x: Word(8n) -> Wide(f(x), g(x), q, p)) -> Wide(Nt.Res.byte(a, f), Nt.Res.byte(b, g), q, p):
  match b m:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Wide(Nt.Res.byte(_, f), Nt.Res.byte(Some{x}, g), q, p)
      same.byte(Some{x}, f, g, q, p, h)
    case None{} _:
      Unit{}

def place.half(x: Nt.Wd) -> {Nt.Wd.place(Some{x}, None{}) == None{} : Maybe<&2, Nt.Place>}:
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

def place.mono(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +c: Maybe<&2, Nt.Wd>, +d: Maybe<&2, Nt.Wd>, m: Mono(Nt.Wd, a, b), n: Mono(Nt.Wd, c, d)) -> Mono(Nt.Place, Nt.Wd.place(a, c), Nt.Wd.place(b, d)):
  two(Nt.Wd, Nt.Wd, Nt.Place, a, b, c, d, x => y => Nt.Wd.place(x, y), m, n, x => {==}, +x => place.half(x), +x => +y => mono.refl(Nt.Place, Nt.Wd.place(Some{x}, Some{y})))

def plus.mono(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +i: Nat, m: Mono(Nt.Wd, a, b)) -> Mono(Nat, Nt.Wd.plus(a, i), Nt.Wd.plus(b, i)):
  mono.map(Nt.Wd, Nat, a, b, w => Nt.Wd.plus(w, i), m, +x => mono.refl(Nat, Nt.Wd.plus(Some{x}, i)), Unit{})

def get.mono(+w: Nt.Wd, +a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, m: Mono(Nt.Wd, a, b)) -> Mono(Nt.Wd, Nt.Flat.get(w, a), Nt.Flat.get(w, b)):
  mono.map(Nt.Wd, Nt.Wd, a, b, x => Nt.Flat.get(w, x), m, +x => mono.refl(Nt.Wd, Nt.Flat.get(w, Some{x})), Unit{})

def put.mono(+w: Nt.Wd, +a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +v: Nt.Wd, m: Mono(Nt.Wd, a, b)) -> Mono(Nt.Wd, Nt.Flat.set(w, a, v), Nt.Flat.set(w, b, v)):
  mono.map(Nt.Wd, Nt.Wd, a, b, x => Nt.Flat.set(w, x, v), m, +x => mono.refl(Nt.Wd, Nt.Flat.set(w, Some{x}, v)), Unit{})

def state(+a: Maybe<&2, Nt.State>, b: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, +q: Nat, +p: Nat, n: Next.maybe(a, b, q, p), h: @+t: Nt.State -> @+e: Full(t, p) -> Wide(f(State.paged(t, q)), g(t), q, p)) -> Wide(Nt.Res.state(a, f), Nt.Res.state(b, g), q, p):
  match b n:
    case Some{+u} Tuple{e, +l}:
      %Equal.sym(Maybe<&2, Nt.State>, a, Some{State.paged(u, q)}, e) : Wide(Nt.Res.state(_, f), g(u), q, p)
      h(u, l)
    case None{} _:
      Unit{}

def made(+a: Nt.Made, b: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +q: Nat, +p: Nat, n: Next.made(a, b, q, p), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Full(t, p) -> Wide(f(w, State.paged(t, q)), g(w, t), q, p)) -> Wide(Nt.Res.made(a, f), Nt.Res.made(b, g), q, p):
  match b n:
    case Nt.Made{+w, +u} Tuple{e, +l}:
      %Equal.sym(Nt.Made, a, Nt.Made{w, State.paged(u, q)}, e) : Wide(Nt.Res.made(_, f), g(w, u), q, p)
      h(w, u, l)
    case Nt.Made.wrong{} _:
      Unit{}

def then(+a: Nt.Res, b: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +q: Nat, +p: Nat, n: Wide(a, b, q, p), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Full(t, p) -> Wide(f(w, State.paged(t, q)), g(w, t), q, p)) -> Wide(Nt.Res.then(a, f), Nt.Res.then(b, g), q, p):
  match b n:
    case Nt.Res.ret{+w, +u} Tuple{e, +l}:
      %Equal.sym(Nt.Res, a, Nt.Res.ret{w, State.paged(u, q)}, e) : Wide(Nt.Res.then(_, f), g(w, u), q, p)
      h(w, u, l)
    case Nt.Res.trap{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.trap{}, e) : Wide(Nt.Res.then(_, f), Nt.Res.trap{}, q, p)
      {==}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.more{}, e) : Wide(Nt.Res.then(_, f), Nt.Res.more{}, q, p)
      {==}

def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +u: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +q: Nat, +p: Nat, +l: Full(u, p), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Full(t, p) -> Wide(f(w, State.paged(t, q)), g(w, t), q, p)) ->
  Wide(Nt.Res.need.if(b, w, State.paged(u, q), f), Nt.Res.need.if(b, w, u, g), q, p):
  match b:
    case Some{True{}}:
      ({==}, l)
    case Some{False{}}:
      h(w, u, l)
    case None{}:
      Unit{}

def need(+a: Nt.Res, b: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +q: Nat, +p: Nat, n: Wide(a, b, q, p), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Full(t, p) -> Wide(f(w, State.paged(t, q)), g(w, t), q, p)) -> Wide(Nt.Res.need(a, f), Nt.Res.need(b, g), q, p):
  match b n:
    case Nt.Res.ret{+w, +u} Tuple{e, +l}:
      %Equal.sym(Nt.Res, a, Nt.Res.ret{w, State.paged(u, q)}, e) : Wide(Nt.Res.need(_, f), Nt.Res.need(Nt.Res.ret{w, u}, g), q, p)
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, u, f, g, q, p, l, h)
    case Nt.Res.trap{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.trap{}, e) : Wide(Nt.Res.need(_, f), Nt.Res.trap{}, q, p)
      {==}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.more{}, e) : Wide(Nt.Res.need(_, f), Nt.Res.more{}, q, p)
      {==}

def when(+a: Maybe<&2, Bool>, b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, +q: Nat, +p: Nat, m: Mono(Bool, a, b), h: @u: Unit -> Wide(f(Unit{}), f2(Unit{}), q, p), k: @u: Unit -> Wide(g(Unit{}), g2(Unit{}), q, p)) ->
  Wide(Nt.Res.if(a, f, g), Nt.Res.if(b, f2, g2), q, p):
  match b m:
    case Some{True{}} e:
      %Equal.sym(Maybe<&2, Bool>, a, Some{True{}}, e) : Wide(Nt.Res.if(_, f, g), f2(Unit{}), q, p)
      h(Unit{})
    case Some{False{}} e:
      %Equal.sym(Maybe<&2, Bool>, a, Some{False{}}, e) : Wide(Nt.Res.if(_, f, g), g2(Unit{}), q, p)
      k(Unit{})
    case None{} _:
      Unit{}

def fix(+a: Maybe<&2, Bool>, b: Maybe<&2, Bool>, +v: Maybe<&2, Nt.Wd>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, +q: Nat, +p: Nat, m: Mono(Bool, a, b), n: Mono(Nt.Wd, v, w), h: @+x: Nt.Wd -> Wide(f(x), f2(x), q, p),
  k: @u: Unit -> Wide(g(Unit{}), g2(Unit{}), q, p)) -> Wide(Nt.Res.fix(a, v, f, g), Nt.Res.fix(b, w, f2, g2), q, p):
  match b m:
    case Some{True{}} e:
      %Equal.sym(Maybe<&2, Bool>, a, Some{True{}}, e) : Wide(Nt.Res.fix(_, v, f, g), Nt.Res.word(w, f2), q, p)
      word(v, w, f, f2, q, p, n, h)
    case Some{False{}} e:
      %Equal.sym(Maybe<&2, Bool>, a, Some{False{}}, e) : Wide(Nt.Res.fix(_, v, f, g), g2(Unit{}), q, p)
      k(Unit{})
    case None{} _:
      Unit{}

def coded(m: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +q: Nat, +p: Nat, c: Coded(m), h: @+c: Nt.Ins -> @+ok: Grows(c) -> Wide(f(c), g(c), q, p)) -> Wide(Nt.Res.code(m, f), Nt.Res.code(m, g), q, p):
  match m c:
    case Some{+c0} +ok:
      h(c0, ok)
    case None{} _:
      Unit{}

def goto.if(b: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +q: Nat, +p: Nat, +ok: Grows(c), h: @+c: Nt.Ins -> @+ok: Grows(c) -> Wide(f(c), g(c), q, p)) -> Wide(Nt.Res.goto.if(b, c, f), Nt.Res.goto.if(b, c, g), q, p):
  match b:
    case True{}:
      h(c, ok)
    case False{}:
      {==}

def goto(m: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +q: Nat, +p: Nat, c: Found(m), h: @+c: Nt.Ins -> @+ok: Grows(c) -> Wide(f(c), g(c), q, p)) -> Wide(Nt.Res.goto(m, n, f), Nt.Res.goto(m, n, g), q, p):
  match m c:
    case Some{Nt.Fun{_, +k, +c0}} +ok:
      goto.if(Nat.is_eq(k, n), c0, f, g, q, p, ok, h)
    case None{} _:
      Unit{}

def imm(s: Nt.State, +w: Nt.Wd, +ls: Words()) -> {Nt.State.exp(s, Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def grows(+e: Nt.Exp, +ls: Words(), +s: Nt.State, +d: Nt.Ins, -f: Nt.Ins -> Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Ins -> Nt.Wd -> Nt.State -> Nt.Res, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Full(s, p), c: Some.pages(e), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Full(t, p) -> Wide(f(d, w, State.paged(t, q)), g(d, w, t), q, p)) ->
  Wide(Nt.Res.num(Nt.State.exp(State.paged(s, q), e, ls), k => Nt.Res.made(Nt.State.grow(State.paged(s, q), k), f(d))), Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), g(d))), q, p):
  (+n, (+e0, +some)) = c
  %Equal.sym(Nt.Exp, e, Nt.Exp.imm{Nt.Wd.num{n}}, e0) : Wide(Nt.Res.num(Nt.State.exp(State.paged(s, q), _, ls), k => Nt.Res.made(Nt.State.grow(State.paged(s, q), k), f(d))), Nt.Res.num(Nt.State.exp(s, _, ls), k => Nt.Res.made(Nt.State.grow(s, k), g(d))), q, p)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.paged(s, q), Nt.Exp.imm{Nt.Wd.num{n}}, ls), Some{Nt.Wd.num{n}}, imm(State.paged(s, q), Nt.Wd.num{n}, ls)) :
    Wide(Nt.Res.num(_, k => Nt.Res.made(Nt.State.grow(State.paged(s, q), k), f(d))), Nt.Res.num(Nt.State.exp(s, Nt.Exp.imm{Nt.Wd.num{n}}, ls), k => Nt.Res.made(Nt.State.grow(s, k), g(d))), q, p)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Nt.Exp.imm{Nt.Wd.num{n}}, ls), Some{Nt.Wd.num{n}}, imm(s, Nt.Wd.num{n}, ls)) :
    Wide(Nt.Res.made(Nt.State.grow(State.paged(s, q), n), f(d)), Nt.Res.num(_, k => Nt.Res.made(Nt.State.grow(s, k), g(d))), q, p)
  made(Nt.State.grow(State.paged(s, q), n), Nt.State.grow(s, n), f(d), g(d), q, p, grow.next(s, n, some, p, q, le, l), h)

# Runs
# ----

def set.run(+n: Nat, +d: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +i: Nat, +w: Nt.Wd, +p: Nat, +q: Nat, h: Sp.And({Nt.State.set(State.paged(s, q), i, w) == State.paged(Nt.State.set(s, i, w), q) : Nt.State}, Full(Nt.State.set(s, i, w), p)),
  g: @+l: Full(Nt.State.set(s, i, w), p) -> Wide(Nt.Ins.run(n, d, ls, State.paged(Nt.State.set(s, i, w), q), fs), Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), fs), q, p)) -> Wide(Nt.Ins.run(n, d, ls, Nt.State.set(State.paged(s, q), i, w), fs), Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), fs), q, p):
  (e, +l) = h
  %Equal.sym(Nt.State, Nt.State.set(State.paged(s, q), i, w), State.paged(Nt.State.set(s, i, w), q), e) : Wide(Nt.Ins.run(n, d, ls, _, fs), Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), fs), q, p)
  g(l)

def flat.get.run(+n0: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +p: Nat, +q: Nat, e0: {Nt.State.flat(State.paged(s, q)) == Nt.State.flat(s) : Nt.Wd}, h: Wide(Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(State.paged(s, q), e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), State.paged(s, q), fs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs)), q, p)) -> Wide(Nt.Res.word(Nt.Flat.get(Nt.State.flat(State.paged(s, q)), Nt.State.exp(State.paged(s, q), e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), State.paged(s, q), fs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs)), q, p):
  %Equal.sym(Nt.Wd, Nt.State.flat(State.paged(s, q)), Nt.State.flat(s), e0) : Wide(Nt.Res.word(Nt.Flat.get(_, Nt.State.exp(State.paged(s, q), e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), State.paged(s, q), fs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs)), q, p)
  h

def flat.set.run(+n0: Nat, +a: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +p: Nat, +q: Nat, e0: {Nt.State.flat(State.paged(s, q)) == Nt.State.flat(s) : Nt.Wd}, h: Wide(Nt.Res.word(Nt.State.exp(State.paged(s, q), e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(State.paged(s, q), a, ls), w), State.paged(s, q)), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q, p)) -> Wide(Nt.Res.word(Nt.State.exp(State.paged(s, q), e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(State.paged(s, q)), Nt.State.exp(State.paged(s, q), a, ls), w), State.paged(s, q)), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q, p):
  %Equal.sym(Nt.Wd, Nt.State.flat(State.paged(s, q)), Nt.State.flat(s), e0) : Wide(Nt.Res.word(Nt.State.exp(State.paged(s, q), e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(_, Nt.State.exp(State.paged(s, q), a, ls), w), State.paged(s, q)), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q, p)
  h

def flat.set.next(+a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, +s: Nt.State, +p: Nat, +q: Nat, f: Full(s, p), m: Mono(Nt.Wd, a, b)) -> Next.maybe(Nt.State.flat.of(a, State.paged(s, q)), Nt.State.flat.of(b, s), q, p):
  match b m:
    case Some{+x} e:
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : Next.maybe(Nt.State.flat.of(_, State.paged(s, q)), Nt.State.flat.of(Some{x}, s), q, p)
      flat.set(Some{x}, s, p, q, f)
    case None{} _:
      Unit{}

# LEMMA: with p pages and no more to get, a run that is not wrong is the same with q pages, when q is not less
def run(n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +all: All(fs), ok: Grows(c), +l: Full(s, p)) -> Wide(Nt.Ins.run(n, c, ls, State.paged(s, q), fs), Nt.Ins.run(n, c, ls, s, fs), q, p):
  match n c ok:
    case +n0 Nt.Ins.let{+e, +d} +k:
      word(Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), State.paged(s, q), fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), q, p, expr(e, ls, s, p, q, le, l), +w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs, p, q, le, all, k, l))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +m} Tuple{+k1, +k2}:
      when(Nt.State.test(State.paged(s, q), o, x, y, ls), Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(n0, h, ls, State.paged(s, q), fs), u => Nt.Ins.run(n0, m, ls, State.paged(s, q), fs), u => Nt.Ins.run(n0, h, ls, s, fs), u => Nt.Ins.run(n0, m, ls, s, fs), q, p, tests(o, x, y, ls, s, p, q, le, l), u => run(n0, h, ls, s, fs, p, q, le, all, k1, l), u => run(n0, m, ls, s, fs, p, q, le, all, k2, l))
    case +n0 Nt.Ins.cell{+t, +es, +d} +k:
      words(Nt.State.exps(State.paged(s, q), es, ls), Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(State.paged(s, q), t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), q, p, exprs(es, ls, s, p, q, le, l), +ws => made(Nt.State.cell(State.paged(s, q), t, ws), Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), q, p, cell.next(s, t, ws, p, q, le, l), +w => +s2 => +l2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d} +k:
      adr(Nt.Wd.plus(Nt.State.exp(State.paged(s, q), a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(State.paged(s, q), e, ls), w => Nt.Res.state(Nt.State.store(State.paged(s, q), b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q, p, plus.mono(Nt.State.exp(State.paged(s, q), a, ls), Nt.State.exp(s, a, ls), i, expr(a, ls, s, p, q, le, l)), +b => word(Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(State.paged(s, q), b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), q, p, expr(e, ls, s, p, q, le, l), +w => state(Nt.State.store(State.paged(s, q), b, w), Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), q, p, store.next(s, b, w, p, q, le, l), +s2 => +l2 => run(n0, d, ls, s2, fs, p, q, le, all, k, l2))))
    case +n0 Nt.Ins.set{+i, +e, +d} +k:
      word(Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(State.paged(s, q), i, w), fs), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), q, p, expr(e, ls, s, p, q, le, l), +w => set.run(n0, d, ls, s, fs, i, w, p, q, set.next(s, i, w, p, q, l), l2 => run(n0, d, ls, Nt.State.set(s, i, w), fs, p, q, le, all, k, l2)))
    case +n0 Nt.Ins.put{+a, +x, +e, +d} +k:
      place(Nt.Wd.place(Nt.State.exp(State.paged(s, q), a, ls), Nt.State.exp(State.paged(s, q), x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), pl => Nt.Res.byte(Nt.State.exp(State.paged(s, q), e, ls), b => Nt.Res.state(Nt.State.put(State.paged(s, q), pl, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), pl => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, pl, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q, p, place.mono(Nt.State.exp(State.paged(s, q), a, ls), Nt.State.exp(s, a, ls), Nt.State.exp(State.paged(s, q), x, ls), Nt.State.exp(s, x, ls), expr(a, ls, s, p, q, le, l), expr(x, ls, s, p, q, le, l)), +pl => byte(Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(State.paged(s, q), pl, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, pl, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), q, p, expr(e, ls, s, p, q, le, l), +b => state(Nt.State.put(State.paged(s, q), pl, b), Nt.State.put(s, pl, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), q, p, put.next(s, pl, b, p, q, le, l), +s2 => +l2 => run(n0, d, ls, s2, fs, p, q, le, all, k, l2))))
    case +n0 Nt.Ins.grow{+e, +d} Tuple{ge, +k}:
      grows(e, ls, s, d, d0 => w => s2 => Nt.Ins.run(n0, d0, Nt.Wds.snoc(ls, w), s2, fs), d0 => w => s2 => Nt.Ins.run(n0, d0, Nt.Wds.snoc(ls, w), s2, fs), p, q, le, l, ge, +w => +s2 => +l2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2))
    case +n0 Nt.Ins.flat_get{+e, +d} +k:
      flat.get.run(n0, e, d, ls, s, fs, p, q, flat.word(s, q), word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(State.paged(s, q), e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), State.paged(s, q), fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), q, p, get.mono(Nt.State.flat(s), Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls), expr(e, ls, s, p, q, le, l)), +w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs, p, q, le, all, k, l)))
    case +n0 Nt.Ins.flat_set{+a, +e, +d} +k:
      flat.set.run(n0, a, e, d, ls, s, fs, p, q, flat.word(s, q), word(Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(State.paged(s, q), a, ls), w), State.paged(s, q)), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), q, p, expr(e, ls, s, p, q, le, l), +w => state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(State.paged(s, q), a, ls), w), State.paged(s, q)), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), q, p, flat.set.next(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(State.paged(s, q), a, ls), w), Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s, p, q, l, put.mono(Nt.State.flat(s), Nt.State.exp(State.paged(s, q), a, ls), Nt.State.exp(s, a, ls), w, expr(a, ls, s, p, q, le, l))), +s2 => +l2 => run(n0, d, ls, s2, fs, p, q, le, all, k, l2))))
    case +n0 Nt.Ins.flat_grow{+e, +d} +k:
      num(Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(State.paged(s, q), k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), q, p, expr(e, ls, s, p, q, le, l), +k0 => made(Nt.State.flat.grow(State.paged(s, q), k0), Nt.State.flat.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), q, p, flat.next(s, k0, p, q, l), +w => +s2 => +l2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2)))
    case 0n Nt.Ins.call{_, _, _} _:
      {==}
    case 1n+(+m) Nt.Ins.call{+f, +es, +d} +k:
      words(Nt.State.exps(State.paged(s, q), es, ls), Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(m, b, ws, State.paged(s, q), fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(m, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs))), q, p, exprs(es, ls, s, p, q, le, l), +ws => coded(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(m, b, ws, State.paged(s, q), fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(m, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)), q, p, code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), find(fs, Nt.Fn.rt{f}, all)), +b => +kb => then(Nt.Ins.run(m, b, ws, State.paged(s, q), fs), Nt.Ins.run(m, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs), q, p, run(m, b, ws, s, fs, p, q, le, all, kb, l), +w => +s2 => +l2 => run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d} +k:
      fix(Nt.State.test(State.paged(s, q), o, x, y, ls), Nt.State.test(s, o, x, y, ls), Nt.State.exp(State.paged(s, q), a, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), State.paged(s, q), fs), u => Nt.Res.more{}, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, q, p, tests(o, x, y, ls, s, p, q, le, l), expr(a, ls, s, p, q, le, l), +w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs, p, q, le, all, k, l), u => {==})
    case 1n+(+m) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} +k:
      fix(Nt.State.test(State.paged(s, q), o, x, y, ls), Nt.State.test(s, o, x, y, ls), Nt.State.exp(State.paged(s, q), a, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), State.paged(s, q), fs), u => Nt.Res.words(Nt.State.exps(State.paged(s, q), es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(m, b, ws, State.paged(s, q), fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(m, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)))), q, p, tests(o, x, y, ls, s, p, q, le, l), expr(a, ls, s, p, q, le, l), +w => run(1n+m, d, Nt.Wds.snoc(ls, w), s, fs, p, q, le, all, k, l),
        u => words(Nt.State.exps(State.paged(s, q), es, ls), Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(m, b, ws, State.paged(s, q), fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(m, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs))), q, p, exprs(es, ls, s, p, q, le, l), +ws => coded(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(m, b, ws, State.paged(s, q), fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.need(Nt.Ins.run(m, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs)), q, p, code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), find(fs, Nt.Fn.rt{f}, all)), +b => +kb => need(Nt.Ins.run(m, b, ws, State.paged(s, q), fs), Nt.Ins.run(m, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs), q, p, run(m, b, ws, s, fs, p, q, le, all, kb, l), +w => +s2 => +l2 => run(1n+m, d, Nt.Wds.snoc(ls, w), s2, fs, p, q, le, all, k, l2)))))
    case 0n Nt.Ins.jump{_, _} _:
      {==}
    case 1n+(+m) Nt.Ins.jump{+f, +es} _:
      words(Nt.State.exps(State.paged(s, q), es, ls), Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(m, b, ws, State.paged(s, q), fs)), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(m, b, ws, s, fs)), q, p, exprs(es, ls, s, p, q, le, l), +ws => coded(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(m, b, ws, State.paged(s, q), fs), b => Nt.Ins.run(m, b, ws, s, fs), q, p, code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), find(fs, f, all)), +b => +kb => run(m, b, ws, s, fs, p, q, le, all, kb, l)))
    case 0n Nt.Ins.goto{_, _} _:
      {==}
    case 1n+(+m) Nt.Ins.goto{+i, +es} _:
      words(Nt.State.exps(State.paged(s, q), es, ls), Nt.State.exps(s, es, ls), ws => Nt.Res.word(Nt.State.exp(State.paged(s, q), i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(m, b, ws, State.paged(s, q), fs))), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(m, b, ws, s, fs))), q, p, exprs(es, ls, s, p, q, le, l), +ws => word(Nt.State.exp(State.paged(s, q), i, ls), Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(m, b, ws, State.paged(s, q), fs)), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(m, b, ws, s, fs)), q, p, expr(i, ls, s, p, q, le, l), +x => goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(m, b, ws, State.paged(s, q), fs), b => Nt.Ins.run(m, b, ws, s, fs), q, p, named(fs, Nt.Wd.fn(x), all), +b => +kb => run(m, b, ws, s, fs, p, q, le, all, kb, l))))
    case _ Nt.Ins.ret{+e} _:
      word(Nt.State.exp(State.paged(s, q), e, ls), Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, State.paged(s, q)}, w => Nt.Res.ret{w, s}, q, p, expr(e, ls, s, p, q, le, l), +w => ({==}, l))
    case _ Nt.Ins.trap{} _:
      {==}
