# roles: a code with no frame that can wait has no site
# =====================================================
#
# Site.ins of ../main.bend puts offers in the code of a block. FACT none: with no waiters it gives the code back. So what is proven of a code with its
# sites holds for the code itself, with no waiters: a helper is this case.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../main.bend as Ma

def Ws() -> Data:
  List<&2, Ma.Waiter>

def Hs() -> Data:
  List<&2, Ma.Held>

def found.none(+n: Nat, f: Maybe<&2, Nt.Fn>) -> {Ma.Held.add(n, Maybe.bind(&2, Nt.Fn, Ma.Waiter, f, f => Ma.Waits.find(Nil{}, f)), Nil{}) == Nil{} : Hs()}:
  match f:
    case None{}:
      {==}
    case Some{_}:
      {==}

def helds.none(k: Maybe<&2, Nat>) -> {Ma.Helds.find(Nil{}, k) == None{} : Maybe<&2, Ma.Waiter>}:
  match k:
    case None{}:
      {==}
    case Some{_}:
      {==}

def jump.bare(ok: Bool, +b: Nat, +bs: Nat, +g: Nt.Fn, +es: List<&2, Nt.Exp>, +n: Nat) -> {Ma.Site.jump(ok, b, bs, None{}, g, es, n) == Nt.Ins.jump{g, es} : Nt.Ins}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def jump.none(ok: Bool, +b: Nat, +bs: Nat, +w: Maybe<&2, Ma.Waiter>, +e: {w == None{} : Maybe<&2, Ma.Waiter>}, +g: Nt.Fn, +es: List<&2, Nt.Exp>, +n: Nat) -> {Ma.Site.jump(ok, b, bs, w, g, es, n) == Nt.Ins.jump{g, es} : Nt.Ins}:
  %Equal.sym(Maybe<&2, Ma.Waiter>, w, None{}, e) : {Ma.Site.jump(ok, b, bs, _, g, es, n) == Nt.Ins.jump{g, es} : Nt.Ins}
  jump.bare(ok, b, bs, g, es, n)

# FACT
def none(c: Nt.Ins, +b: Nat, +bs: Nat, +n: Nat) -> {Ma.Site.ins(c, b, bs, Nil{}, n, Nil{}) == c : Nt.Ins}:
  match c:
    case Nt.Ins.let{+e, +d}:
      Equal.cong(Nt.Ins, Nt.Ins, x => Nt.Ins.let{e, x}, Ma.Site.ins(d, b, bs, Nil{}, 1n+n, Nil{}), d, none(d, b, bs, 1n+n))
    case Nt.Ins.if{+o, +x, +y, +h, +m}:
      %Equal.sym(Nt.Ins, Ma.Site.ins(h, b, bs, Nil{}, n, Nil{}), h, none(h, b, bs, n)) : {Nt.Ins.if{o, x, y, _, Ma.Site.ins(m, b, bs, Nil{}, n, Nil{})} == Nt.Ins.if{o, x, y, h, m} : Nt.Ins}
      Equal.cong(Nt.Ins, Nt.Ins, z => Nt.Ins.if{o, x, y, h, z}, Ma.Site.ins(m, b, bs, Nil{}, n, Nil{}), m, none(m, b, bs, n))
    case Nt.Ins.cell{+t, +es, +d}:
      %Equal.sym(Hs(), Ma.Held.add(n, Maybe.bind(&2, Nt.Fn, Ma.Waiter, Ma.Frame.fn(t, es), f => Ma.Waits.find(Nil{}, f)), Nil{}), Nil{}, found.none(n, Ma.Frame.fn(t, es))) : {Nt.Ins.cell{t, es, Ma.Site.ins(d, b, bs, Nil{}, 1n+n, _)} == Nt.Ins.cell{t, es, d} : Nt.Ins}
      Equal.cong(Nt.Ins, Nt.Ins, x => Nt.Ins.cell{t, es, x}, Ma.Site.ins(d, b, bs, Nil{}, 1n+n, Nil{}), d, none(d, b, bs, 1n+n))
    case Nt.Ins.call{+u, +es, +d}:
      Equal.cong(Nt.Ins, Nt.Ins, x => Nt.Ins.call{u, es, x}, Ma.Site.ins(d, b, bs, Nil{}, 1n+n, Nil{}), d, none(d, b, bs, 1n+n))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      Equal.cong(Nt.Ins, Nt.Ins, z => Nt.Ins.fix{o, x, y, a, u, es, z}, Ma.Site.ins(d, b, bs, Nil{}, 1n+n, Nil{}), d, none(d, b, bs, 1n+n))
    case Nt.Ins.store{+a, +i, +e, +d}:
      Equal.cong(Nt.Ins, Nt.Ins, x => Nt.Ins.store{a, i, e, x}, Ma.Site.ins(d, b, bs, Nil{}, n, Nil{}), d, none(d, b, bs, n))
    case Nt.Ins.set{+i, +e, +d}:
      Equal.cong(Nt.Ins, Nt.Ins, x => Nt.Ins.set{i, e, x}, Ma.Site.ins(d, b, bs, Nil{}, n, Nil{}), d, none(d, b, bs, n))
    case Nt.Ins.jump{+g, +es}:
      +m = List.length(&2, Nt.Exp, es)
      jump.none(Nat.is_lt(m, Ma.Args.most()), b, bs, Ma.Helds.find(Nil{}, Ma.Exps.last(es)), helds.none(Ma.Exps.last(es)), g, es, m)
    case Nt.Ins.goto{_, _}:
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.put{_, _, _, _}:
      {==}
    case Nt.Ins.grow{_, _}:
      {==}
    case Nt.Ins.flat_get{_, _}:
      {==}
    case Nt.Ins.flat_set{_, _, _}:
      {==}
    case Nt.Ins.flat_grow{_, _}:
      {==}
    case Nt.Ins.trap{}:
      {==}
