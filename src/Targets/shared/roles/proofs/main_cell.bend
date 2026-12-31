# roles: the words of a cell that waits
# =====================================
#
# Between two steps a call is a cell: a header, a word for the role, and the words of the call. The code reads them back by
# their places, and the last one is the frame. Both roles have such cells.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../main.bend as Ma
import ./main_kept.bend as Ke

# Places in a list of trees
# -------------------------

def Drop(i: Nat, zs: Gc.Tree) -> Gc.Tree:
  match i zs:
    case 0n zs: zs
    case 1n+p Gc.Tree.con{_, rest}: Drop(p, rest)
    case 1n+_ Gc.Tree.nil{}: Gc.Tree.nil{}
    case 1n+_ Gc.Tree.leaf{_}: Gc.Tree.nil{}
    case 1n+_ Gc.Tree.cell{_, _, _}: Gc.Tree.nil{}

def Tail(zs: Gc.Tree) -> Gc.Tree:
  match zs:
    case Gc.Tree.con{_, rest}: rest
    case Gc.Tree.nil{}: Gc.Tree.nil{}
    case Gc.Tree.leaf{_}: Gc.Tree.nil{}
    case Gc.Tree.cell{_, _, _}: Gc.Tree.nil{}

def Head(zs: Gc.Tree) -> Maybe<&2, Gc.Tree>:
  match zs:
    case Gc.Tree.con{x, _}: Some{x}
    case Gc.Tree.nil{}: None{}
    case Gc.Tree.leaf{_}: None{}
    case Gc.Tree.cell{_, _, _}: None{}

def drop.nil(i: Nat) -> {Drop(i, Gc.Tree.nil{}) == Gc.Tree.nil{} : Gc.Tree}:
  match i:
    case 0n: {==}
    case 1n+_: {==}

def drop.next(i: Nat, zs: Gc.Tree) -> {Drop(1n+i, zs) == Tail(Drop(i, zs)) : Gc.Tree}:
  match i zs:
    case 0n Gc.Tree.con{_, _}: {==}
    case 0n Gc.Tree.nil{}: {==}
    case 0n Gc.Tree.leaf{_}: {==}
    case 0n Gc.Tree.cell{_, _, _}: {==}
    case 1n+(+p) Gc.Tree.con{_, +rest}: drop.next(p, rest)
    case 1n+_ Gc.Tree.nil{}: {==}
    case 1n+_ Gc.Tree.leaf{_}: {==}
    case 1n+_ Gc.Tree.cell{_, _, _}: {==}

def drop.at(i: Nat, zs: Gc.Tree) -> {Hp.Tree.at(zs, i) == Head(Drop(i, zs)) : Maybe<&2, Gc.Tree>}:
  match i zs:
    case 0n Gc.Tree.con{_, _}: {==}
    case 0n Gc.Tree.nil{}: {==}
    case 0n Gc.Tree.leaf{_}: {==}
    case 0n Gc.Tree.cell{_, _, _}: {==}
    case 1n+(+p) Gc.Tree.con{_, +rest}: drop.at(p, rest)
    case 1n+_ Gc.Tree.nil{}: {==}
    case 1n+_ Gc.Tree.leaf{_}: {==}
    case 1n+_ Gc.Tree.cell{_, _, _}: {==}

# one word holds each of the trees
def Values(js: Gc.Tree) -> Data:
  match js:
    case Gc.Tree.con{+x, rest}: Gc.And(Ss.T(Sh.Is.value(x)), Values(rest))
    case Gc.Tree.nil{}: Unit
    case Gc.Tree.leaf{_}: Unit
    case Gc.Tree.cell{_, _, _}: Unit

def values.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree) -> Values(Re.Ctor.tree(n, k, d, xs)):
  match n:
    case 0n: Unit{}
    case 1n+_: Unit{}

def values.held(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree) -> Values(Re.Held.tree(n, w, t, f, xs)):
  match n:
    case 0n: Unit{}
    case 1n+_: Unit{}

def values.val(vs: Fl.Val) -> Values(Re.Val.tree(vs, True{})):
  match vs:
    case Fl.Val.con{+a, +b}: (Sp.tree.value(a), values.val(b))
    case Fl.Val.nil{}: Unit{}
    case Fl.Val.ctor{+k, +ws}: values.ctor(Fl.Val.length(ws), k, Fl.Val.is_data(Fl.Val.ctor{k, ws}), Re.Val.tree(ws, True{}))
    case Fl.Val.fun{+f, +ws}: values.held(Fl.Val.length(ws), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(ws, True{}))
    case Fl.Val.exp{+f, +ws}: values.held(Fl.Val.length(ws), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(ws, True{}))
    case Fl.Val.u32{_}: Unit{}
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}
    case Fl.Val.nat{_}: Unit{}
    case Fl.Val.word{_, _}: Unit{}
    case Fl.Val.odd{_}: Unit{}

# The loads
# ---------

# the words of the code e that hold the trees zs, with the tail
def Loads(+h: Ss.Here, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +zs: Gc.Tree) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, ws => Gc.And({Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, Ss.Here.all(h, zs, ws)))

def all.con(h: Ss.Here, +x: Gc.Tree, +zs: Gc.Tree, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: Ss.Here.holds(h, x, w), b: Ss.Here.all(h, zs, ws)) -> Ss.Here.all(h, Gc.Tree.con{x, zs}, Con{w, ws}):
  match h:
    case Ss.Here{_, _, _, _, _}: (a, b)

def loads.con(+h: Ss.Here, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +x: Gc.Tree, +zs: Gc.Tree, a: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), e, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, x, v))), b: Loads(h, es, ls, zs)) -> Loads(h, Con{e, es}, ls, Gc.Tree.con{x, zs}):
  match a b:
    case Tuple{+w, Tuple{e1, h1}} Tuple{+ws, Tuple{e2, h2}}:
      (Con{w, ws}, (Sc.exps.con(h, e, es, ls, w, ws, e1, e2), all.con(h, x, zs, w, ws, h1, h2)))

def all.nil(h: Ss.Here) -> Ss.Here.all(h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}: Unit{}

def loads.one(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree, +w: Nt.Wd, e1: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, h1: Ss.Here.holds(h, x, w)) -> Loads(h, [e], ls, Gc.Tree.con{x, Gc.Tree.nil{}}):
  loads.con(h, e, Nil{}, ls, x, Gc.Tree.nil{}, (w, (e1, h1)), (Nil{}, (Sc.exps.nil(h, ls), all.nil(h))))

# FACT: the words from the place i of the cell in the local 0 on, and the word k after them
def args.load(js: Gc.Tree, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +zs: Gc.Tree, +more: Gc.Tree, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, w), +e0: Nt.Exp, +has: {Nt.State.exp(Ss.Here.state(h), e0, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +here: {Drop(i, zs) == Re.Trees.append(js, more) : Gc.Tree}, vals: Values(js), +k: Nt.Exp, +kw: Nt.Wd, +ek: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{kw} : Maybe<&2, Nt.Wd>}, +zk: Gc.Tree, +hk: Ss.Here.holds(h, zk, kw)) ->
  Loads(h, Ma.Exps.args(Gc.Tree.count(js), e0, i, k), ls, Re.Trees.append(js, Gc.Tree.con{zk, Gc.Tree.nil{}})):
  match js here vals:
    case Gc.Tree.con{+z, +rest} +here Tuple{+v, vals}:
      +d = {Re.Trees.append(rest, more) : Gc.Tree}
      loads.con(h, Nt.Exp.load{e0, i}, Ma.Exps.args(Gc.Tree.count(rest), e0, 1n+i, k), ls, z, Re.Trees.append(rest, Gc.Tree.con{zk, Gc.Tree.nil{}}),
        Sh.load(x, fine, h, live, Nt.Cell.frame{}, {==}, False{}, zs, w, holds, i, z, (%Equal.sym(Maybe<&2, Gc.Tree>, Hp.Tree.at(zs, i), Head(Drop(i, zs)), drop.at(i, zs)) : {_ == Some{z} : Maybe<&2, Gc.Tree>};
          %Equal.sym(Gc.Tree, Drop(i, zs), Gc.Tree.con{z, d}, here) : {Head(_) == Some{z} : Maybe<&2, Gc.Tree>}; {==}), v, e0, ls, has),
        args.load(rest, 1n+i, x, fine, h, live, zs, more, w, ls, holds, e0, has, (%Equal.sym(Gc.Tree, Drop(1n+i, zs), Tail(Drop(i, zs)), drop.next(i, zs)) : {_ == d : Gc.Tree}; %Equal.sym(Gc.Tree, Drop(i, zs), Gc.Tree.con{z, d}, here) : {Tail(_) == d : Gc.Tree}; {==}), vals, k, kw, ek, zk, hk))
    case Gc.Tree.nil{} _ _: loads.one(h, k, ls, zk, kw, ek, hk)
    case Gc.Tree.leaf{_} _ _: loads.one(h, k, ls, zk, kw, ek, hk)
    case Gc.Tree.cell{_, _, _} _ _: loads.one(h, k, ls, zk, kw, ek, hk)

# The size and the last word
# --------------------------

def append.one(js: Gc.Tree, +z: Gc.Tree) -> {Gc.Tree.count(Re.Trees.append(js, Gc.Tree.con{z, Gc.Tree.nil{}})) == 1n+Gc.Tree.count(js) : Nat}:
  match js:
    case Gc.Tree.con{_, +rest}: Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{z, Gc.Tree.nil{}})), 1n+Gc.Tree.count(rest), append.one(rest, z))
    case Gc.Tree.nil{}: {==}
    case Gc.Tree.leaf{_}: {==}
    case Gc.Tree.cell{_, _, _}: {==}

def append.at(js: Gc.Tree, +z: Gc.Tree) -> {Hp.Tree.at(Re.Trees.append(js, Gc.Tree.con{z, Gc.Tree.nil{}}), Gc.Tree.count(js)) == Some{z} : Maybe<&2, Gc.Tree>}:
  match js:
    case Gc.Tree.con{_, +rest}: append.at(rest, z)
    case Gc.Tree.nil{}: {==}
    case Gc.Tree.leaf{_}: {==}
    case Gc.Tree.cell{_, _, _}: {==}

# a load that gives a word is in the memory
def has.of(b: Bool, +m: List<&2, Nt.Wd>, +a: Nat, +v: Nt.Wd, e: {Nt.Mem.load.if(b, m, a) == Some{v} : Maybe<&2, Nt.Wd>}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: K.none.some(Nt.Wd, {False{} == True{} : Bool}, v, e)

def head.of(+h: Ss.Here, +l: Maybe<&2, Nt.Wd>, +u: Nt.Wd, r: Hp.Ex(Nt.Wd, v => Gc.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Gc.Tree.leaf{u}, v)))) -> {l == Some{u} : Maybe<&2, Nt.Wd>}:
  match r:
    case Tuple{+v, Tuple{e, holds}}:
      %Sv.leaf.word(h, u, v, holds) : {l == Some{_} : Maybe<&2, Nt.Wd>}
      e

# FACT: the header of a cell
def head.exp(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +n: Nat, +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{n, f}}, zs}}, w), +e0: Nt.Exp,
  +has: {Nt.State.exp(Ss.Here.state(h), e0, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e0, 0n}, ls) == Some{Nt.Wd.hdr{n, f}} : Maybe<&2, Nt.Wd>}:
  head.of(h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e0, 0n}, ls), Nt.Wd.hdr{n, f}, Sh.load(x, fine, h, live, Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{n, f}}, zs}, w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{n, f}}, {==}, {==}, e0, ls, has))

def Exp.size(+e0: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{e0, 0n}, e0}

def op.two(s: Ss.Here, +o: Nt.Op, +e1: Nt.Exp, +e2: Nt.Exp, +ls: List<&2, Nt.Wd>, +v1: Nt.Wd, +v2: Nt.Wd, +z: Maybe<&2, Nt.Wd>, h1: {Nt.State.exp(Ss.Here.state(s), e1, ls) == Some{v1} : Maybe<&2, Nt.Wd>}, h2: {Nt.State.exp(Ss.Here.state(s), e2, ls) == Some{v2} : Maybe<&2, Nt.Wd>}, e: {Nt.Op.run(o, v1, v2) == z : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(s), Nt.Exp.op{o, e1, e2}, ls) == z : Maybe<&2, Nt.Wd>}:
  match s h1 h2:
    case Ss.Here{+m, +r, +g, _, _} +h1 +h2:
      +a = {Nt.Exp.run(e1, ls, m, Gc.Regs.words(r), Hp.Eng.pages(g)) : Maybe<&2, Nt.Wd>}
      +b = {Nt.Exp.run(e2, ls, m, Gc.Regs.words(r), Hp.Eng.pages(g)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{v1}, h1) : {Nt.Exp.op.run(o, _, b) == z : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{v2}, h2) : {Nt.Exp.op.run(o, Some{v1}, _) == z : Maybe<&2, Nt.Wd>}
      e

def size.ptr(+n: Nat, +f: Nt.Fn, +w: Nt.Wd, +fn: {Nt.Nat.fits(n) == True{} : Bool}, p: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}))) -> {Nt.Op.run(Nt.Op.size{}, Nt.Wd.hdr{n, f}, w) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  match p:
    case Tuple{+a, Tuple{+u, e}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, e) : {Nt.Op.run(Nt.Op.size{}, Nt.Wd.hdr{n, f}, _) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}
      O.size(Nt.Cell.frame{}, False{}, a, u, Nt.Wd.hdr{n, f}, n, {==}, fn)

# FACT: how many words it has
def size.exp(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +n: Nat, +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{n, f}}, zs}}, w), +e0: Nt.Exp,
  +has: {Nt.State.exp(Ss.Here.state(h), e0, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +fn: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.State.exp(Ss.Here.state(h), Exp.size(e0), ls) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  op.two(h, Nt.Op.size{}, Nt.Exp.load{e0, 0n}, e0, ls, Nt.Wd.hdr{n, f}, w, Some{Nt.Wd.num{n}}, head.exp(x, fine, h, live, n, f, zs, w, ls, holds, e0, has), has,
    size.ptr(n, f, w, fn, Sh.pointer(h, Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{n, f}}, zs}, w, holds)))

def one.less(+n: Nat, +f: {Nt.Nat.fits(1n+n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  +e = {K.sub.zero(n) : {Nat.sub(n, 0n) == n : Nat}}
  Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}), Some{Nt.Wd.num{Nat.sub(n, 0n)}}, Some{Nt.Wd.num{n}},
    O.sub(1n+n, 1n, K.le.of_zero(n), Sg.fits.less(Nat.sub(n, 0n), 1n+n, (%Equal.sym(Nat, Nat.sub(n, 0n), n, e) : Gc.Le(_, 1n+n); L.le.up(1n, n)), f)), Equal.cong(Nat, Maybe<&2, Nt.Wd>, k => Some{Nt.Wd.num{k}}, Nat.sub(n, 0n), n, e))

# the last word
def Exp.last(+e0: Nt.Exp) -> Nt.Exp:
  Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, e0), Rt.Sub(Exp.size(e0), Rt.N(1n))), 0n}

def in.end(+a: Nat, +i: Nat, +pages: Nat, +end: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: {Nt.Mem.has(Nat.add(i, a), pages) == True{} : Bool}) -> Gc.Le(1n+Nat.add(i, a), end):
  %Equal.sym(Nat, end, Nat.mul(pages, Nt.Page.words()), e) : Gc.Le(1n+Nat.add(i, a), _)
  Me.lt.to(Nat.add(i, a), Nat.mul(pages, Nt.Page.words()), h)

# the word i of a cell, by its address
def last.of(+m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +u: Bool, +i: Nat, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +v: Nt.Wd, +l: {Nt.Mem.load(m, pages, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, i) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, Nt.Wd.none{}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+i}, Nt.Wd.num{1n})), 0n) == Some{v} : Maybe<&2, Nt.Wd>}:
  +b = Nat.add(i, a)
  +in = {in.end(a, i, pages, end, e, has.of(Nt.Mem.has(b, pages), m, b, v, l)) : Gc.Le(1n+b, end)}
  +fb = {Ft.below(b, end, cap, K.le.trans(b, 1n+b, end, L.le.up(1n, b), in)) : {Nt.Nat.fits(b) == True{} : Bool}}
  +fa = {Ft.below(a, end, cap, K.le.trans(a, 1n+b, end, L.lin([a, i], L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), in)) : {Nt.Nat.fits(a) == True{} : Bool}}
  +p = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}
  +z = {Some{v} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.adr{}, p, Nt.Wd.none{}), Some{Nt.Wd.adr{a}}, O.adr.ptr(Nt.Cell.frame{}, False{}, a, u, Nt.Wd.none{}, fa)) : {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, _, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+i}, Nt.Wd.num{1n})), 0n) == z : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+i}, Nt.Wd.num{1n}), Some{Nt.Wd.num{i}}, one.less(i, fi)) : {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, _), 0n) == z : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{i}), Some{Nt.Wd.adr{b}}, O.plus(a, i, fb)) : {Nt.Exp.load.run(m, pages, _, 0n) == z : Maybe<&2, Nt.Wd>}
  l

def last.ptr(+m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +w: Nt.Wd, +i: Nat, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +v: Nt.Wd, p: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd})), +l: {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, Nt.Wd.none{}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+i}, Nt.Wd.num{1n})), 0n) == Some{v} : Maybe<&2, Nt.Wd>}:
  match p:
    case Tuple{+a, Tuple{+u, +ew}}:
      +q = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}
      %Equal.sym(Nt.Wd, w, q, ew) : {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, _, Nt.Wd.none{}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+i}, Nt.Wd.num{1n})), 0n) == Some{v} : Maybe<&2, Nt.Wd>}
      last.of(m, pages, end, a, u, i, fi, e, cap, v, (%ew : {Nt.Mem.load(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>}; l))

def last.run(+m: List<&2, Nt.Wd>, +pages: Nat, +e: Maybe<&2, Nt.Wd>, +z: Maybe<&2, Nt.Wd>, +w: Nt.Wd, +n: Nat, +v: Nt.Wd, he: {e == Some{w} : Maybe<&2, Nt.Wd>}, hz: {z == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>},
  h: {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, Nt.Wd.none{}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{n}, Nt.Wd.num{1n})), 0n) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.adr{}, e, Some{Nt.Wd.none{}}), Nt.Exp.op.run(Nt.Op.sub{}, z, Some{Nt.Wd.num{1n}})), 0n) == Some{v} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e, Some{w}, he) : {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.adr{}, _, Some{Nt.Wd.none{}}), Nt.Exp.op.run(Nt.Op.sub{}, z, Some{Nt.Wd.num{1n}})), 0n) == Some{v} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, z, Some{Nt.Wd.num{n}}, hz) : {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, Nt.Wd.none{}), Nt.Exp.op.run(Nt.Op.sub{}, _, Some{Nt.Wd.num{1n}})), 0n) == Some{v} : Maybe<&2, Nt.Wd>}
  h

def last.word(x: Ss.Fix, h: Ss.Here, live: Ss.Here.live(x, h), +w: Nt.Wd, +i: Nat, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +e0: Nt.Exp, +ls: List<&2, Nt.Wd>, +has: {Nt.State.exp(Ss.Here.state(h), e0, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +hz: {Nt.State.exp(Ss.Here.state(h), Exp.size(e0), ls) == Some{Nt.Wd.num{1n+i}} : Maybe<&2, Nt.Wd>}, p: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd})), +v: Nt.Wd, +l: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e0, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Exp.last(e0), ls) == Some{v} : Maybe<&2, Nt.Wd>}:
  match x h live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} +live:
      +pages = Hp.Eng.pages(g)
      +e = {Nt.Exp.run(e0, ls, m, Gc.Regs.words(r), pages) : Maybe<&2, Nt.Wd>}
      +lv = {Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live) : Hp.Live(y, q, max, r, g, new, old)}
      last.run(m, pages, e, Nt.Exp.run(Exp.size(e0), ls, m, Gc.Regs.words(r), pages), w, 1n+i, v, has, hz,
        last.ptr(m, pages, Gc.Regs.end(r), w, i, fi, Ke.end.of(y, q, max, r, g, new, old, lv), Ke.cap.of(y, q, max, r, g, new, old, lv), v, p, (%has : {Nt.Exp.load.run(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>}; l)))

def last.put(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +w: Nt.Wd, +i: Nat, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +e0: Nt.Exp, +ls: List<&2, Nt.Wd>, +has: {Nt.State.exp(Ss.Here.state(h), e0, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +hz: {Nt.State.exp(Ss.Here.state(h), Exp.size(e0), ls) == Some{Nt.Wd.num{1n+i}} : Maybe<&2, Nt.Wd>}, +p: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd})), +z: Gc.Tree,
  l: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e0, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v)))) -> Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Exp.last(e0), ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  match l:
    case Tuple{+v, Tuple{e, hv}}: (v, (last.word(x, h, live, w, i, fi, e0, ls, has, hz, p, v, e), hv))

# FACT: the last word of a cell, which holds the tree z
def last.exp(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +i: Nat, +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{1n+i, f}}, zs}}, w), +e0: Nt.Exp,
  +has: {Nt.State.exp(Ss.Here.state(h), e0, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +z: Gc.Tree, +at: {Hp.Tree.at(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{1n+i, f}}, zs}, i) == Some{z} : Maybe<&2, Gc.Tree>}, +val: Ss.T(Sh.Is.value(z))) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Exp.last(e0), ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  last.put(x, h, live, w, i, fi, e0, ls, has, size.exp(x, fine, h, live, 1n+i, f, zs, w, ls, holds, e0, has, fi), Sh.pointer(h, Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{1n+i, f}}, zs}, w, holds), z,
    Sh.load(x, fine, h, live, Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{1n+i, f}}, zs}, w, holds, i, z, at, val, e0, ls, has))
