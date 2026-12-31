# Link: each function of a program is one of its homes
# ====================================================
#
# The linker keeps the functions in a tree of pages, some of them without a place, and those
# of the runtime apart. Each of them is the function of its number in the object of its home.
# So no old function stays at its number, and none has the wrong home.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../shared/proofs/label_sorted.bend as S
import ./num_func.bend as F
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_state.bend as St
import ./num_cells.bend as C
import ./num_made.bend as Mk
import ./num_new.bend as Nw
import ../../../shared/parts.bend as Pt
import ../../../shared/backend.bend as Be

def Homes() -> Data:
  List<&2, Nb.Part>

def Fns() -> Data:
  List<&2, Lk.Func>

# Known functions
# ---------------

# each function of ss is one of the homes ps, or there is none
def Slots.known(ss: List<&2, Nb.Slot>, -ps: List<&2, Nb.Part>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Nb.Slot.empty{}, rest}:
      Slots.known(rest, ps)
    case Con{Nb.Slot.fn{h, u, b}, rest}:
      K.P2(Sigma<&2, &2, Ob.Obj, o => K.P2({Nb.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}, {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>})>, Slots.known(rest, ps))

# f is the function of its number in the object that ps has for its home
def Known(-ps: Homes(), +f: Lk.Func) -> Data:
  Sigma<&2, &2, Ob.Obj, o => K.P2({Nb.Parts.find(ps, F.H(f)) == Some{o} : Maybe<&2, Ob.Obj>}, {List.get(&2, Ob.Body, Lk.Obj.bodies(o), F.U(f)) == Some{F.B(f)} : Maybe<&2, Ob.Body>})>

def slots.of(ss: List<&2, Lk.Slot>, +r: List<&2, Nb.Slot>, -ps: Homes(), h: C.Slots.All(ss, f => Known(ps, f)), g: Slots.known(r, ps)) -> Slots.known(Nb.Slots.of(ss, r), ps):
  match ss:
    case Nil{}:
      g
    case Con{Lk.Slot.free{}, +rest}:
      (_, b) = h
      slots.of(rest, r, ps, b, g)
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, _, _}}, +rest}:
      (a, b) = h
      (a, slots.of(rest, r, ps, b, g))

# p holds of each function in the parts ps
def Parts.All(ps: List<&2, Lk.Part>, -p: Lk.Func -> Data) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Lk.Part{_, _, ss}, rest}:
      K.P2(C.Slots.All(ss, p), Parts.All(rest, p))

def parts.of(ps: List<&2, Lk.Part>, -qs: Homes(), h: Parts.All(ps, f => Known(qs, f))) -> Slots.known(Nb.Parts.slots(ps), qs):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (a, b) = h
      slots.of(ss, Nb.Parts.slots(rest), qs, a, parts.of(rest, qs, b))

def slots.all(fs: Fns(), +r: List<&2, Lk.Slot>, -p: Lk.Func -> Data, h: S.All(Lk.Func, fs, p), g: C.Slots.All(r, p)) -> C.Slots.All(Lk.Funcs.slots(fs, r), p):
  match fs:
    case Nil{}:
      g
    case Con{_, +rest}:
      (a, b) = h
      (a, slots.all(rest, r, p, b, g))

def free.all(n: Nat, +r: List<&2, Lk.Slot>, -p: Lk.Func -> Data, g: C.Slots.All(r, p)) -> C.Slots.All(Lk.Slots.free(n, r), p):
  match n:
    case 0n:
      g
    case 1n+m:
      (Unit{}, free.all(m, r, p, g))

# The runtime
# -----------

def Tail(bs: List<&2, Ob.Body>) -> List<&2, Ob.Body>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# bs without its first n
def Past(bs: List<&2, Ob.Body>, n: Nat) -> List<&2, Ob.Body>:
  match n:
    case 0n:
      bs
    case 1n+m:
      Tail(Past(bs, m))

def past.nil(n: Nat) -> {Past(Nil{}, n) == Nil{} : List<&2, Ob.Body>}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      %Equal.sym(List<&2, Ob.Body>, Past(Nil{}, m), Nil{}, past.nil(m)) : {Tail(_) == Nil{} : List<&2, Ob.Body>}
      {==}

def past.con(n: Nat, +b: Ob.Body, +r: List<&2, Ob.Body>) -> {Past(Con{b, r}, 1n+n) == Past(r, n) : List<&2, Ob.Body>}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      Equal.cong(List<&2, Ob.Body>, List<&2, Ob.Body>, l => Tail(l), Past(Con{b, r}, 1n+m), Past(r, m), past.con(m, b, r))

def First(bs: List<&2, Ob.Body>) -> Maybe<&2, Ob.Body>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, _}:
      Some{b}

def past.get(bs: List<&2, Ob.Body>, n: Nat) -> {List.get(&2, Ob.Body, bs, n) == First(Past(bs, n)) : Maybe<&2, Ob.Body>}:
  match bs n:
    case Nil{} +m:
      %Equal.sym(List<&2, Ob.Body>, Past(Nil{}, m), Nil{}, past.nil(m)) : {None{} == First(_) : Maybe<&2, Ob.Body>}
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+b, +rest} 1n++m:
      %Equal.sym(List<&2, Ob.Body>, Past(Con{b, rest}, 1n+m), Past(rest, m), past.con(m, b, rest)) : {List.get(&2, Ob.Body, rest, m) == First(_) : Maybe<&2, Ob.Body>}
      past.get(rest, m)

# the functions of the runtime from the number n on
def own.all(bs: List<&2, Ob.Body>, +n: Nat, +rt: Ob.Obj, +ps: Homes(), +e: {Past(Lk.Obj.bodies(rt), n) == bs : List<&2, Ob.Body>}) -> S.All(Lk.Func, F.Fns.of(bs, Nt.Home.rt{}, n, Nil{}), f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      ((rt, ({==}, Equal.trans(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Lk.Obj.bodies(rt), n), First(Past(Lk.Obj.bodies(rt), n)), Some{b}, past.get(Lk.Obj.bodies(rt), n),
        Equal.cong(List<&2, Ob.Body>, Maybe<&2, Ob.Body>, l => First(l), Past(Lk.Obj.bodies(rt), n), Con{b, rest}, e)))),
        own.all(rest, 1n+n, rt, ps, Equal.cong(List<&2, Ob.Body>, List<&2, Ob.Body>, l => Tail(l), Past(Lk.Obj.bodies(rt), n), Con{b, rest}, e)))

def runtime.all(+rt: Ob.Obj, +ps: Homes()) -> C.Slots.All(Lk.Runtime.slots(rt), f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f)):
  slots.all(Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{}), Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{}), f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f),
    (%Equal.sym(Fns(), Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{}), F.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : S.All(Lk.Func, _, f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f));
     own.all(Lk.Obj.bodies(rt), 0n, rt, ps, {==})),
    free.all(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{}, f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f), Unit{}))

# The homes
# ---------

def some.no(-G: Type, -A: Data, -x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), None{}, Some{x}, e))

def func.or(m: Maybe<&2, Lk.Func>, f: Lk.Func) -> Lk.Func:
  match m:
    case Some{g}:
      g
    case None{}:
      f

# b: what the object of a home has at the number u
def its.get(m: Maybe<&2, Ob.Body>, +h: Nt.Home, +u: Nat, +f: Lk.Func, e: {E.Its(h, u, m) == Some{f} : E.One()}) -> {m == Some{F.B(f)} : Maybe<&2, Ob.Body>}:
  match m:
    case Some{+b}:
      %Equal.cong(E.One(), Lk.Func, x => func.or(x, f), Some{F.Fn(h, u, b)}, Some{f}, e) : {Some{b} == Some{F.B(_)} : Maybe<&2, Ob.Body>}
      {==}
    case None{}:
      some.no({None{} == Some{F.B(f)} : Maybe<&2, Ob.Body>}, Lk.Func, f, e)

# a home of ps is not the runtime
def find.rest(h: Nt.Home, +rt: Ob.Obj, +ps: Homes(), +o: Ob.Obj, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, e: {Nb.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> {Nb.Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, h) == Some{o} : Maybe<&2, Ob.Obj>}:
  match h:
    case Nt.Home.def{_, _}:
      e
    case Nt.Home.rt{}:
      some.no({Nb.Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, Nt.Home.rt{}) == Some{o} : Maybe<&2, Ob.Obj>}, Ob.Obj, o,
        Equal.trans(Maybe<&2, Ob.Obj>, None{}, Nb.Parts.find(ps, Nt.Home.rt{}), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, Nb.Parts.find(ps, Nt.Home.rt{}), None{}, Nw.gone(ps, Nw.Rt(rt), Nt.Home.rt{}, {==}, new)), e))

def home.known(m: Maybe<&2, Ob.Obj>, +rt: Ob.Obj, +ps: Homes(), +f: Lk.Func, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +e: {Nb.Parts.find(ps, F.H(f)) == m : Maybe<&2, Ob.Obj>}, g: {E.Of(m, F.H(f), F.U(f)) == Some{f} : E.One()}) -> Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f):
  match m:
    case Some{+o}:
      (o, (find.rest(F.H(f), rt, ps, o, new, e), its.get(List.get(&2, Ob.Body, Lk.Obj.bodies(o), F.U(f)), F.H(f), F.U(f), f, g)))
    case None{}:
      some.no(Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f), Lk.Func, f, g)

# a function of a page
def its.known(-deep: Nat, -b: U32, -p: Nat, +rt: Ob.Obj, +ps: Homes(), +f: Lk.Func, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, h: St.Its(deep, St.Homes.of(ps), b, p, f)) -> Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f):
  (_, (_, g)) = h
  home.known(Nb.Parts.find(ps, F.H(f)), rt, ps, f, new, {==}, (%Nw.get(ps, rt, F.H(f), new) : {E.Of(_, F.H(f), F.U(f)) == Some{f} : E.One()}; g))

def fns.known(fs: Fns(), -deep: Nat, -b: U32, -p: Nat, +rt: Ob.Obj, +ps: Homes(), +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, h: S.All(Lk.Func, fs, f => St.Its(deep, St.Homes.of(ps), b, p, f))) -> S.All(Lk.Func, fs, f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (a, r) = h
      (its.known(deep, b, p, rt, ps, f, new, a), fns.known(rest, deep, b, p, rt, ps, new, r))

# Pages
# -----

# p holds of each function in the pages of the tree t, whose depth is d
def Tree.All(d: Nat, t: Lk.Pages, -p: Lk.Func -> Data) -> Data:
  match d t:
    case _ Lk.Pages.none{}:
      Unit
    case 0n Lk.Pages.page{_, q}:
      C.Page.All(q, p)
    case 1n+e Lk.Pages.node{_, lo, hi}:
      K.P2(Tree.All(e, lo, p), Tree.All(e, hi, p))
    case _ _:
      Empty

def Page.or(t: Lk.Pages, q: Lk.Page) -> Lk.Page:
  match t:
    case Lk.Pages.page{_, r}:
      r
    case _:
      q

def Pages.is_page(t: Lk.Pages) -> Bool:
  match t:
    case Lk.Pages.page{_, _}:
      True{}
    case _:
      False{}

def Pages.is_node(t: Lk.Pages) -> Bool:
  match t:
    case Lk.Pages.node{_, _, _}:
      True{}
    case _:
      False{}

def leaf.all(n: Nat, t: Lk.Pages, +a: U32, +y: Lk.Layout, +deep: Nat, -p: Lk.Func -> Data, e: {t == Lk.Pages.leaf(n, Lk.Pages.funcs(t), a, y, deep) : Lk.Pages}, h: S.All(Lk.Func, Lk.Pages.funcs(t), p)) -> Tree.All(0n, t, p):
  match n t:
    case _ Lk.Pages.none{}:
      Unit{}
    case 0n Lk.Pages.page{+s, +q}:
      K.ft(Tree.All(0n, Lk.Pages.page{s, q}, p), Equal.cong(Lk.Pages, Bool, x => Pages.is_page(x), Lk.Pages.page{s, q}, Lk.Pages.none{}, e))
    case 1n+_ Lk.Pages.page{+s, +q}:
      %Equal.sym(Lk.Page, q, Lk.Page.of(Lk.Page.funcs(q), Lk.Layout.places(y)),
        Equal.cong(Lk.Pages, Lk.Page, x => Page.or(x, q), Lk.Pages.page{s, q}, Lk.Pages.made(Lk.Page.of(Lk.Page.funcs(q), Lk.Layout.places(y)), a, y, deep), e)) : C.Page.All(_, p)
      C.page.all(Lk.Page.funcs(q), Lk.Layout.places(y), p, h)
    case 0n Lk.Pages.node{+s, +l, +r}:
      K.ft(Tree.All(0n, Lk.Pages.node{s, l, r}, p), Equal.cong(Lk.Pages, Bool, x => Pages.is_node(x), Lk.Pages.node{s, l, r}, Lk.Pages.none{}, e))
    case 1n+_ Lk.Pages.node{+s, +l, +r}:
      K.ft(Tree.All(0n, Lk.Pages.node{s, l, r}, p), Equal.cong(Lk.Pages, Bool, x => Pages.is_node(x), Lk.Pages.node{s, l, r}, Lk.Pages.made(Lk.Page.of(Nil{}, Lk.Layout.places(y)), a, y, deep), e))

# FACT: each function in the pages of the homes ps is known
def tree.all(d: Nat, t: Lk.Pages, +n: Nat, +a: Nat, +z: Nat, +y: Lk.Layout, +deep: Nat, +b: U32, +rt: Ob.Obj, +ps: Homes(), +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool},
  good: R.Good(d, n, a, y, deep, t), sound: St.Sound(d, deep, St.Homes.of(ps), b, z, t)) -> Tree.All(d, t, f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f)):
  match d t:
    case 0n +t0:
      (_, h) = sound
      leaf.all(n, t0, U32.from_nat(a), y, deep, f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f), good, fns.known(Lk.Pages.funcs(t0), deep, b, z, rt, ps, new, h))
    case 1n++e Lk.Pages.none{}:
      Unit{}
    case 1n++e Lk.Pages.page{+s, +q}:
      (e1, _) = good
      K.ft(Tree.All(1n+e, Lk.Pages.page{s, q}, f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f)), Equal.cong(Lk.Pages, Bool, x => Pages.is_page(x), Lk.Pages.page{s, q}, Lk.Pages.none{}, e1))
    case 1n++e Lk.Pages.node{+s, +lo, +hi}:
      (_, (gl, gh)) = good
      (sl, sh) = sound
      (tree.all(e, lo, n, a, z, y, deep, b, rt, ps, new, gl, sl), tree.all(e, hi, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), Nat.add(z, R.Two(e)), y, deep, b, rt, ps, new, gh, sh))

def parts.all(d: Nat, t: Lk.Pages, +a: U32, +y: Lk.Layout, +r: List<&2, Lk.Part>, -p: Lk.Func -> Data, h: Tree.All(d, t, p), g: Parts.All(r, p)) -> Parts.All(Lk.Pages.parts(d, t, a, y, r), p):
  match d t:
    case 0n Lk.Pages.none{}:
      g
    case 1n+_ Lk.Pages.none{}:
      g
    case 0n Lk.Pages.page{_, Lk.Page{_, _, _}}:
      (x, _) = h
      (x, g)
    case 1n++e Lk.Pages.page{+s, +q}:
      Empty.absurd(Parts.All(Lk.Pages.parts(1n+e, Lk.Pages.page{s, q}, a, y, r), p), h)
    case 0n Lk.Pages.node{+s, +l, +i}:
      Empty.absurd(Parts.All(Lk.Pages.parts(0n, Lk.Pages.node{s, l, i}, a, y, r), p), h)
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      (x, z) = h
      parts.all(e, lo, a, y, Lk.Pages.parts(e, hi, U32.add(a, U32.shln(1, e)), y, r), p, x, parts.all(e, hi, U32.add(a, U32.shln(1, e)), y, r, p, z, g))

def app.all(xs: Fns(), +ys: Fns(), -p: Lk.Func -> Data, h: S.All(Lk.Func, xs, p), g: S.All(Lk.Func, ys, p)) -> S.All(Lk.Func, List.append(&2, Lk.Func, xs, ys), p):
  match xs:
    case Nil{}:
      g
    case Con{_, +rest}:
      (a, b) = h
      (a, app.all(rest, ys, p, b, g))

def leaving.all(b: Bool, +r: Fns(), -more: Fns() -> Fns(), -p: Lk.Func -> Data, h: S.All(Lk.Func, r, p), g: S.All(Lk.Func, more(r), p)) -> S.All(Lk.Func, Lk.Leaving.if(b, r, more), p):
  match b:
    case True{}:
      g
    case False{}:
      h

# those without a place too
def over.all(d: Nat, t: Lk.Pages, +r: Fns(), -p: Lk.Func -> Data, h: Tree.All(d, t, p), +g: S.All(Lk.Func, r, p)) -> S.All(Lk.Func, Lk.Pages.over(t, r), p):
  match d t:
    case _ Lk.Pages.none{}:
      g
    case 0n Lk.Pages.page{_, Lk.Page{_, _, +os}}:
      (_, x) = h
      app.all(os, r, p, x, g)
    case 1n++e Lk.Pages.page{+s, +q}:
      Empty.absurd(S.All(Lk.Func, Lk.Pages.over(Lk.Pages.page{s, q}, r), p), h)
    case 0n Lk.Pages.node{+s, +l, +i}:
      Empty.absurd(S.All(Lk.Func, Lk.Pages.over(Lk.Pages.node{s, l, i}, r), p), h)
    case 1n++e Lk.Pages.node{+s, +lo, +hi}:
      (x, z) = h
      leaving.all(Bool.not(Nat.is_eq(Lk.Sum.over(s), 0n)), r, q => Lk.Pages.over(lo, Lk.Pages.over(hi, q)), p, g, over.all(e, lo, Lk.Pages.over(hi, r), p, x, over.all(e, hi, r, p, z, g)))

# The program
# -----------

def first.all(+l: Lk.Linked, +rt: Ob.Obj, +ps: Homes(), e: {Lk.Linked.runtime(l) == rt : Ob.Obj}) -> C.Slots.All(Lk.Runtime.slots(Lk.Linked.runtime(l)), f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f)):
  %Equal.sym(Ob.Obj, Lk.Linked.runtime(l), rt, e) : C.Slots.All(Lk.Runtime.slots(_), f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f))
  runtime.all(rt, ps)

# the program l with pages of the depth deep
def linked.known(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +ps: Homes(), +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, e: {Lk.Linked.runtime(l) == rt : Ob.Obj}, h: St.Paged(deep, St.Homes.of(ps), l)) ->
  Slots.known(Nb.Parts.slots(Con{Lk.Linked.first(l), Lk.Pages.parts(deep, Lk.Linked.pages(l), 0, Lk.Linked.layout(l), [Lk.Linked.over(l)])}), Con{Pt.Part{Nt.Home.rt{}, rt}, ps}):
  (_, (good, (sound, _))) = h
  +t = {tree.all(deep, Lk.Linked.pages(l), U32.to_nat(Lk.Linked.width(l)), 0n, 0n, Lk.Linked.layout(l), deep, Lk.Linked.width(l), rt, ps, new, good, sound) : Tree.All(deep, Lk.Linked.pages(l), f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f))}
  parts.of(Con{Lk.Linked.first(l), Lk.Pages.parts(deep, Lk.Linked.pages(l), 0, Lk.Linked.layout(l), [Lk.Linked.over(l)])}, Con{Pt.Part{Nt.Home.rt{}, rt}, ps},
    (first.all(l, rt, ps, e), parts.all(deep, Lk.Linked.pages(l), 0, Lk.Linked.layout(l), [Lk.Linked.over(l)], f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f), t,
      (slots.all(Lk.Pages.over(Lk.Linked.pages(l), Nil{}), Nil{}, f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f), over.all(deep, Lk.Linked.pages(l), Nil{}, f => Known(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, f), t, Unit{}), Unit{}), Unit{}))))

def slots.is(+l: Lk.Linked) -> {Nb.Parts.slots(Con{Lk.Linked.first(l), Lk.Pages.parts(Lk.Pages.depth(), Lk.Linked.pages(l), 0, Lk.Linked.layout(l), [Lk.Linked.over(l)])}) == Nb.Linked.slots(l) : List<&2, Nb.Slot>}:
  {==}

def step.runtime(+o: Lk.Linked, m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> {Lk.Linked.runtime(Lk.Step.linked(Lk.Step.on(o, m, es, deep))) == Lk.Linked.runtime(m) : Ob.Obj}:
  match m:
    case Lk.Linked{_, _, _, _, _}:
      {==}

def edited.runtime(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {Lk.Linked.runtime(Lk.Linked.edited(Lk.Linked.empty(), rt, es)) == rt : Ob.Obj}:
  {==}

# FACT: the runtime of a program
def runtime.is(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Linked.runtime(Nb.Parts.linked(rt, ps)) == rt : Ob.Obj}:
  %Equal.sym(Lk.Linked, Nb.Parts.linked(rt, ps), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth())), Mk.parts(rt, ps)) : {Lk.Linked.runtime(_) == rt : Ob.Obj}
  Equal.trans(Ob.Obj, Lk.Linked.runtime(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()))), Lk.Linked.runtime(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))), rt,
    step.runtime(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()), edited.runtime(rt, Nb.Parts.edits(ps)))

# FACT: each function of the program of the homes ps is one of them, or of the runtime
def slots.known(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}) ->
  Slots.known(Nb.Linked.slots(Nb.Parts.linked(rt, ps)), Con{Pt.Part{Nt.Home.rt{}, rt}, ps}):
  %slots.is(Nb.Parts.linked(rt, ps)) : Slots.known(_, Con{Pt.Part{Nt.Home.rt{}, rt}, ps})
  linked.known(Lk.Pages.depth(), Nb.Parts.linked(rt, ps), rt, ps, new, runtime.is(rt, ps), Nw.paged(rt, ps, new, fits))
