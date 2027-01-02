# Link: the number of a function is its place
# ===========================================
#
# Where (num_state) gives the number of the first slot that has a function. The parts of a
# program follow each other from 0 on, so this number is the place of the slot in the list of
# all slots. And the function is there: each function of the homes is once in the pages, in a
# slot or without a place, and those without a place have slots at the end.

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../../Shared/proofs/nat.bend as T
import ./num_tree.bend as R
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_state.bend as St
import ./num_cells.bend as C
import ./num_hash.bend as Hs
import ./num_slots.bend as L
import ./num_parts.bend as P
import ./num_tiles.bend as Ti
import ./num_pages.bend as Pg
import ./num_many.bend as Mn
import ./num_known.bend as Kn
import ./num_whole.bend as W
import ../../../../Shared/proofs/split.bend as By

# One slot
# --------
# the function z is at the number k of ns

# w is the number of z, which is one of the t slots ns; the first of these has the number n
def There(+w: Maybe<&2, U32>, +n: Nat, +t: Nat, +ns: L.Ns(), +z: Lk.Func) -> Data:
  Sigma<&2, &2, Nat, k => K.P2({w == Some{L.U(Nat.add(n, k))} : Maybe<&2, U32>}, K.P2({Nat.is_lt(k, t) == True{} : Bool}, {List.get(&2, Nb.Slot, ns, k) == Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}} : Maybe<&2, Nb.Slot>}))>

# z is there, or it is no time in the slots. c: how often it is there
def Found(+w: Maybe<&2, U32>, +c: Nat, +n: Nat, +t: Nat, +ns: L.Ns(), +z: Lk.Func) -> Data:
  Either<&2, &2, K.P2({c == 0n : Nat}, {w == None{} : Maybe<&2, U32>}), There(w, n, t, ns, z)>

# one slot more before them
def found.skip(+w: Maybe<&2, U32>, +c: Nat, +n: Nat, +t: Nat, +s: Nb.Slot, +ns: L.Ns(), +z: Lk.Func, h: Found(w, c, 1n+n, t, ns, z)) -> Found(w, c, n, 1n+t, Con{s, ns}, z):
  match h:
    case Inl{_}:
      h
    case Inr{Tuple{+k, Tuple{e, Tuple{lt, g}}}}:
      Inr{(1n+k, ((%Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)) : {w == Some{L.U(_)} : Maybe<&2, U32>}; e), (lt, g)))}

# FACT: in the slots ss from the number n on
def slots.at(ss: L.Ss(), +n: Nat, +r: L.Ns(), +qs: Kn.Homes(), +z: Lk.Func, +hz: Kn.Known(qs, z), h: C.Slots.All(ss, f => Kn.Known(qs, f))) ->
  Found(St.Slots.where(ss, L.U(n), z), C.Slots.times(ss, z), n, L.Len(ss), Nb.Slots.of(ss, r), z):
  match ss:
    case Nil{}:
      Inl{({==}, {==})}
    case Con{Lk.Slot.free{}, +rest}:
      (_, r2) = h
      found.skip(St.Slots.where(rest, L.U(1n+n), z), C.Slots.times(rest, z), n, L.Len(rest), Nb.Slot.empty{}, Nb.Slots.of(rest, r), z, slots.at(rest, 1n+n, r, qs, z, hz, r2))
    case Con{Lk.Slot.fn{Lk.Func{+x, +i, +u, +a, +ds, +m, +w, +b}}, +rest}:
      (r1, r2) = h
      +f = {Lk.Func{x, i, u, a, ds, m, w, b} : Lk.Func}
      By.bool.of(Cmp.is_eq(Lk.Func.cmp(z, f)), b2 => Found(St.Where.if(b2, L.U(n), St.Slots.where(rest, L.U(1n+n), z)), C.Hit(b2, C.Slots.times(rest, z)), n, 1n+L.Len(rest), Con{Nb.Slot.fn{F.H(f), F.U(f), F.B(f)}, Nb.Slots.of(rest, r)}, z), eb => Inr{(0n, ((%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Some{L.U(n)} == Some{L.U(_)} : Maybe<&2, U32>}; {==}), ({==}, {\{Tuple: +o => \{Tuple: +fo => go1 => \{Tuple: +p => \{Tuple: fp => gp => (+q = E.is.eq(Lk.Func.cmp(z, f), eb); +go = {go1 : {List.get(&2, Ob.Body, Lk.Obj.bodies(o), F.U(z)) == Some{F.B(z)} : Maybe<&2, Ob.Body>}}; %F.same.h(z, f, q) : {Some{Nb.Slot.fn{_, F.U(f), F.B(f)}} == Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}} : Maybe<&2, Nb.Slot>}; %F.same.u(z, f, q) : {Some{Nb.Slot.fn{F.H(z), _, F.B(f)}} == Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}} : Maybe<&2, Nb.Slot>}; +op = {K.some.inj(Ob.Obj, o, p, Equal.trans(Maybe<&2, Ob.Obj>, Some{o}, Nb.Parts.find(qs, F.H(z)), Some{p}, Equal.sym(Maybe<&2, Ob.Obj>, Nb.Parts.find(qs, F.H(z)), Some{o}, fo), (%Equal.sym(Nt.Home, F.H(z), F.H(f), F.same.h(z, f, q)) : {Nb.Parts.find(qs, _) == Some{p} : Maybe<&2, Ob.Obj>}; fp))) : {o == p : Ob.Obj}}; +g2 = {(%Equal.sym(Ob.Obj, o, p, op) : {List.get(&2, Ob.Body, Lk.Obj.bodies(_), F.U(z)) == Some{F.B(f)} : Maybe<&2, Ob.Body>}; (%Equal.sym(Nat, F.U(z), F.U(f), F.same.u(z, f, q)) : {List.get(&2, Ob.Body, Lk.Obj.bodies(p), _) == Some{F.B(f)} : Maybe<&2, Ob.Body>}; gp)) : {List.get(&2, Ob.Body, Lk.Obj.bodies(o), F.U(z)) == Some{F.B(f)} : Maybe<&2, Ob.Body>}}; +b3 = {K.some.inj(Ob.Body, F.B(z), F.B(f), Equal.trans(Maybe<&2, Ob.Body>, Some{F.B(z)}, List.get(&2, Ob.Body, Lk.Obj.bodies(o), F.U(z)), Some{F.B(f)}, Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Lk.Obj.bodies(o), F.U(z)), Some{F.B(z)}, go), g2)) : {F.B(z) == F.B(f) : Ob.Body}}; %b3 : {Some{Nb.Slot.fn{F.H(z), F.U(z), _}} == Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}} : Maybe<&2, Nb.Slot>}; {==}); \{}}; \{}}; \{}}; \{}} : @hz2: Kn.Known(qs, z) -> @hf2: Kn.Known(qs, f) -> {Some{Nb.Slot.fn{F.H(f), F.U(f), F.B(f)}} == Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}} : Maybe<&2, Nb.Slot>}}(hz, r1))))}, eb => found.skip(St.Slots.where(rest, L.U(1n+n), z), C.Slots.times(rest, z), n, L.Len(rest), Nb.Slot.fn{F.H(f), F.U(f), F.B(f)}, Nb.Slots.of(rest, r), z, slots.at(rest, 1n+n, r, qs, z, hz, r2)))

# One part after the other
# ------------------------

# how often z is in the parts
def Times(ps: P.Ps(), +z: Lk.Func) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Lk.Part{_, _, ss}, rest}:
      Nat.add(C.Slots.times(ss, z), Times(rest, z))

# a slot after those of ss
def of.get(ss: L.Ss(), +r: L.Ns(), +k: Nat) -> {List.get(&2, Nb.Slot, Nb.Slots.of(ss, r), Nat.add(L.Len(ss), k)) == List.get(&2, Nb.Slot, r, k) : Maybe<&2, Nb.Slot>}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      of.get(rest, r, k)

def found.join(+w: Maybe<&2, U32>, +v: Maybe<&2, U32>, +c: Nat, +d: Nat, +n: Nat, +ss: L.Ss(), +u: Nat, +r: L.Ns(), +z: Lk.Func, h: Found(w, c, n, L.Len(ss), Nb.Slots.of(ss, r), z), g: Found(v, d, Nat.add(n, L.Len(ss)), u, r, z)) ->
  Found(E.First(U32, w, v), Nat.add(c, d), n, Nat.add(L.Len(ss), u), Nb.Slots.of(ss, r), z):
  match h:
    case Inl{Tuple{ec, ew}}:
      %Equal.sym(Maybe<&2, U32>, w, None{}, ew) : Found(E.First(U32, _, v), Nat.add(c, d), n, Nat.add(L.Len(ss), u), Nb.Slots.of(ss, r), z)
      %Equal.sym(Nat, c, 0n, ec) : Found(v, Nat.add(_, d), n, Nat.add(L.Len(ss), u), Nb.Slots.of(ss, r), z)
      {\{Inl: +w962 => Inl{w962}; \{Inr: \{Tuple: +k2 => \{Tuple: e2 => \{Tuple: lt2 => g3 => (+m = L.Len(ss); Inr{(Nat.add(m, k2), ((%K.add.assoc(n, m, k2) : {v == Some{L.U(_)} : Maybe<&2, U32>}; e2), ((%Equal.sym(Cmp, Nat.cmp(Nat.add(m, k2), Nat.add(m, u)), Nat.cmp(k2, u), T.cmp.add(m, k2, u)) : {Cmp.is_lt(_) == True{} : Bool}; lt2), Equal.trans(Maybe<&2, Nb.Slot>, List.get(&2, Nb.Slot, Nb.Slots.of(ss, r), Nat.add(m, k2)), List.get(&2, Nb.Slot, r, k2), Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}}, of.get(ss, r, k2), g3))))}); \{}}; \{}}; \{}}; \{}}} : @h2: Found(v, d, Nat.add(n, L.Len(ss)), u, r, z) -> Found(v, d, n, Nat.add(L.Len(ss), u), Nb.Slots.of(ss, r), z)}(g)
    case Inr{t}:
      match t:
        case Tuple{+k, Tuple{e, Tuple{lt, g2}}}:
          %Equal.sym(Maybe<&2, U32>, w, Some{L.U(Nat.add(n, k))}, e) : Found(E.First(U32, _, v), Nat.add(c, d), n, Nat.add(L.Len(ss), u), Nb.Slots.of(ss, r), z)
          Inr{(k, ({==}, (K.lt.le.lt(k, L.Len(ss), Nat.add(L.Len(ss), u), lt, K.le.add(L.Len(ss), u)), g2)))}

# FACT: in parts that follow each other from the number n on
def parts.at(ps: P.Ps(), +n: Nat, +qs: Kn.Homes(), +z: Lk.Func, +hz: Kn.Known(qs, z), c: P.Chain(ps, n), h: Kn.Parts.All(ps, f => Kn.Known(qs, f))) -> Found(St.Parts.where(ps, z), Times(ps, z), n, P.Total(ps), Nb.Parts.slots(ps), z):
  match ps:
    case Nil{}:
      Inl{({==}, {==})}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, c2) = c
      (h1, h2) = h
      %Equal.sym(U32, i, L.U(n), e) : Found(E.First(U32, St.Slots.where(ss, _, z), St.Parts.where(rest, z)), Nat.add(C.Slots.times(ss, z), Times(rest, z)), n, Nat.add(L.Len(ss), P.Total(rest)), Nb.Slots.of(ss, Nb.Parts.slots(rest)), z)
      found.join(St.Slots.where(ss, L.U(n), z), St.Parts.where(rest, z), C.Slots.times(ss, z), Times(rest, z), n, ss, P.Total(rest), Nb.Parts.slots(rest), z, slots.at(ss, n, Nb.Parts.slots(rest), qs, z, hz, h1), parts.at(rest, Nat.add(n, L.Len(ss)), qs, z, hz, c2, h2))

# FACT: the pages have z in their slots, or without a place
def times.tree(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +z: Lk.Func, +g: R.Good(d, n, a, y, deep, t)) ->
  {Nat.add(Times(P.Of(d, t, a, y, r), z), Mn.Of(Ti.Plain(t), z)) == Nat.add(Mn.Of(Ti.Flat(d, t), z), Times(r, z)) : Nat}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {Nat.add(Times(P.Of(0n, _, a, y, r), z), Mn.Of(Ti.Plain(_), z)) == Nat.add(Mn.Of(Lk.Pages.funcs(_), z), Times(r, z)) : Nat}
      By.nat(n, n2 => {Nat.add(Times(P.Of(0n, Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep), a, y, r), z), Mn.Of(Ti.Plain(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep)), z)) == Nat.add(Mn.Of(Lk.Pages.funcs(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep)), z), Times(r, z)) : Nat}, K.add.zero(Times(r, z)), _ => (+w = Lk.Layout.places(y); +g2 = Lk.Page.of(Lk.Pages.funcs(t), w); +x = C.Slots.times(Lk.Page.slots(g2), z); +o = C.Fns.times(Lk.Page.over(g2), z); %Equal.sym(R.Fns(), Lk.Page.funcs(g2), Lk.Pages.funcs(t), R.of.funcs(Lk.Pages.funcs(t), w)) : {Nat.add(Nat.add(x, Times(r, z)), o) == Nat.add(C.Fns.times(_, z), Times(r, z)) : Nat}; %C.page.once(Lk.Pages.funcs(t), w, z) : {Nat.add(Nat.add(x, Times(r, z)), o) == Nat.add(_, Times(r, z)) : Nat}; Equal.trans(Nat, Nat.add(Nat.add(x, Times(r, z)), o), Nat.add(x, Nat.add(Times(r, z), o)), Nat.add(Nat.add(x, o), Times(r, z)), K.add.assoc(x, Times(r, z), o), (%K.add.comm(o, Times(r, z)) : {Nat.add(x, _) == Nat.add(Nat.add(x, o), Times(r, z)) : Nat}; Equal.sym(Nat, Nat.add(Nat.add(x, o), Times(r, z)), Nat.add(x, Nat.add(o, Times(r, z))), K.add.assoc(x, o, Times(r, z)))))))
    case 1n++e:
      +q = Ti.good.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +s = P.Of(e, hi, Nat.add(a, R.Two(e)), y, r)
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, lo, a, y, s), P.node.parts(e, n, a, y, deep, t, r, q)) : {Nat.add(Times(_, z), Mn.Of(Ti.Plain(t), z)) == Nat.add(Mn.Of(Ti.Flat(1n+e, t), z), Times(r, z)) : Nat}
      %Equal.sym(R.Fns(), Ti.Plain(t), Ti.Then(Ti.Plain(lo), Ti.Plain(hi)), Ti.plain.node(t, q)) : {Nat.add(Times(P.Of(e, lo, a, y, s), z), Mn.Of(_, z)) == Nat.add(Mn.Of(Ti.Flat(1n+e, t), z), Times(r, z)) : Nat}
      %Equal.sym(Nat, Mn.Of(Ti.Then(Ti.Plain(lo), Ti.Plain(hi)), z), Nat.add(Mn.Of(Ti.Plain(lo), z), Mn.Of(Ti.Plain(hi), z)), Mn.then.of(Ti.Plain(lo), Ti.Plain(hi), z)) : {Nat.add(Times(P.Of(e, lo, a, y, s), z), _) == Nat.add(Mn.Of(Ti.Flat(1n+e, t), z), Times(r, z)) : Nat}
      %Equal.sym(Nat, Mn.Of(Ti.Then(Ti.Flat(e, lo), Ti.Flat(e, hi)), z), Nat.add(Mn.Of(Ti.Flat(e, lo), z), Mn.Of(Ti.Flat(e, hi), z)), Mn.then.of(Ti.Flat(e, lo), Ti.Flat(e, hi), z)) :
        {Nat.add(Times(P.Of(e, lo, a, y, s), z), Nat.add(Mn.Of(Ti.Plain(lo), z), Mn.Of(Ti.Plain(hi), z))) == Nat.add(_, Times(r, z)) : Nat}
      Ti.fill.sum(Times(P.Of(e, lo, a, y, s), z), Mn.Of(Ti.Plain(lo), z), Mn.Of(Ti.Plain(hi), z), Mn.Of(Ti.Flat(e, lo), z), Mn.Of(Ti.Flat(e, hi), z), Times(s, z), Times(r, z), times.tree(e, n, a, y, deep, lo, s, z, Ti.good.lo(e, n, a, y, deep, t, g)),
        times.tree(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, hi, r, z, Ti.good.hi(e, n, a, y, deep, t, g)))

def funcs.times(fs: R.Fns(), +z: Lk.Func) -> {C.Slots.times(Lk.Funcs.slots(fs, Nil{}), z) == Mn.Of(fs, z) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(Nat, Nat, m => C.Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), m), C.Slots.times(Lk.Funcs.slots(rest, Nil{}), z), Mn.Of(rest, z), funcs.times(rest, z))

def cancel(c: Nat, +a: Nat, +b: Nat, h: {Nat.add(a, c) == Nat.add(b, c) : Nat}) -> {a == b : Nat}:
  match c:
    case 0n:
      %K.add.zero(a) : {_ == b : Nat}
      %K.add.zero(b) : {Nat.add(a, 0n) == _ : Nat}
      h
    case 1n++p:
      cancel(p, a, b, Equal.cong(Nat, Nat, m => Mn.Prev(m), 1n+Nat.add(a, p), 1n+Nat.add(b, p), (%K.add.succ(a, p) : {_ == 1n+Nat.add(b, p) : Nat}; (%K.add.succ(b, p) : {Nat.add(a, 1n+p) == _ : Nat}; h))))

# FACT: the parts after the runtime have z as often as the pages
def tail.times(+deep: Nat, +l: Lk.Linked, +z: Lk.Func, +g: W.Good(deep, l)) -> {Times(W.Tail(deep, l), z) == Mn.Of(Ti.Flat(deep, Lk.Linked.pages(l)), z) : Nat}:
  +t = Lk.Linked.pages(l)
  cancel(Mn.Of(Ti.Plain(t), z), Times(W.Tail(deep, l), z), Mn.Of(Ti.Flat(deep, t), z),
    (%{(+t2 = Lk.Linked.pages(l); +p = Ti.Plain(t2); Equal.trans(Nat, Nat.add(C.Slots.times(Lk.Funcs.slots(Lk.Pages.over(t2, Nil{}), Nil{}), z), 0n), C.Slots.times(Lk.Funcs.slots(Lk.Pages.over(t2, Nil{}), Nil{}), z), Mn.Of(p, z), K.add.zero(C.Slots.times(Lk.Funcs.slots(Lk.Pages.over(t2, Nil{}), Nil{}), z)), Equal.trans(Nat, C.Slots.times(Lk.Funcs.slots(Lk.Pages.over(t2, Nil{}), Nil{}), z), Mn.Of(Lk.Pages.over(t2, Nil{}), z), Mn.Of(p, z), funcs.times(Lk.Pages.over(t2, Nil{}), z), (%Equal.sym(R.Fns(), Lk.Pages.over(t2, Nil{}), Ti.Then(p, Nil{}), Ti.over(deep, W.Wide(l), 0n, P.Lay(W.End(l), W.W(l)), deep, t2, Nil{}, g)) : {Mn.Of(_, z) == Mn.Of(p, z) : Nat}; Equal.trans(Nat, Mn.Of(Ti.Then(p, Nil{}), z), Nat.add(Mn.Of(p, z), 0n), Mn.Of(p, z), Mn.then.of(p, Nil{}, z), K.add.zero(Mn.Of(p, z))))))) : {Times([Lk.Linked.over(l)], z) == Mn.Of(Ti.Plain(Lk.Linked.pages(l)), z) : Nat}} : {Nat.add(Times(W.Tail(deep, l), z), Mn.Of(Ti.Plain(t), z)) == Nat.add(Mn.Of(Ti.Flat(deep, t), z), _) : Nat};
     times.tree(deep, W.Wide(l), 0n, P.Lay(W.End(l), W.W(l)), deep, t, [Lk.Linked.over(l)], z, g)))

# The program
# -----------

def sum.not(-G: Type, a: Nat, +c: Nat, e: {c == 1n : Nat}, h: {Nat.add(a, c) == 0n : Nat}) -> G:
  match a:
    case 0n:
      K.ff(G, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 1n, 0n, Equal.trans(Nat, 1n, c, 0n, Equal.sym(Nat, c, 1n, e), h)))
    case 1n++p:
      K.ff(G, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 1n+Nat.add(p, c), 0n, h))

# each function of the parts is one of the homes
def all.known(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +ps: Kn.Homes(), +new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, e: {Lk.Linked.runtime(l) == rt : Ob.Obj}, h: St.Paged(deep, St.Homes.of(ps), l)) -> Kn.Parts.All(W.All(deep, l), f => Kn.Known(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, f)):
  (_, (good, (sound, _))) = h
  +qs = {Con{Nb.Part{Nt.Home.rt{}, rt}, ps} : Kn.Homes()}
  +t = {Kn.tree.all(deep, Lk.Linked.pages(l), U32.to_nat(Lk.Linked.width(l)), 0n, 0n, Lk.Linked.layout(l), deep, Lk.Linked.width(l), rt, ps, new, good, sound) : Kn.Tree.All(deep, Lk.Linked.pages(l), f => Kn.Known(qs, f))}
  (Kn.first.all(l, rt, ps, e), Kn.parts.all(deep, Lk.Linked.pages(l), 0, Lk.Linked.layout(l), [Lk.Linked.over(l)], f => Kn.Known(qs, f), t,
    (Kn.slots.all(Lk.Pages.over(Lk.Linked.pages(l), Nil{}), Nil{}, f => Kn.Known(qs, f), Kn.over.all(deep, Lk.Linked.pages(l), Nil{}, f => Kn.Known(qs, f), t, Unit{}), Unit{}), Unit{})))

# FACT: a function of the homes g is at its number
def there(+deep: Nat, +g: G.Reg(), +l: Lk.Linked, +dp: Hs.Deep(deep), h: St.Paged(deep, g, l), +w: W.Fits(deep, l), +qs: Kn.Homes(), k: Kn.Parts.All(W.All(deep, l), f => Kn.Known(qs, f)), +z: Lk.Func, +hz: Kn.Known(qs, z), n: Pg.Now(g, z)) ->
  There(St.Parts.where(W.All(deep, l), z), 0n, P.Total(W.All(deep, l)), Nb.Parts.slots(W.All(deep, l)), z):
  (_, (+good, (sound, whole))) = h
  +ps = W.All(deep, l)
  +once = {Mn.pages.once(deep, g, Lk.Linked.width(l), Lk.Linked.pages(l), z, dp, sound, whole, n) : {Mn.Of(Ti.Flat(deep, Lk.Linked.pages(l)), z) == 1n : Nat}}
  {\{Inl: \{Tuple: e => _ => sum.not(There(St.Parts.where(ps, z), 0n, P.Total(ps), Nb.Parts.slots(ps), z), C.Slots.times(Lk.Runtime.slots(Lk.Linked.runtime(l)), z), Times(W.Tail(deep, l), z), Equal.trans(Nat, Times(W.Tail(deep, l), z), Mn.Of(Ti.Flat(deep, Lk.Linked.pages(l)), z), 1n, tail.times(deep, l, z, good), once), e); \{}}; \{Inr: t2 => t2; \{}}} : @h2: Found(St.Parts.where(ps, z), Times(ps, z), 0n, P.Total(ps), Nb.Parts.slots(ps), z) -> There(St.Parts.where(ps, z), 0n, P.Total(ps), Nb.Parts.slots(ps), z)}(parts.at(ps, 0n, qs, z, hz, W.chain(deep, l, dp, good, w), k))
