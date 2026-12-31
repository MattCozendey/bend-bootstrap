# roles: the values that a constructor of a block takes
# =====================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ./block_items.bend as I
import ./read_good.bend as Gd
import ./read_words.bend as Rw
import ./read_state.bend as St
import ./read_ctor.bend as Ct
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Ls

# The values that a constructor takes
# -----------------------------------

# n values of the l on the stack are taken: their words are the n ones after those that stay
def Taken(+n: Nat, +l: Nat, t: Maybe<&2, B.Took>, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +s: Nat) -> Data:
  match t:
    case Some{B.Took{+vs, _, +s0}}: Gc.And({l == Nat.add(n, St.Len(s0)) : Nat}, Gc.And(St.Stk(s0, m, new, old, s), Gc.And({Fl.Val.length(vs) == n : Nat}, Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(n, m, Nat.add(St.Len(s0), s))))))
    case None{}: Unit

def stk.top(+x: Fl.Val, +rest: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +s: Nat, h: St.Stk(Con{B.Item.val{x}, rest}, m, new, old, s)) -> Gc.And(Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, Nat.add(St.Len(rest), s))), St.Stk(rest, m, new, old, s)):
  h

# nothing is a value of its own
def hole.holds(+m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +w: Nt.Wd, e: {w == Nt.Wd.opq{} : Nt.Wd}) -> Ah.Holds(Re.Tree.of(Fl.Val.opq{}), m, new, old, w):
  %Equal.sym(Nt.Wd, w, Nt.Wd.opq{}, e) : Ah.Holds(Re.Tree.of(Fl.Val.opq{}), m, new, old, _)
  Inl{({==}, {==})}

def take.hold(n: Nat, st: B.Stack(), hl: Bool, +k: Nat, +vs: Fl.Val, +hs: List<&2, Nat>, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +s: Nat, h: St.Stk(st, m, new, old, s), +el: {Fl.Val.length(vs) == k : Nat}, +hall: Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(k, m, Nat.add(St.Len(st), s)))) -> Taken(Nat.add(n, k), Nat.add(k, St.Len(st)), B.Stack.take(n, st, hl, vs, hs), m, new, old, s):
  match n st hl h hall:
    case 0n Nil{} _ h1 ha: ({==}, (h1, (el, ha)))
    case 0n Con{_, _} _ h1 ha: ({==}, (h1, (el, ha)))
    case 1n+_ Nil{} _ _ _: Unit{}
    case 1n+(+d) Con{B.Item.val{+v}, +rest} +l Tuple{+hv, +hr} ha:
      +ih = {take.hold(d, rest, l, 1n+k, Fl.Val.con{v, vs}, hs, m, new, old, s, hr, Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(vs), k, el), (hv, ha)) : Taken(Nat.add(d, 1n+k), 1n+Nat.add(k, St.Len(rest)), B.Stack.take(d, rest, l, Fl.Val.con{v, vs}, hs), m, new, old, s)}
      %Equal.sym(Nat, Nat.add(k, 1n+St.Len(rest)), 1n+Nat.add(k, St.Len(rest)), K.add.succ(k, St.Len(rest))) : Taken(1n+Nat.add(d, k), _, B.Stack.take(d, rest, l, Fl.Val.con{v, vs}, hs), m, new, old, s)
      %K.add.succ(d, k) : Taken(_, 1n+Nat.add(k, St.Len(rest)), B.Stack.take(d, rest, l, Fl.Val.con{v, vs}, hs), m, new, old, s)
      ih
    case 1n+(+d) Con{B.Item.hole{}, +rest} True{} Tuple{+hv, +hr} ha:
      +ih = {take.hold(d, rest, True{}, 1n+k, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+d, hs}, m, new, old, s, hr, Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(vs), k, el), (hole.holds(m, new, old, Nt.Mem.get(m, Nat.add(St.Len(rest), s)), hv), ha)) : Taken(Nat.add(d, 1n+k), 1n+Nat.add(k, St.Len(rest)), B.Stack.take(d, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+d, hs}), m, new, old, s)}
      %Equal.sym(Nat, Nat.add(k, 1n+St.Len(rest)), 1n+Nat.add(k, St.Len(rest)), K.add.succ(k, St.Len(rest))) : Taken(1n+Nat.add(d, k), _, B.Stack.take(d, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+d, hs}), m, new, old, s)
      %K.add.succ(d, k) : Taken(_, 1n+Nat.add(k, St.Len(rest)), B.Stack.take(d, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+d, hs}), m, new, old, s)
      ih
    case 1n+_ Con{B.Item.hole{}, _} False{} _ _: Unit{}
    case 1n+_ Con{B.Item.call{_}, _} _ Tuple{h1, _} _: Empty.absurd(Unit, h1)

# FACT: the values that are taken
def take(+n: Nat, +st: B.Stack(), +hl: Bool, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +s: Nat, h: St.Stk(st, m, new, old, s)) -> Taken(n, St.Len(st), B.Stack.take(n, st, hl, Fl.Val.nil{}, Nil{}), m, new, old, s):
  %K.add.zero(n) : Taken(_, St.Len(st), B.Stack.take(n, st, hl, Fl.Val.nil{}, Nil{}), m, new, old, s)
  take.hold(n, st, hl, 0n, Fl.Val.nil{}, Nil{}, m, new, old, s, h, {==}, Unit{})

# Their words
# -----------

def Facts(+vs: Fl.Val, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.And({Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}, Ct.Tests(ws))

def shares(+z: Gc.Tree, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +w: Nt.Wd, h: Rw.Shared(z, m, new, old, w)) -> Rw.Shares(w):
  (x, _) = h
  x

def facts.con(+a: Fl.Val, +b: Fl.Val, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, +ed: {Nt.Wd.is_data(w) == Fl.Val.is_data(a) : Bool}, +t: Ct.Tested(w), h: Facts(b, ws)) -> Facts(Fl.Val.con{a, b}, Con{w, ws}):
  (+e, ts) = h
  ((%Equal.sym(Bool, Nt.Wd.is_data(w), Fl.Val.is_data(a), ed) : {_ && Nt.Wd.all_data(ws) == Fl.Val.is_data(a) && Fl.Val.is_data.go(b, True{}) : Bool};
    %Equal.sym(Bool, Nt.Wd.all_data(ws), Fl.Val.is_data.go(b, True{}), e) : {Fl.Val.is_data(a) && _ == Fl.Val.is_data(a) && Fl.Val.is_data.go(b, True{}) : Bool}; {==}), (t, ts))

# FACT: they say whether they are data, and the machine can ask it
def facts(vs: Fl.Val, n: Nat, +a: Nat, +y: Rt.Layout, +fit: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +m: I.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: St.Spots(), +old: St.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +good: {Gd.Fields(vs) == True{} : Bool}, e: {Fl.Val.length(vs) == n : Nat}, h: Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(n, m, a))) -> Facts(vs, Hp.Mem.words(n, m, a)):
  match vs n good e h:
    case Fl.Val.nil{} 0n _ _ _: ({==}, Unit{})
    case Fl.Val.nil{} 1n+(+d) _ e1 _: K.zero.succ(Facts(Fl.Val.nil{}, Hp.Mem.words(1n+d, m, a)), d, e1)
    case Fl.Val.con{+x, +rest} 0n _ e1 _: K.zero.succ(Facts(Fl.Val.con{x, rest}, Nil{}), Fl.Val.length(rest), Equal.sym(Nat, 1n+Fl.Val.length(rest), 0n, e1))
    case Fl.Val.con{+x, +rest} 1n+(+d) +g1 e1 Tuple{+hx, +hr}:
      +w = Nt.Mem.get(m, a)
      +tg = {K.and.l(Fl.Val.is_term(x) && Gd.Good(x), Gd.Fields(rest), g1) : {Fl.Val.is_term(x) && Gd.Good(x) == True{} : Bool}}
      +gx = K.and.r(Fl.Val.is_term(x), Gd.Good(x), tg)
      facts.con(x, rest, w, Hp.Mem.words(d, m, 1n+a), Rw.data(x, m, new, old, w, K.and.l(Fl.Val.is_term(x), Gd.Good(x), tg), gx, hx),
        Ct.tested(w, shares(Re.Tree.of(x), m, new, old, w, Rw.share(x, y, fit, l, max, m, r, g, new, old, live, w, gx, hx))),
        facts(rest, d, 1n+a, y, fit, l, max, m, r, g, new, old, live, K.and.r(Fl.Val.is_term(x) && Gd.Good(x), Gd.Fields(rest), g1), K.succ.inj(Fl.Val.length(rest), d, e1), hr))
    case Fl.Val.lab{+k8} +nn e _ _: K.ff(Facts(Fl.Val.lab{k8}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.rfl{} +nn e _ _: K.ff(Facts(Fl.Val.rfl{}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.opq{} +nn e _ _: K.ff(Facts(Fl.Val.opq{}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.tup{+q8, +x8, +y8} +nn e _ _: K.ff(Facts(Fl.Val.tup{q8, x8, y8}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.ctor{+k8, +ws8} +nn e _ _: K.ff(Facts(Fl.Val.ctor{k8, ws8}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.nat{+n8} +nn e _ _: K.ff(Facts(Fl.Val.nat{n8}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.u32{+u8} +nn e _ _: K.ff(Facts(Fl.Val.u32{u8}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.word{+n8, +w8} +nn e _ _: K.ff(Facts(Fl.Val.word{n8, w8}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.odd{+k8} +nn e _ _: K.ff(Facts(Fl.Val.odd{k8}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.fun{+f8, +ws8} +nn e _ _: K.ff(Facts(Fl.Val.fun{f8, ws8}, Hp.Mem.words(nn, m, a)), e)
    case Fl.Val.exp{+f8, +ws8} +nn e _ _: K.ff(Facts(Fl.Val.exp{f8, ws8}, Hp.Mem.words(nn, m, a)), e)

# The flag that the loop counts
# -----------------------------

def no.if(b: Bool, +rest: List<&2, Nt.Wd>, +h: {Ct.Is.one(Ct.Flags(rest, 0n)) == False{} : Bool}) -> {Ct.Is.one(Ct.Flags(rest, Bool.pick(Nat, b, 0n, 0n))) == False{} : Bool}:
  match b:
    case True{}: h
    case False{}: h

def flags.no(ws: List<&2, Nt.Wd>) -> {Ct.Is.one(Ct.Flags(ws, 0n)) == False{} : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{+w, +rest}: no.if(Nt.Wd.is_data(w), rest, flags.no(rest))

def yes.if(b: Bool, +rest: List<&2, Nt.Wd>, +h: {Ct.Is.one(Ct.Flags(rest, 1n)) == Nt.Wd.all_data(rest) : Bool}) -> {Ct.Is.one(Ct.Flags(rest, Bool.pick(Nat, b, 1n, 0n))) == b && Nt.Wd.all_data(rest) : Bool}:
  match b:
    case True{}: h
    case False{}: flags.no(rest)

# FACT: it says whether they are all data
def flags(ws: List<&2, Nt.Wd>) -> {Ct.Is.one(Ct.Flags(ws, 1n)) == Nt.Wd.all_data(ws) : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{+w, +rest}: yes.if(Nt.Wd.is_data(w), rest, flags(rest))

# The cell
# --------

def shape.of(+j: List<&2, Word(8n)>, +f: Nat, +n: Nat, +few: Gc.Le(1n+f, 15n), e: {n == 1n+f : Nat}) -> Gc.And({1n+f == n : Nat}, Gc.And(Gc.Le(1n, n), Gc.Le(n, 15n))):
  %Equal.sym(Nat, n, 1n+f, e) : Gc.And({1n+f == _ : Nat}, Gc.And(Gc.Le(1n, _), Gc.Le(_, 15n)))
  ({==}, (K.le.of_zero(f), few))

def shape(+j: List<&2, Word(8n)>, +f: Nat, +few: Gc.Le(1n+f, 15n), +m: I.Mem(), +a: Nat) -> Hp.Cell.shape(Nt.Cell.ctor{j, 1n+f}, Hp.Mem.words(1n+f, m, a)):
  shape.of(j, f, M.len(Hp.Mem.words(1n+f, m, a)), few, Ls.len.words(1n+f, m, a))

def tree.of(+n: Nat, +j: List<&2, Word(8n)>, +vs: Fl.Val, +f: Nat, e: {n == 1n+f : Nat}, +d: Bool, +ed: {d == Fl.Val.is_data.go(vs, True{}) : Bool}) -> {Gc.Tree.cell{Nt.Cell.ctor{j, 1n+f}, d, Re.Val.tree(vs, True{})} == Re.Ctor.tree(n, j, Fl.Val.is_data.go(vs, True{}), Re.Val.tree(vs, True{})) : Gc.Tree}:
  %Equal.sym(Nat, n, 1n+f, e) : {Gc.Tree.cell{Nt.Cell.ctor{j, 1n+f}, d, Re.Val.tree(vs, True{})} == Re.Ctor.tree(_, j, Fl.Val.is_data.go(vs, True{}), Re.Val.tree(vs, True{})) : Gc.Tree}
  %ed : {Gc.Tree.cell{Nt.Cell.ctor{j, 1n+f}, d, Re.Val.tree(vs, True{})} == Gc.Tree.cell{Nt.Cell.ctor{j, 1n+f}, _, Re.Val.tree(vs, True{})} : Gc.Tree}
  {==}

# FACT: the tree of the constructor j of vs
def tree(+j: List<&2, Word(8n)>, +vs: Fl.Val, +f: Nat, +e: {Fl.Val.length(vs) == 1n+f : Nat}, +d: Bool, +ed: {d == Fl.Val.is_data.go(vs, True{}) : Bool}) -> {Gc.Tree.cell{Nt.Cell.ctor{j, 1n+f}, d, Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{j, vs}) : Gc.Tree}:
  tree.of(Fl.Val.length(vs), j, vs, f, e, d, ed)
