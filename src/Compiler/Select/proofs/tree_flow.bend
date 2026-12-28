# selection: what Flow finds in an array
# ======================================
#
# A value is an array of one element, one of two halves, or neither, and then nothing is found
# in it. The array of a tree of elements has each of them.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/sums.bend as U
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_num.bend as An2
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ./sim_open.bend as So
import ./walk_val.bend as W
import ./tree_num.bend as Tn

# Kinds
# -----

# whether v is the constructor k with m fields
def Is(+v: Fl.Val, +k: List<&2, Word(8n)>, +m: Nat) -> Bool:
  Nt.Label.is(Sv.View.label(Fl.Val.view(v)), k) && Nat.is_eq(m, Sv.View.count(Fl.Val.view(v)))

def One(+v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, e => {v == W.Leaf(e) : Fl.Val})

def Two(+v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {v == W.Node(a, b) : Fl.Val}))

def ctor.eq(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +vs: Fl.Val, +us: Fl.Val, e: {k == j : List<&2, Word(8n)>}, f: {vs == us : Fl.Val}) -> {Fl.Val.ctor{k, vs} == Fl.Val.ctor{j, us} : Fl.Val}:
  Equal.trans(Fl.Val, Fl.Val.ctor{k, vs}, Fl.Val.ctor{j, vs}, Fl.Val.ctor{j, us}, Equal.cong(List<&2, Word(8n)>, Fl.Val, x => Fl.Val.ctor{x, vs}, k, j, e), Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.ctor{j, x}, vs, us, f))

def fields.good(+k: List<&2, Word(8n)>, +vs: Fl.Val, good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k, vs}, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), good)

def one.at(+k: List<&2, Word(8n)>, +vs: Fl.Val, +ek: {k == Sl.Name.leaf() : List<&2, Word(8n)>}, f: Hp.Ex(Fl.Val, u => {vs == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val})) -> One(Fl.Val.ctor{k, vs}):
  match f:
    case Tuple{+u, e}:
      (u, ctor.eq(k, Sl.Name.leaf(), vs, Fl.Val.con{u, Fl.Val.nil{}}, ek, e))

def two.at(+k: List<&2, Word(8n)>, +vs: Fl.Val, +ek: {k == Sl.Name.node() : List<&2, Word(8n)>}, f: Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, w => {vs == Fl.Val.con{u, Fl.Val.con{w, Fl.Val.nil{}}} : Fl.Val}))) -> Two(Fl.Val.ctor{k, vs}):
  match f:
    case Tuple{+u, Tuple{+w, e}}:
      (u, (w, ctor.eq(k, Sl.Name.node(), vs, Fl.Val.con{u, Fl.Val.con{w, Fl.Val.nil{}}}, ek, e)))

def count.eq(+m: Nat, +n: Nat, h: Ss.T(Nat.is_eq(m, n))) -> {n == m : Nat}:
  Equal.sym(Nat, m, n, K.eq.nat(m, n, h))

def one.ctor(+k: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k, vs}, Re.Place.value{})), +h: Ss.T(Is(Fl.Val.ctor{k, vs}, Sl.Name.leaf(), 1n))) -> One(Fl.Val.ctor{k, vs}):
  one.at(k, vs, Np.name.eq(k, Sl.Name.leaf(), K.and.l(Sd.Name.is_eq(k, Sl.Name.leaf()), Nat.is_eq(1n, Fl.Val.length(vs)), h)),
    So.one.field(vs, fields.good(k, vs, good), count.eq(1n, Fl.Val.length(vs), K.and.r(Sd.Name.is_eq(k, Sl.Name.leaf()), Nat.is_eq(1n, Fl.Val.length(vs)), h))))

def two.ctor(+k: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k, vs}, Re.Place.value{})), +h: Ss.T(Is(Fl.Val.ctor{k, vs}, Sl.Name.node(), 2n))) -> Two(Fl.Val.ctor{k, vs}):
  two.at(k, vs, Np.name.eq(k, Sl.Name.node(), K.and.l(Sd.Name.is_eq(k, Sl.Name.node()), Nat.is_eq(2n, Fl.Val.length(vs)), h)),
    So.two.fields(vs, fields.good(k, vs, good), count.eq(2n, Fl.Val.length(vs), K.and.r(Sd.Name.is_eq(k, Sl.Name.node()), Nat.is_eq(2n, Fl.Val.length(vs)), h))))

def one.of(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +h: Ss.T(Is(v, Sl.Name.leaf(), 1n))) -> One(v):
  match v:
    case Fl.Val.ctor{+k, +vs}:
      one.ctor(k, vs, good, h)
    case Fl.Val.lab{+k1}:
      K.ff(One(Fl.Val.lab{k1}), h)
    case Fl.Val.rfl{}:
      K.ff(One(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}:
      K.ff(One(Fl.Val.opq{}), h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(One(Fl.Val.tup{q1, a1, b1}), h)
    case Fl.Val.nat{0n}:
      K.ff(One(Fl.Val.nat{0n}), h)
    case Fl.Val.nat{1n+(+n1)}:
      K.ff(One(Fl.Val.nat{1n+n1}), h)
    case Fl.Val.u32{U32{+w1}}:
      K.ff(One(Fl.Val.u32{U32{w1}}), h)
    case Fl.Val.word{0n, +w1}:
      K.ff(One(Fl.Val.word{0n, w1}), h)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      K.ff(One(Fl.Val.word{1n+n1, WCon{c1, w1}}), h)
    case Fl.Val.odd{+k1}:
      K.ff(One(Fl.Val.odd{k1}), h)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(One(Fl.Val.fun{f1, vs1}), h)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(One(Fl.Val.exp{f1, vs1}), h)
    case Fl.Val.nil{}:
      K.ff(One(Fl.Val.nil{}), h)
    case Fl.Val.con{+a1, +b1}:
      K.ff(One(Fl.Val.con{a1, b1}), h)

def two.of(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +h: Ss.T(Is(v, Sl.Name.node(), 2n))) -> Two(v):
  match v:
    case Fl.Val.ctor{+k, +vs}:
      two.ctor(k, vs, good, h)
    case Fl.Val.lab{+k1}:
      K.ff(Two(Fl.Val.lab{k1}), h)
    case Fl.Val.rfl{}:
      K.ff(Two(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}:
      K.ff(Two(Fl.Val.opq{}), h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Two(Fl.Val.tup{q1, a1, b1}), h)
    case Fl.Val.nat{0n}:
      K.ff(Two(Fl.Val.nat{0n}), h)
    case Fl.Val.nat{1n+(+n1)}:
      K.ff(Two(Fl.Val.nat{1n+n1}), h)
    case Fl.Val.u32{U32{+w1}}:
      K.ff(Two(Fl.Val.u32{U32{w1}}), h)
    case Fl.Val.word{0n, +w1}:
      K.ff(Two(Fl.Val.word{0n, w1}), h)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      K.ff(Two(Fl.Val.word{1n+n1, WCon{c1, w1}}), h)
    case Fl.Val.odd{+k1}:
      K.ff(Two(Fl.Val.odd{k1}), h)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Two(Fl.Val.fun{f1, vs1}), h)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Two(Fl.Val.exp{f1, vs1}), h)
    case Fl.Val.nil{}:
      K.ff(Two(Fl.Val.nil{}), h)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Two(Fl.Val.con{a1, b1}), h)

# Nothing is found
# ----------------

def when.none(b: Bool) -> {Fl.Val.when(b, None{}) == None{} : Maybe<&2, Fl.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.none(b: Bool) -> {Fl.Pick.val(b, None{}, None{}) == None{} : Maybe<&2, Fl.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def and.true(b: Bool, h: {Bool.and(b, True{}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def leaf.none(b: Bool, h: {b == False{} : Bool}) -> {Fl.Depth.leaf(b) == None{} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      K.ft({Fl.Depth.leaf(True{}) == None{} : Maybe<&2, Nat>}, h)
    case False{}:
      {==}

def none.depth.two(r: Fl.Val, +k: List<&2, Word(8n)>, +e: Fl.Val, +e2: Fl.Val, no1: {Is(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.depth(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}) == None{} : Maybe<&2, Nat>}:
  match r:
    case Fl.Val.nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, and.true(Sd.Name.is_eq(k, Sl.Name.node()), no2)) : {Fl.Depth.node(_, Fl.Val.depth(e)) == None{} : Maybe<&2, Nat>}
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def none.depth.one(r: Fl.Val, +k: List<&2, Word(8n)>, +e: Fl.Val, no1: {Is(Fl.Val.ctor{k, Fl.Val.con{e, r}}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, Fl.Val.con{e, r}}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.depth(Fl.Val.ctor{k, Fl.Val.con{e, r}}) == None{} : Maybe<&2, Nat>}:
  match r:
    case Fl.Val.nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.leaf()), False{}, and.true(Sd.Name.is_eq(k, Sl.Name.leaf()), no1)) : {Fl.Depth.leaf(_) == None{} : Maybe<&2, Nat>}
      {==}
    case Fl.Val.con{+e2, +r2}:
      none.depth.two(r2, k, e, e2, no1, no2)
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}

def none.depth.ctor(vs: Fl.Val, +k: List<&2, Word(8n)>, no1: {Is(Fl.Val.ctor{k, vs}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, vs}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.depth(Fl.Val.ctor{k, vs}) == None{} : Maybe<&2, Nat>}:
  match vs:
    case Fl.Val.con{+e, +r}:
      none.depth.one(r, k, e, no1, no2)
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}

def none.depth(v: Fl.Val, no1: {Is(v, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(v, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.depth(v) == None{} : Maybe<&2, Nat>}:
  match v:
    case Fl.Val.ctor{+k, +vs}:
      none.depth.ctor(vs, k, no1, no2)
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def none.look.two(r: Fl.Val, +k: List<&2, Word(8n)>, +e: Fl.Val, +e2: Fl.Val, +n: Nat, +i: Nat, no1: {Is(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}, n, i) == None{} : Maybe<&2, Fl.Val>}:
  match r:
    case Fl.Val.nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, and.true(Sd.Name.is_eq(k, Sl.Name.node()), no2)) : {Fl.Val.when(_ && Fl.Half.is(n, Nt.Nat.half(n)), Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fl.Val.look(e, Nt.Nat.half(n), i), Fl.Val.look(e2, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n))))) == None{} : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def none.look.one(r: Fl.Val, +k: List<&2, Word(8n)>, +e: Fl.Val, +n: Nat, +i: Nat, no1: {Is(Fl.Val.ctor{k, Fl.Val.con{e, r}}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, Fl.Val.con{e, r}}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.look(Fl.Val.ctor{k, Fl.Val.con{e, r}}, n, i) == None{} : Maybe<&2, Fl.Val>}:
  match r:
    case Fl.Val.nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.leaf()), False{}, and.true(Sd.Name.is_eq(k, Sl.Name.leaf()), no1)) : {Fl.Val.when(_ && Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n) && Fl.Val.is_data(e), Some{e}) == None{} : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.con{+e2, +r2}:
      none.look.two(r2, k, e, e2, n, i, no1, no2)
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}

def none.look.ctor(vs: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +i: Nat, no1: {Is(Fl.Val.ctor{k, vs}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, vs}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.look(Fl.Val.ctor{k, vs}, n, i) == None{} : Maybe<&2, Fl.Val>}:
  match vs:
    case Fl.Val.con{+e, +r}:
      none.look.one(r, k, e, n, i, no1, no2)
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}

def none.look(v: Fl.Val, +n: Nat, +i: Nat, no1: {Is(v, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(v, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.look(v, n, i) == None{} : Maybe<&2, Fl.Val>}:
  match v:
    case Fl.Val.ctor{+k, +vs}:
      none.look.ctor(vs, k, n, i, no1, no2)
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def none.write.two(r: Fl.Val, +k: List<&2, Word(8n)>, +e: Fl.Val, +e2: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, no1: {Is(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{e, Fl.Val.con{e2, r}}}, n, i, x) == None{} : Maybe<&2, Fl.Val>}:
  match r:
    case Fl.Val.nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, and.true(Sd.Name.is_eq(k, Sl.Name.node()), no2)) : {Fl.Val.when(_ && Fl.Half.is(n, Nt.Nat.half(n)), Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, e2), Fl.Val.write(e, Nt.Nat.half(n), i, x)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(e, b1), Fl.Val.write(e2, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), x)))) == None{} : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def none.write.one(r: Fl.Val, +k: List<&2, Word(8n)>, +e: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, no1: {Is(Fl.Val.ctor{k, Fl.Val.con{e, r}}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, Fl.Val.con{e, r}}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.write(Fl.Val.ctor{k, Fl.Val.con{e, r}}, n, i, x) == None{} : Maybe<&2, Fl.Val>}:
  match r:
    case Fl.Val.nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.leaf()), False{}, and.true(Sd.Name.is_eq(k, Sl.Name.leaf()), no1)) : {Fl.Val.when(_ && Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n), Some{W.Leaf(x)}) == None{} : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.con{+e2, +r2}:
      none.write.two(r2, k, e, e2, n, i, x, no1, no2)
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}

def none.write.ctor(vs: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +i: Nat, +x: Fl.Val, no1: {Is(Fl.Val.ctor{k, vs}, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(Fl.Val.ctor{k, vs}, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.write(Fl.Val.ctor{k, vs}, n, i, x) == None{} : Maybe<&2, Fl.Val>}:
  match vs:
    case Fl.Val.con{+e, +r}:
      none.write.one(r, k, e, n, i, x, no1, no2)
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}

def none.write(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, no1: {Is(v, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(v, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.write(v, n, i, x) == None{} : Maybe<&2, Fl.Val>}:
  match v:
    case Fl.Val.ctor{+k, +vs}:
      none.write.ctor(vs, k, n, i, x, no1, no2)
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

