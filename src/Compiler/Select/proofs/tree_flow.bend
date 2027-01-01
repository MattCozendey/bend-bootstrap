# selection: what Flow finds in an array
# ======================================
#
# A value is an array of one element, one of two halves, or neither, and then nothing is found
# in it. The array of a tree of elements has each of them.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Vf
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ./sim_open.bend as So
import ./walk_val.bend as W
import ../../../Shared/proofs/nums.bend as Nu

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
  K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), good)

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
    case Fl.Val.ctor{+k, +vs}: one.ctor(k, vs, good, h)
    case Fl.Val.lab{+k1}: K.ff(One(Fl.Val.lab{k1}), h)
    case Fl.Val.rfl{}: K.ff(One(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}: K.ff(One(Fl.Val.opq{}), h)
    case Fl.Val.tup{+q1, +a1, +b1}: K.ff(One(Fl.Val.tup{q1, a1, b1}), h)
    case Fl.Val.nat{0n}: K.ff(One(Fl.Val.nat{0n}), h)
    case Fl.Val.nat{1n+(+n1)}: K.ff(One(Fl.Val.nat{1n+n1}), h)
    case Fl.Val.u32{U32{+w1}}: K.ff(One(Fl.Val.u32{U32{w1}}), h)
    case Fl.Val.word{0n, +w1}: K.ff(One(Fl.Val.word{0n, w1}), h)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}: K.ff(One(Fl.Val.word{1n+n1, WCon{c1, w1}}), h)
    case Fl.Val.odd{+k1}: K.ff(One(Fl.Val.odd{k1}), h)
    case Fl.Val.fun{+f1, +vs1}: K.ff(One(Fl.Val.fun{f1, vs1}), h)
    case Fl.Val.exp{+f1, +vs1}: K.ff(One(Fl.Val.exp{f1, vs1}), h)
    case Fl.Val.nil{}: K.ff(One(Fl.Val.nil{}), h)
    case Fl.Val.con{+a1, +b1}: K.ff(One(Fl.Val.con{a1, b1}), h)

def two.of(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +h: Ss.T(Is(v, Sl.Name.node(), 2n))) -> Two(v):
  match v:
    case Fl.Val.ctor{+k, +vs}: two.ctor(k, vs, good, h)
    case Fl.Val.lab{+k1}: K.ff(Two(Fl.Val.lab{k1}), h)
    case Fl.Val.rfl{}: K.ff(Two(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}: K.ff(Two(Fl.Val.opq{}), h)
    case Fl.Val.tup{+q1, +a1, +b1}: K.ff(Two(Fl.Val.tup{q1, a1, b1}), h)
    case Fl.Val.nat{0n}: K.ff(Two(Fl.Val.nat{0n}), h)
    case Fl.Val.nat{1n+(+n1)}: K.ff(Two(Fl.Val.nat{1n+n1}), h)
    case Fl.Val.u32{U32{+w1}}: K.ff(Two(Fl.Val.u32{U32{w1}}), h)
    case Fl.Val.word{0n, +w1}: K.ff(Two(Fl.Val.word{0n, w1}), h)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}: K.ff(Two(Fl.Val.word{1n+n1, WCon{c1, w1}}), h)
    case Fl.Val.odd{+k1}: K.ff(Two(Fl.Val.odd{k1}), h)
    case Fl.Val.fun{+f1, +vs1}: K.ff(Two(Fl.Val.fun{f1, vs1}), h)
    case Fl.Val.exp{+f1, +vs1}: K.ff(Two(Fl.Val.exp{f1, vs1}), h)
    case Fl.Val.nil{}: K.ff(Two(Fl.Val.nil{}), h)
    case Fl.Val.con{+a1, +b1}: K.ff(Two(Fl.Val.con{a1, b1}), h)

# Nothing is found
# ----------------

def when.none(b: Bool) -> {Fl.Val.when(b, None{}) == None{} : Maybe<&2, Fl.Val>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def pick.none(b: Bool) -> {Fl.Pick.val(b, None{}, None{}) == None{} : Maybe<&2, Fl.Val>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def and.true(b: Bool, h: {Bool.and(b, True{}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}: h
    case False{}: {==}

def none.tree(-R: Data, v: Fl.Val, -f: Fl.Val -> Maybe<&2, R>,
  e0: {Vf.val.sees(Maybe<&2, R>, Vf.val.mask_f(4n, Maybe<&2, R>, f, _ => None{})) == Vf.val.sees(Maybe<&2, R>, Vf.val.def_f(Maybe<&2, R>, _ => None{})) : Fl.Val -> Maybe<&2, R> -> Type},
  e1: @+k: List<&2, Word(8n)> -> {Vf.val.sees(Maybe<&2, R>, Vf.val.mask_f(12n, Maybe<&2, R>, u => f(Fl.Val.ctor{k, u}), _ => None{})) == Vf.val.sees(Maybe<&2, R>, Vf.val.def_f(Maybe<&2, R>, _ => None{})) : Fl.Val -> Maybe<&2, R> -> Type},
  e2: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> {Vf.val.sees(Maybe<&2, R>, Vf.val.mask_f2(11n, 12n, Maybe<&2, R>, u => f(Fl.Val.ctor{k, Fl.Val.con{a, u}}), _ => None{})) == Vf.val.sees(Maybe<&2, R>, Vf.val.def_f(Maybe<&2, R>, _ => None{})) : Fl.Val -> Maybe<&2, R> -> Type},
  e3: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> {Vf.val.sees(Maybe<&2, R>, Vf.val.mask_f(11n, Maybe<&2, R>, u => f(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}), _ => None{})) == Vf.val.sees(Maybe<&2, R>, Vf.val.def_f(Maybe<&2, R>, _ => None{})) : Fl.Val -> Maybe<&2, R> -> Type},
  h1: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> {Sd.Name.is_eq(k, Sl.Name.leaf()) == False{} : Bool} -> {f(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.nil{}}}) == None{} : Maybe<&2, R>},
  h2: @+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> {Sd.Name.is_eq(k, Sl.Name.node()) == False{} : Bool} -> {f(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}) == None{} : Maybe<&2, R>},
  no1: {Is(v, Sl.Name.leaf(), 1n) == False{} : Bool},
  no2: {Is(v, Sl.Name.node(), 2n) == False{} : Bool}) -> {f(v) == None{} : Maybe<&2, R>}:
  Vf.val.at.f(4n, Maybe<&2, R>, v, f, _ => None{},
    u => r => {Is(u, Sl.Name.leaf(), 1n) == False{} : Bool} -> {Is(u, Sl.Name.node(), 2n) == False{} : Bool} -> {r == None{} : Maybe<&2, R>},
    _ => _ => _ => {==}, e0,
    k => vs => n1 => n2 =>
      Vf.val.at.f(12n, Maybe<&2, R>, vs, u => f(Fl.Val.ctor{k, u}), _ => None{},
        u => r => {Is(Fl.Val.ctor{k, u}, Sl.Name.leaf(), 1n) == False{} : Bool} -> {Is(Fl.Val.ctor{k, u}, Sl.Name.node(), 2n) == False{} : Bool} -> {r == None{} : Maybe<&2, R>},
        _ => _ => _ => {==}, e1(k),
        a => r1 => m1 => m2 =>
          Vf.val.at.f2(11n, 12n, Maybe<&2, R>, r1, u => f(Fl.Val.ctor{k, Fl.Val.con{a, u}}), _ => None{},
            u => r => {Is(Fl.Val.ctor{k, Fl.Val.con{a, u}}, Sl.Name.leaf(), 1n) == False{} : Bool} -> {Is(Fl.Val.ctor{k, Fl.Val.con{a, u}}, Sl.Name.node(), 2n) == False{} : Bool} -> {r == None{} : Maybe<&2, R>},
            _ => _ => _ => {==}, e2(k, a),
            p1 => _ => h1(k, a, and.true(Sd.Name.is_eq(k, Sl.Name.leaf()), p1)),
            b => r2 => _ => q2 =>
              Vf.val.at.f(11n, Maybe<&2, R>, r2, u => f(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}), _ => None{},
                u => r => {Is(Fl.Val.ctor{k, Fl.Val.con{a, Fl.Val.con{b, u}}}, Sl.Name.node(), 2n) == False{} : Bool} -> {r == None{} : Maybe<&2, R>},
                _ => _ => {==}, e3(k, a, b),
                s2 => h2(k, a, b, and.true(Sd.Name.is_eq(k, Sl.Name.node()), s2)))(q2))(m1, m2))(n1, n2))(no1, no2)

def none.depth(v: Fl.Val, no1: {Is(v, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(v, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.depth(v) == None{} : Maybe<&2, Nat>}:
  none.tree(Nat, v, Fl.Val.depth, {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==},
    k => a => hk => (%Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.leaf()), False{}, hk) : {Fl.Depth.leaf(_) == None{} : Maybe<&2, Nat>}; {==}),
    k => a => b => hk => (%Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, hk) : {Fl.Depth.node(_, Fl.Val.depth(a)) == None{} : Maybe<&2, Nat>}; {==}),
    no1, no2)

def none.look(v: Fl.Val, +n: Nat, +i: Nat, no1: {Is(v, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(v, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.look(v, n, i) == None{} : Maybe<&2, Fl.Val>}:
  none.tree(Fl.Val, v, u => Fl.Val.look(u, n, i), {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==},
    k => e => hk => (%Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.leaf()), False{}, hk) : {Fl.Val.when(_ && Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n) && Fl.Val.is_data(e), Some{e}) == None{} : Maybe<&2, Fl.Val>}; {==}),
    k => e => e2 => hk => (%Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, hk) : {Fl.Val.when(_ && Fl.Half.is(n, Nt.Nat.half(n)), Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fl.Val.look(e, Nt.Nat.half(n), i), Fl.Val.look(e2, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n))))) == None{} : Maybe<&2, Fl.Val>}; {==}),
    no1, no2)

def none.write(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, no1: {Is(v, Sl.Name.leaf(), 1n) == False{} : Bool}, no2: {Is(v, Sl.Name.node(), 2n) == False{} : Bool}) -> {Fl.Val.write(v, n, i, x) == None{} : Maybe<&2, Fl.Val>}:
  none.tree(Fl.Val, v, u => Fl.Val.write(u, n, i, x), {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==},
    k => e => hk => (%Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.leaf()), False{}, hk) : {Fl.Val.when(_ && Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n), Some{W.Leaf(x)}) == None{} : Maybe<&2, Fl.Val>}; {==}),
    k => e => e2 => hk => (%Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, hk) : {Fl.Val.when(_ && Fl.Half.is(n, Nt.Nat.half(n)), Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, e2), Fl.Val.write(e, Nt.Nat.half(n), i, x)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(e, b1), Fl.Val.write(e2, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), x)))) == None{} : Maybe<&2, Fl.Val>}; {==}),
    no1, no2)
