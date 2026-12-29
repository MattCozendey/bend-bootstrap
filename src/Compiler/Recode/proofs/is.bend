# recode: when d is the instruction, it has these parts
# =====================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./eq.bend as Q

def Pick(hit: Bool, -b: Bool, -G: Type) -> Type:
  match hit:
    case True{}:
      @+t: Q.T(b) -> G
    case False{}:
      {b == False{} : Bool}

def pick(hit: Bool, -b: Bool, -G: Type, h: Q.T(b), a: Pick(hit, b, G)) -> G:
  match hit:
    case True{}:
      a(h)
    case False{}:
      K.ff(G, (%a : Q.T(_); h))

def by(idx0: Nat, d0: Fl.Code, -pr: Fl.Code -> Bool, -G: Fl.Code -> Type, h: Q.T(pr(d0)),
  a0: @+v0: Fl.Op -> @+v1: Fl.Code -> Pick(Nat.is_eq(idx0, 0n), pr(Fl.Code.op{v0, v1}), G(Fl.Code.op{v0, v1})),
  a1: @+v0: Nt.Fn -> @+v1: List<&2, Fl.Atom> -> @+v2: Fl.Code -> Pick(Nat.is_eq(idx0, 1n), pr(Fl.Code.push{v0, v1, v2}), G(Fl.Code.push{v0, v1, v2})),
  a2: @+v0: Fl.Atom -> @+v1: Fl.Code -> Pick(Nat.is_eq(idx0, 2n), pr(Fl.Code.open{v0, v1}), G(Fl.Code.open{v0, v1})),
  a3: @+v0: Bool -> @+v1: Fl.Atom -> @+v2: Fl.Code -> Pick(Nat.is_eq(idx0, 3n), pr(Fl.Code.split{v0, v1, v2}), G(Fl.Code.split{v0, v1, v2})),
  a4: @+v0: Fl.Atom -> @+v1: Fl.Code -> Pick(Nat.is_eq(idx0, 4n), pr(Fl.Code.unpair{v0, v1}), G(Fl.Code.unpair{v0, v1})),
  a5: @+v0: Bool -> @+v1: Fl.Atom -> @+v2: Fl.Code -> Pick(Nat.is_eq(idx0, 5n), pr(Fl.Code.pair{v0, v1, v2}), G(Fl.Code.pair{v0, v1, v2})),
  a6: @+v0: Fl.Atom -> @+v1: Fl.Code -> Pick(Nat.is_eq(idx0, 6n), pr(Fl.Code.data{v0, v1}), G(Fl.Code.data{v0, v1})),
  a7: @+v0: Fl.Atom -> @+v1: Fl.Code -> Pick(Nat.is_eq(idx0, 7n), pr(Fl.Code.rfl{v0, v1}), G(Fl.Code.rfl{v0, v1})),
  a8: @+v0: Fl.Atom -> @+v1: List<&2, Word(8n)> -> @+v2: Fl.Code -> @+v3: Fl.Code -> Pick(Nat.is_eq(idx0, 8n), pr(Fl.Code.mat{v0, v1, v2, v3}), G(Fl.Code.mat{v0, v1, v2, v3})),
  a9: @+v0: Fl.Atom -> @+v1: Fl.Code -> Pick(Nat.is_eq(idx0, 9n), pr(Fl.Code.norm{v0, v1}), G(Fl.Code.norm{v0, v1})),
  a10: @+v0: Fl.Atom -> @+v1: List<&2, Word(8n)> -> @+v2: Nat -> @+v3: Fl.Code -> @+v4: Fl.Code -> @+v5: Fl.Code -> Pick(Nat.is_eq(idx0, 10n), pr(Fl.Code.arm{v0, v1, v2, v3, v4, v5}), G(Fl.Code.arm{v0, v1, v2, v3, v4, v5})),
  a11: @+v0: Fl.Atom -> @+v1: Fl.Code -> @+v2: Fl.Code -> Pick(Nat.is_eq(idx0, 11n), pr(Fl.Code.more{v0, v1, v2}), G(Fl.Code.more{v0, v1, v2})),
  a12: @+v0: Nt.Num -> @+v1: Fl.Atom -> @+v2: Fl.Code -> @+v3: Fl.Code -> Pick(Nat.is_eq(idx0, 12n), pr(Fl.Code.num{v0, v1, v2, v3}), G(Fl.Code.num{v0, v1, v2, v3})),
  a13: @+v0: Nt.Rel -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> @+v3: Fl.Code -> @+v4: Fl.Code -> Pick(Nat.is_eq(idx0, 13n), pr(Fl.Code.test{v0, v1, v2, v3, v4}), G(Fl.Code.test{v0, v1, v2, v3, v4})),
  a14: @+v0: Fl.Atom -> @+v1: Fl.Code -> @+v2: Fl.Code -> Pick(Nat.is_eq(idx0, 14n), pr(Fl.Code.len{v0, v1, v2}), G(Fl.Code.len{v0, v1, v2})),
  a15: @+v0: Fl.Atom -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> @+v3: Fl.Code -> @+v4: Fl.Code -> Pick(Nat.is_eq(idx0, 15n), pr(Fl.Code.at{v0, v1, v2, v3, v4}), G(Fl.Code.at{v0, v1, v2, v3, v4})),
  a16: @+v0: Fl.Atom -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> @+v3: Fl.Atom -> @+v4: Fl.Code -> @+v5: Fl.Code -> Pick(Nat.is_eq(idx0, 16n), pr(Fl.Code.put{v0, v1, v2, v3, v4, v5}), G(Fl.Code.put{v0, v1, v2, v3, v4, v5})),
  a17: @+v0: Fl.Atom -> Pick(Nat.is_eq(idx0, 17n), pr(Fl.Code.ret{v0}), G(Fl.Code.ret{v0})),
  a18: @+v0: Fl.Atom -> Pick(Nat.is_eq(idx0, 18n), pr(Fl.Code.eval{v0}), G(Fl.Code.eval{v0})),
  a19: @+v0: Bool -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> Pick(Nat.is_eq(idx0, 19n), pr(Fl.Code.app{v0, v1, v2}), G(Fl.Code.app{v0, v1, v2})),
  a20: @+v0: Bool -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> Pick(Nat.is_eq(idx0, 20n), pr(Fl.Code.apply{v0, v1, v2}), G(Fl.Code.apply{v0, v1, v2})),
  a21: @+v0: Nt.Fn -> @+v1: List<&2, Fl.Atom> -> Pick(Nat.is_eq(idx0, 21n), pr(Fl.Code.jump{v0, v1}), G(Fl.Code.jump{v0, v1})),
  a22: @+v0: Fl.Atom -> @+v1: Fl.Atom -> Pick(Nat.is_eq(idx0, 22n), pr(Fl.Code.min{v0, v1}), G(Fl.Code.min{v0, v1})),
  a23: Pick(Nat.is_eq(idx0, 23n), pr(Fl.Code.stuck{}), G(Fl.Code.stuck{}))) -> G(d0):
  match d0:
    case Fl.Code.op{+v0, +v1}:
      pick(Nat.is_eq(idx0, 0n), pr(Fl.Code.op{v0, v1}), G(Fl.Code.op{v0, v1}), h, a0(v0, v1))
    case Fl.Code.push{+v0, +v1, +v2}:
      pick(Nat.is_eq(idx0, 1n), pr(Fl.Code.push{v0, v1, v2}), G(Fl.Code.push{v0, v1, v2}), h, a1(v0, v1, v2))
    case Fl.Code.open{+v0, +v1}:
      pick(Nat.is_eq(idx0, 2n), pr(Fl.Code.open{v0, v1}), G(Fl.Code.open{v0, v1}), h, a2(v0, v1))
    case Fl.Code.split{+v0, +v1, +v2}:
      pick(Nat.is_eq(idx0, 3n), pr(Fl.Code.split{v0, v1, v2}), G(Fl.Code.split{v0, v1, v2}), h, a3(v0, v1, v2))
    case Fl.Code.unpair{+v0, +v1}:
      pick(Nat.is_eq(idx0, 4n), pr(Fl.Code.unpair{v0, v1}), G(Fl.Code.unpair{v0, v1}), h, a4(v0, v1))
    case Fl.Code.pair{+v0, +v1, +v2}:
      pick(Nat.is_eq(idx0, 5n), pr(Fl.Code.pair{v0, v1, v2}), G(Fl.Code.pair{v0, v1, v2}), h, a5(v0, v1, v2))
    case Fl.Code.data{+v0, +v1}:
      pick(Nat.is_eq(idx0, 6n), pr(Fl.Code.data{v0, v1}), G(Fl.Code.data{v0, v1}), h, a6(v0, v1))
    case Fl.Code.rfl{+v0, +v1}:
      pick(Nat.is_eq(idx0, 7n), pr(Fl.Code.rfl{v0, v1}), G(Fl.Code.rfl{v0, v1}), h, a7(v0, v1))
    case Fl.Code.mat{+v0, +v1, +v2, +v3}:
      pick(Nat.is_eq(idx0, 8n), pr(Fl.Code.mat{v0, v1, v2, v3}), G(Fl.Code.mat{v0, v1, v2, v3}), h, a8(v0, v1, v2, v3))
    case Fl.Code.norm{+v0, +v1}:
      pick(Nat.is_eq(idx0, 9n), pr(Fl.Code.norm{v0, v1}), G(Fl.Code.norm{v0, v1}), h, a9(v0, v1))
    case Fl.Code.arm{+v0, +v1, +v2, +v3, +v4, +v5}:
      pick(Nat.is_eq(idx0, 10n), pr(Fl.Code.arm{v0, v1, v2, v3, v4, v5}), G(Fl.Code.arm{v0, v1, v2, v3, v4, v5}), h, a10(v0, v1, v2, v3, v4, v5))
    case Fl.Code.more{+v0, +v1, +v2}:
      pick(Nat.is_eq(idx0, 11n), pr(Fl.Code.more{v0, v1, v2}), G(Fl.Code.more{v0, v1, v2}), h, a11(v0, v1, v2))
    case Fl.Code.num{+v0, +v1, +v2, +v3}:
      pick(Nat.is_eq(idx0, 12n), pr(Fl.Code.num{v0, v1, v2, v3}), G(Fl.Code.num{v0, v1, v2, v3}), h, a12(v0, v1, v2, v3))
    case Fl.Code.test{+v0, +v1, +v2, +v3, +v4}:
      pick(Nat.is_eq(idx0, 13n), pr(Fl.Code.test{v0, v1, v2, v3, v4}), G(Fl.Code.test{v0, v1, v2, v3, v4}), h, a13(v0, v1, v2, v3, v4))
    case Fl.Code.len{+v0, +v1, +v2}:
      pick(Nat.is_eq(idx0, 14n), pr(Fl.Code.len{v0, v1, v2}), G(Fl.Code.len{v0, v1, v2}), h, a14(v0, v1, v2))
    case Fl.Code.at{+v0, +v1, +v2, +v3, +v4}:
      pick(Nat.is_eq(idx0, 15n), pr(Fl.Code.at{v0, v1, v2, v3, v4}), G(Fl.Code.at{v0, v1, v2, v3, v4}), h, a15(v0, v1, v2, v3, v4))
    case Fl.Code.put{+v0, +v1, +v2, +v3, +v4, +v5}:
      pick(Nat.is_eq(idx0, 16n), pr(Fl.Code.put{v0, v1, v2, v3, v4, v5}), G(Fl.Code.put{v0, v1, v2, v3, v4, v5}), h, a16(v0, v1, v2, v3, v4, v5))
    case Fl.Code.ret{+v0}:
      pick(Nat.is_eq(idx0, 17n), pr(Fl.Code.ret{v0}), G(Fl.Code.ret{v0}), h, a17(v0))
    case Fl.Code.eval{+v0}:
      pick(Nat.is_eq(idx0, 18n), pr(Fl.Code.eval{v0}), G(Fl.Code.eval{v0}), h, a18(v0))
    case Fl.Code.app{+v0, +v1, +v2}:
      pick(Nat.is_eq(idx0, 19n), pr(Fl.Code.app{v0, v1, v2}), G(Fl.Code.app{v0, v1, v2}), h, a19(v0, v1, v2))
    case Fl.Code.apply{+v0, +v1, +v2}:
      pick(Nat.is_eq(idx0, 20n), pr(Fl.Code.apply{v0, v1, v2}), G(Fl.Code.apply{v0, v1, v2}), h, a20(v0, v1, v2))
    case Fl.Code.jump{+v0, +v1}:
      pick(Nat.is_eq(idx0, 21n), pr(Fl.Code.jump{v0, v1}), G(Fl.Code.jump{v0, v1}), h, a21(v0, v1))
    case Fl.Code.min{+v0, +v1}:
      pick(Nat.is_eq(idx0, 22n), pr(Fl.Code.min{v0, v1}), G(Fl.Code.min{v0, v1}), h, a22(v0, v1))
    case Fl.Code.stuck{}:
      pick(Nat.is_eq(idx0, 23n), pr(Fl.Code.stuck{}), G(Fl.Code.stuck{}), h, a23)

def PickM(hit: Bool, -A: Data, -m: Maybe<&2, A>, -w: A, -G: Type) -> Type:
  match hit:
    case True{}:
      @h: {m == Some{w} : Maybe<&2, A>} -> G
    case False{}:
      {m == None{} : Maybe<&2, A>}

def pick.m(hit: Bool, -A: Data, -m: Maybe<&2, A>, -w: A, -G: Type, h: {m == Some{w} : Maybe<&2, A>}, a: PickM(hit, A, m, w, G)) -> G:
  match hit:
    case True{}:
      a(h)
    case False{}:
      K.none.some(A, G, w, (%a : {_ == Some{w} : Maybe<&2, A>}; h))

def by.m(idx0: Nat, idx1: Nat, -A: Data, d0: Fl.Code, -pr: Fl.Code -> Maybe<&2, A>, -w: A, -G: Fl.Code -> Type, h: {pr(d0) == Some{w} : Maybe<&2, A>},
  a0: @+v0: Fl.Op -> @+v1: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 0n), Nat.is_eq(idx1, 0n)), A, pr(Fl.Code.op{v0, v1}), w, G(Fl.Code.op{v0, v1})),
  a1: @+v0: Nt.Fn -> @+v1: List<&2, Fl.Atom> -> @+v2: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 1n), Nat.is_eq(idx1, 1n)), A, pr(Fl.Code.push{v0, v1, v2}), w, G(Fl.Code.push{v0, v1, v2})),
  a2: @+v0: Fl.Atom -> @+v1: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 2n), Nat.is_eq(idx1, 2n)), A, pr(Fl.Code.open{v0, v1}), w, G(Fl.Code.open{v0, v1})),
  a3: @+v0: Bool -> @+v1: Fl.Atom -> @+v2: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 3n), Nat.is_eq(idx1, 3n)), A, pr(Fl.Code.split{v0, v1, v2}), w, G(Fl.Code.split{v0, v1, v2})),
  a4: @+v0: Fl.Atom -> @+v1: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 4n), Nat.is_eq(idx1, 4n)), A, pr(Fl.Code.unpair{v0, v1}), w, G(Fl.Code.unpair{v0, v1})),
  a5: @+v0: Bool -> @+v1: Fl.Atom -> @+v2: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 5n), Nat.is_eq(idx1, 5n)), A, pr(Fl.Code.pair{v0, v1, v2}), w, G(Fl.Code.pair{v0, v1, v2})),
  a6: @+v0: Fl.Atom -> @+v1: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 6n), Nat.is_eq(idx1, 6n)), A, pr(Fl.Code.data{v0, v1}), w, G(Fl.Code.data{v0, v1})),
  a7: @+v0: Fl.Atom -> @+v1: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 7n), Nat.is_eq(idx1, 7n)), A, pr(Fl.Code.rfl{v0, v1}), w, G(Fl.Code.rfl{v0, v1})),
  a8: @+v0: Fl.Atom -> @+v1: List<&2, Word(8n)> -> @+v2: Fl.Code -> @+v3: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 8n), Nat.is_eq(idx1, 8n)), A, pr(Fl.Code.mat{v0, v1, v2, v3}), w, G(Fl.Code.mat{v0, v1, v2, v3})),
  a9: @+v0: Fl.Atom -> @+v1: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 9n), Nat.is_eq(idx1, 9n)), A, pr(Fl.Code.norm{v0, v1}), w, G(Fl.Code.norm{v0, v1})),
  a10: @+v0: Fl.Atom -> @+v1: List<&2, Word(8n)> -> @+v2: Nat -> @+v3: Fl.Code -> @+v4: Fl.Code -> @+v5: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 10n), Nat.is_eq(idx1, 10n)), A, pr(Fl.Code.arm{v0, v1, v2, v3, v4, v5}), w, G(Fl.Code.arm{v0, v1, v2, v3, v4, v5})),
  a11: @+v0: Fl.Atom -> @+v1: Fl.Code -> @+v2: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 11n), Nat.is_eq(idx1, 11n)), A, pr(Fl.Code.more{v0, v1, v2}), w, G(Fl.Code.more{v0, v1, v2})),
  a12: @+v0: Nt.Num -> @+v1: Fl.Atom -> @+v2: Fl.Code -> @+v3: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 12n), Nat.is_eq(idx1, 12n)), A, pr(Fl.Code.num{v0, v1, v2, v3}), w, G(Fl.Code.num{v0, v1, v2, v3})),
  a13: @+v0: Nt.Rel -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> @+v3: Fl.Code -> @+v4: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 13n), Nat.is_eq(idx1, 13n)), A, pr(Fl.Code.test{v0, v1, v2, v3, v4}), w, G(Fl.Code.test{v0, v1, v2, v3, v4})),
  a14: @+v0: Fl.Atom -> @+v1: Fl.Code -> @+v2: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 14n), Nat.is_eq(idx1, 14n)), A, pr(Fl.Code.len{v0, v1, v2}), w, G(Fl.Code.len{v0, v1, v2})),
  a15: @+v0: Fl.Atom -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> @+v3: Fl.Code -> @+v4: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 15n), Nat.is_eq(idx1, 15n)), A, pr(Fl.Code.at{v0, v1, v2, v3, v4}), w, G(Fl.Code.at{v0, v1, v2, v3, v4})),
  a16: @+v0: Fl.Atom -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> @+v3: Fl.Atom -> @+v4: Fl.Code -> @+v5: Fl.Code -> PickM(Bool.or(Nat.is_eq(idx0, 16n), Nat.is_eq(idx1, 16n)), A, pr(Fl.Code.put{v0, v1, v2, v3, v4, v5}), w, G(Fl.Code.put{v0, v1, v2, v3, v4, v5})),
  a17: @+v0: Fl.Atom -> PickM(Bool.or(Nat.is_eq(idx0, 17n), Nat.is_eq(idx1, 17n)), A, pr(Fl.Code.ret{v0}), w, G(Fl.Code.ret{v0})),
  a18: @+v0: Fl.Atom -> PickM(Bool.or(Nat.is_eq(idx0, 18n), Nat.is_eq(idx1, 18n)), A, pr(Fl.Code.eval{v0}), w, G(Fl.Code.eval{v0})),
  a19: @+v0: Bool -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> PickM(Bool.or(Nat.is_eq(idx0, 19n), Nat.is_eq(idx1, 19n)), A, pr(Fl.Code.app{v0, v1, v2}), w, G(Fl.Code.app{v0, v1, v2})),
  a20: @+v0: Bool -> @+v1: Fl.Atom -> @+v2: Fl.Atom -> PickM(Bool.or(Nat.is_eq(idx0, 20n), Nat.is_eq(idx1, 20n)), A, pr(Fl.Code.apply{v0, v1, v2}), w, G(Fl.Code.apply{v0, v1, v2})),
  a21: @+v0: Nt.Fn -> @+v1: List<&2, Fl.Atom> -> PickM(Bool.or(Nat.is_eq(idx0, 21n), Nat.is_eq(idx1, 21n)), A, pr(Fl.Code.jump{v0, v1}), w, G(Fl.Code.jump{v0, v1})),
  a22: @+v0: Fl.Atom -> @+v1: Fl.Atom -> PickM(Bool.or(Nat.is_eq(idx0, 22n), Nat.is_eq(idx1, 22n)), A, pr(Fl.Code.min{v0, v1}), w, G(Fl.Code.min{v0, v1})),
  a23: PickM(Bool.or(Nat.is_eq(idx0, 23n), Nat.is_eq(idx1, 23n)), A, pr(Fl.Code.stuck{}), w, G(Fl.Code.stuck{}))) -> G(d0):
  match d0:
    case Fl.Code.op{+v0, +v1}:
      pick.m(Bool.or(Nat.is_eq(idx0, 0n), Nat.is_eq(idx1, 0n)), A, pr(Fl.Code.op{v0, v1}), w, G(Fl.Code.op{v0, v1}), h, a0(v0, v1))
    case Fl.Code.push{+v0, +v1, +v2}:
      pick.m(Bool.or(Nat.is_eq(idx0, 1n), Nat.is_eq(idx1, 1n)), A, pr(Fl.Code.push{v0, v1, v2}), w, G(Fl.Code.push{v0, v1, v2}), h, a1(v0, v1, v2))
    case Fl.Code.open{+v0, +v1}:
      pick.m(Bool.or(Nat.is_eq(idx0, 2n), Nat.is_eq(idx1, 2n)), A, pr(Fl.Code.open{v0, v1}), w, G(Fl.Code.open{v0, v1}), h, a2(v0, v1))
    case Fl.Code.split{+v0, +v1, +v2}:
      pick.m(Bool.or(Nat.is_eq(idx0, 3n), Nat.is_eq(idx1, 3n)), A, pr(Fl.Code.split{v0, v1, v2}), w, G(Fl.Code.split{v0, v1, v2}), h, a3(v0, v1, v2))
    case Fl.Code.unpair{+v0, +v1}:
      pick.m(Bool.or(Nat.is_eq(idx0, 4n), Nat.is_eq(idx1, 4n)), A, pr(Fl.Code.unpair{v0, v1}), w, G(Fl.Code.unpair{v0, v1}), h, a4(v0, v1))
    case Fl.Code.pair{+v0, +v1, +v2}:
      pick.m(Bool.or(Nat.is_eq(idx0, 5n), Nat.is_eq(idx1, 5n)), A, pr(Fl.Code.pair{v0, v1, v2}), w, G(Fl.Code.pair{v0, v1, v2}), h, a5(v0, v1, v2))
    case Fl.Code.data{+v0, +v1}:
      pick.m(Bool.or(Nat.is_eq(idx0, 6n), Nat.is_eq(idx1, 6n)), A, pr(Fl.Code.data{v0, v1}), w, G(Fl.Code.data{v0, v1}), h, a6(v0, v1))
    case Fl.Code.rfl{+v0, +v1}:
      pick.m(Bool.or(Nat.is_eq(idx0, 7n), Nat.is_eq(idx1, 7n)), A, pr(Fl.Code.rfl{v0, v1}), w, G(Fl.Code.rfl{v0, v1}), h, a7(v0, v1))
    case Fl.Code.mat{+v0, +v1, +v2, +v3}:
      pick.m(Bool.or(Nat.is_eq(idx0, 8n), Nat.is_eq(idx1, 8n)), A, pr(Fl.Code.mat{v0, v1, v2, v3}), w, G(Fl.Code.mat{v0, v1, v2, v3}), h, a8(v0, v1, v2, v3))
    case Fl.Code.norm{+v0, +v1}:
      pick.m(Bool.or(Nat.is_eq(idx0, 9n), Nat.is_eq(idx1, 9n)), A, pr(Fl.Code.norm{v0, v1}), w, G(Fl.Code.norm{v0, v1}), h, a9(v0, v1))
    case Fl.Code.arm{+v0, +v1, +v2, +v3, +v4, +v5}:
      pick.m(Bool.or(Nat.is_eq(idx0, 10n), Nat.is_eq(idx1, 10n)), A, pr(Fl.Code.arm{v0, v1, v2, v3, v4, v5}), w, G(Fl.Code.arm{v0, v1, v2, v3, v4, v5}), h, a10(v0, v1, v2, v3, v4, v5))
    case Fl.Code.more{+v0, +v1, +v2}:
      pick.m(Bool.or(Nat.is_eq(idx0, 11n), Nat.is_eq(idx1, 11n)), A, pr(Fl.Code.more{v0, v1, v2}), w, G(Fl.Code.more{v0, v1, v2}), h, a11(v0, v1, v2))
    case Fl.Code.num{+v0, +v1, +v2, +v3}:
      pick.m(Bool.or(Nat.is_eq(idx0, 12n), Nat.is_eq(idx1, 12n)), A, pr(Fl.Code.num{v0, v1, v2, v3}), w, G(Fl.Code.num{v0, v1, v2, v3}), h, a12(v0, v1, v2, v3))
    case Fl.Code.test{+v0, +v1, +v2, +v3, +v4}:
      pick.m(Bool.or(Nat.is_eq(idx0, 13n), Nat.is_eq(idx1, 13n)), A, pr(Fl.Code.test{v0, v1, v2, v3, v4}), w, G(Fl.Code.test{v0, v1, v2, v3, v4}), h, a13(v0, v1, v2, v3, v4))
    case Fl.Code.len{+v0, +v1, +v2}:
      pick.m(Bool.or(Nat.is_eq(idx0, 14n), Nat.is_eq(idx1, 14n)), A, pr(Fl.Code.len{v0, v1, v2}), w, G(Fl.Code.len{v0, v1, v2}), h, a14(v0, v1, v2))
    case Fl.Code.at{+v0, +v1, +v2, +v3, +v4}:
      pick.m(Bool.or(Nat.is_eq(idx0, 15n), Nat.is_eq(idx1, 15n)), A, pr(Fl.Code.at{v0, v1, v2, v3, v4}), w, G(Fl.Code.at{v0, v1, v2, v3, v4}), h, a15(v0, v1, v2, v3, v4))
    case Fl.Code.put{+v0, +v1, +v2, +v3, +v4, +v5}:
      pick.m(Bool.or(Nat.is_eq(idx0, 16n), Nat.is_eq(idx1, 16n)), A, pr(Fl.Code.put{v0, v1, v2, v3, v4, v5}), w, G(Fl.Code.put{v0, v1, v2, v3, v4, v5}), h, a16(v0, v1, v2, v3, v4, v5))
    case Fl.Code.ret{+v0}:
      pick.m(Bool.or(Nat.is_eq(idx0, 17n), Nat.is_eq(idx1, 17n)), A, pr(Fl.Code.ret{v0}), w, G(Fl.Code.ret{v0}), h, a17(v0))
    case Fl.Code.eval{+v0}:
      pick.m(Bool.or(Nat.is_eq(idx0, 18n), Nat.is_eq(idx1, 18n)), A, pr(Fl.Code.eval{v0}), w, G(Fl.Code.eval{v0}), h, a18(v0))
    case Fl.Code.app{+v0, +v1, +v2}:
      pick.m(Bool.or(Nat.is_eq(idx0, 19n), Nat.is_eq(idx1, 19n)), A, pr(Fl.Code.app{v0, v1, v2}), w, G(Fl.Code.app{v0, v1, v2}), h, a19(v0, v1, v2))
    case Fl.Code.apply{+v0, +v1, +v2}:
      pick.m(Bool.or(Nat.is_eq(idx0, 20n), Nat.is_eq(idx1, 20n)), A, pr(Fl.Code.apply{v0, v1, v2}), w, G(Fl.Code.apply{v0, v1, v2}), h, a20(v0, v1, v2))
    case Fl.Code.jump{+v0, +v1}:
      pick.m(Bool.or(Nat.is_eq(idx0, 21n), Nat.is_eq(idx1, 21n)), A, pr(Fl.Code.jump{v0, v1}), w, G(Fl.Code.jump{v0, v1}), h, a21(v0, v1))
    case Fl.Code.min{+v0, +v1}:
      pick.m(Bool.or(Nat.is_eq(idx0, 22n), Nat.is_eq(idx1, 22n)), A, pr(Fl.Code.min{v0, v1}), w, G(Fl.Code.min{v0, v1}), h, a22(v0, v1))
    case Fl.Code.stuck{}:
      pick.m(Bool.or(Nat.is_eq(idx0, 23n), Nat.is_eq(idx1, 23n)), A, pr(Fl.Code.stuck{}), w, G(Fl.Code.stuck{}), h, a23)

def op(d0: Fl.Code, +ls: Rc.Levels(), +o0: Fl.Op, -G: Fl.Code -> Type, h: Q.T(Rc.Is.op(ls, o0, d0)), k: @+o01: Fl.Op -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Op.is(ls, o0, o01)) -> G(Fl.Code.op{o01, c2})) -> G(d0):
  by(0n, d0, z => Rc.Is.op(ls, o0, z), G, h, k, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def push(d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), -G: Fl.Code -> Type, h: Q.T(Rc.Is.push(ls, f, l, d0)), k: @+f1: Nt.Fn -> @+l1: Y.Atms() -> @+c2: Fl.Code -> @+t0: Q.T(Nt.Fn.is_eq(f, f1) && (Rc.Atoms.are(ls, l, l1))) -> G(Fl.Code.push{f1, l1, c2})) -> G(d0):
  by(1n, d0, z => Rc.Is.push(ls, f, l, z), G, h, _ => _ => {==}, k, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def open(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.open(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.open{a1, c2})) -> G(d0):
  by(2n, d0, z => Rc.Is.open(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, k, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def split(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.split(ls, q, a, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Nt.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.split{q1, a1, c2})) -> G(d0):
  by(3n, d0, z => Rc.Is.split(ls, q, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, k, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def unpair(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.unpair(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.unpair{a1, c2})) -> G(d0):
  by(4n, d0, z => Rc.Is.unpair(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, k, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def pair(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.pair(ls, q, a, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Nt.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.pair{q1, a1, c2})) -> G(d0):
  by(5n, d0, z => Rc.Is.pair(ls, q, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, k, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def data(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.data(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.data{a1, c2})) -> G(d0):
  by(6n, d0, z => Rc.Is.data(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, k, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def rfl(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.rfl(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.rfl{a1, c2})) -> G(d0):
  by(7n, d0, z => Rc.Is.rfl(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, k, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def mat(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +k: List<&2, Word(8n)>, -G: Fl.Code -> Type, h: Q.T(Rc.Is.mat(ls, a, k, d0)), k: @+a1: Fl.Atom -> @+k1: List<&2, Word(8n)> -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Nm.Name.same(k, k1))) -> G(Fl.Code.mat{a1, k1, c2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1, +k1, +c2, +d2}:
      k(a1, k1, c2, d2, h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1z, +k1z, +n01z, +c2z, +o2z, +d2z}:
      K.ff(G(Fl.Code.arm{a1z, k1z, n01z, c2z, o2z, d2z}), h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def norm(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.norm(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.norm{a1, c2})) -> G(d0):
  by(9n, d0, z => Rc.Is.norm(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, k, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def arm(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +k: List<&2, Word(8n)>, +n0: Nat, -G: Fl.Code -> Type, h: Q.T(Rc.Is.arm(ls, a, k, n0, d0)), k: @+a1: Fl.Atom -> @+k1: List<&2, Word(8n)> -> @+n01: Nat -> @+c2: Fl.Code -> @+o2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Nm.Name.same(k, k1) && (Nat.is_eq(n0, n01)))) -> G(Fl.Code.arm{a1, k1, n01, c2, o2, d2})) -> G(d0):
  match d0:
    case Fl.Code.op{+o01z, +c2z}:
      K.ff(G(Fl.Code.op{o01z, c2z}), h)
    case Fl.Code.push{+f1z, +l1z, +c2z}:
      K.ff(G(Fl.Code.push{f1z, l1z, c2z}), h)
    case Fl.Code.open{+a1z, +c2z}:
      K.ff(G(Fl.Code.open{a1z, c2z}), h)
    case Fl.Code.split{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.split{q1z, a1z, c2z}), h)
    case Fl.Code.unpair{+a1z, +c2z}:
      K.ff(G(Fl.Code.unpair{a1z, c2z}), h)
    case Fl.Code.pair{+q1z, +a1z, +c2z}:
      K.ff(G(Fl.Code.pair{q1z, a1z, c2z}), h)
    case Fl.Code.data{+a1z, +c2z}:
      K.ff(G(Fl.Code.data{a1z, c2z}), h)
    case Fl.Code.rfl{+a1z, +c2z}:
      K.ff(G(Fl.Code.rfl{a1z, c2z}), h)
    case Fl.Code.mat{+a1z, +k1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.mat{a1z, k1z, c2z, d2z}), h)
    case Fl.Code.norm{+a1z, +c2z}:
      K.ff(G(Fl.Code.norm{a1z, c2z}), h)
    case Fl.Code.arm{+a1, +k1, +n01, +c2, +o2, +d2}:
      k(a1, k1, n01, c2, o2, d2, h)
    case Fl.Code.more{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.more{a1z, c2z, d2z}), h)
    case Fl.Code.num{+t1z, +a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.num{t1z, a1z, c2z, d2z}), h)
    case Fl.Code.test{+r1z, +a1z, +b1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.test{r1z, a1z, b1z, c2z, d2z}), h)
    case Fl.Code.len{+a1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.len{a1z, c2z, d2z}), h)
    case Fl.Code.at{+a1z, +b1z, +b21z, +c2z, +d2z}:
      K.ff(G(Fl.Code.at{a1z, b1z, b21z, c2z, d2z}), h)
    case Fl.Code.put{+a1z, +b1z, +b21z, +x1z, +c2z, +d2z}:
      K.ff(G(Fl.Code.put{a1z, b1z, b21z, x1z, c2z, d2z}), h)
    case Fl.Code.ret{+a1z}:
      K.ff(G(Fl.Code.ret{a1z}), h)
    case Fl.Code.eval{+a1z}:
      K.ff(G(Fl.Code.eval{a1z}), h)
    case Fl.Code.app{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.app{q1z, a1z, b1z}), h)
    case Fl.Code.apply{+q1z, +a1z, +b1z}:
      K.ff(G(Fl.Code.apply{q1z, a1z, b1z}), h)
    case Fl.Code.jump{+f1z, +l1z}:
      K.ff(G(Fl.Code.jump{f1z, l1z}), h)
    case Fl.Code.min{+a1z, +b1z}:
      K.ff(G(Fl.Code.min{a1z, b1z}), h)
    case Fl.Code.stuck{}:
      K.ff(G(Fl.Code.stuck{}), h)

def more(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.more(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.more{a1, c2, d2})) -> G(d0):
  by(11n, d0, z => Rc.Is.more(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, k, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def num(d0: Fl.Code, +ls: Rc.Levels(), +t: Nt.Num, +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.num(ls, t, a, d0)), k: @+t1: Nt.Num -> @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Nt.Num.is_eq(t, t1) && (Rc.Atom.is(ls, a, a1))) -> G(Fl.Code.num{t1, a1, c2, d2})) -> G(d0):
  by(12n, d0, z => Rc.Is.num(ls, t, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, k, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def test(d0: Fl.Code, +ls: Rc.Levels(), +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.test(ls, r, a, b, d0)), k: @+r1: Nt.Rel -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Rel.same(r, r1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.test{r1, a1, b1, c2, d2})) -> G(d0):
  by(13n, d0, z => Rc.Is.test(ls, r, a, b, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, k, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def len(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.len(ls, a, d0)), k: @+a1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.len{a1, c2, d2})) -> G(d0):
  by(14n, d0, z => Rc.Is.len(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, k, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def at(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.at(ls, a, b, b2, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+b21: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21)))) -> G(Fl.Code.at{a1, b1, b21, c2, d2})) -> G(d0):
  by(15n, d0, z => Rc.Is.at(ls, a, b, b2, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, k, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def put(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.put(ls, a, b, b2, x, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+b21: Fl.Atom -> @+x1: Fl.Atom -> @+c2: Fl.Code -> @+d2: Fl.Code -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1) && (Rc.Atom.is(ls, b2, b21) && (Rc.Atom.is(ls, x, x1))))) -> G(Fl.Code.put{a1, b1, b21, x1, c2, d2})) -> G(d0):
  by(16n, d0, z => Rc.Is.put(ls, a, b, b2, x, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, k, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def ret(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.ret(ls, a, d0)), k: @+a1: Fl.Atom -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.ret{a1})) -> G(d0):
  by(17n, d0, z => Rc.Is.ret(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, k, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def eval(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.eval(ls, a, d0)), k: @+a1: Fl.Atom -> @+t0: Q.T(Rc.Atom.is(ls, a, a1)) -> G(Fl.Code.eval{a1})) -> G(d0):
  by(18n, d0, z => Rc.Is.eval(ls, a, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, k, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def app(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.app(ls, q, a, b, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: Q.T(Nt.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.app{q1, a1, b1})) -> G(d0):
  by(19n, d0, z => Rc.Is.app(ls, q, a, b, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, k, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def apply(d0: Fl.Code, +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.apply(ls, q, a, b, d0)), k: @+q1: Bool -> @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: Q.T(Nt.Bool.is_eq(q, q1) && (Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1)))) -> G(Fl.Code.apply{q1, a1, b1})) -> G(d0):
  by(20n, d0, z => Rc.Is.apply(ls, q, a, b, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, k, _ => _ => {==}, _ => _ => {==}, {==})

def jump(d0: Fl.Code, +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), -G: Fl.Code -> Type, h: Q.T(Rc.Is.jump(ls, f, l, d0)), k: @+f1: Nt.Fn -> @+l1: Y.Atms() -> @+t0: Q.T(Nt.Fn.is_eq(f, f1) && (Rc.Atoms.are(ls, l, l1))) -> G(Fl.Code.jump{f1, l1})) -> G(d0):
  by(21n, d0, z => Rc.Is.jump(ls, f, l, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, k, _ => _ => {==}, {==})

def min(d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, -G: Fl.Code -> Type, h: Q.T(Rc.Is.min(ls, a, b, d0)), k: @+a1: Fl.Atom -> @+b1: Fl.Atom -> @+t0: Q.T(Rc.Atom.is(ls, a, a1) && (Rc.Atom.is(ls, b, b1))) -> G(Fl.Code.min{a1, b1})) -> G(d0):
  by(22n, d0, z => Rc.Is.min(ls, a, b, z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, k, {==})

def stuck(d0: Fl.Code, -G: Fl.Code -> Type, h: Q.T(Rc.Is.stuck(d0)), k: @+t0: Q.T(True{}) -> G(Fl.Code.stuck{})) -> G(d0):
  by(23n, d0, z => Rc.Is.stuck(z), G, h, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, k)
