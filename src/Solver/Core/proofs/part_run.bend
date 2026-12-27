import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov


import ./known_terms.bend as Kt

import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ../../../Compiler/Prims/proofs/kit.bend as Pr
import ./store_mk.bend as Mk
import ./store_is.bend as Si
import ./store_bits.bend as B
import ./store_grow.bend as Gr
import ./store_two.bend as Tw
import ./read_named.bend as Rn
import ../solver_laws.bend as Lw
import ./part_cut.bend as Pc
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/part_fill.bend as Pf

# A check of the book is a check of its part
# ==========================================
#
# The core said 1 for a def of the book ds, and the defs of the names ks name only defs of ks. The same check, read
# with the other names cut, is a check in a book that has the defs of the part alone (Pf.filled).

# The defs of the part
# --------------------

def W(T: Bk.Term, ks: Pc.Ks()) -> Data:
  {Lw.Term.within(T, ks) == True{} : Bool}

def Closed.in(ds: List<&2, Bk.Def>, ks: Pc.Ks()) -> Data:
  {Lw.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}

def in_def(-n: Pb.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +r: List<&2, Bk.Def>, +js: Pc.Ks(), +h: {Lw.Defs.within(Con{Bk.Def{n, T, v, o}, r}, js) == True{} : Bool}) -> Ar.Both<W(T, js), W(v, js)>:
  +a = K.and.l(Bool.and(Lw.Term.within(T, js), Lw.Term.within(v, js)), Lw.Defs.within(r, js), h)
  Ar.Both{K.and.l(Lw.Term.within(T, js), Lw.Term.within(v, js), a), K.and.r(Lw.Term.within(T, js), Lw.Term.within(v, js), a)}

def Got.T(m: Maybe<&2, Bk.Def>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{Bk.Def{_, T, _, _}}:
      T

def Got.v(m: Maybe<&2, Bk.Def>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{Bk.Def{_, _, v, _}}:
      v

def in_here(h: Bool, -ks: Pc.Ks(), +n: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +r: List<&2, Bk.Def>, +js: Pc.Ks(), -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, eh: {Th.Names.has(ks, n) == h : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool},
  +e: {Some{Bk.Def{n, T0, v0, o0}} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, hw: {Lw.Defs.within(D.Defs.keep.if(h, Bk.Def{n, T0, v0, o0}, r), js) == True{} : Bool}) -> Ar.Both<W(T, js), W(v, js)>:
  match h:
    case True{}:
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Term, z => Got.T(z), Some{Bk.Def{n, T0, v0, o0}}, Some{Bk.Def{k, T, v, o}}, e) : Ar.Both<W(_, js), W(v, js)>
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Term, z => Got.v(z), Some{Bk.Def{n, T0, v0, o0}}, Some{Bk.Def{k, T, v, o}}, e) : Ar.Both<W(T0, js), W(_, js)>
      in_def(n, T0, v0, o0, r, js, hw)
    case False{}:
      Pf.not_out(Ar.Both<W(T, js), W(v, js)>, ks, n, T0, v0, o0, k, T, v, o, eh, hk, e)

def in_later(h: Bool, -d: Bk.Def, +r: List<&2, Bk.Def>, +js: Pc.Ks(), +n: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, -o0: Bool, ed: {d == Bk.Def{n, T0, v0, o0} : Bk.Def}, hw: {Lw.Defs.within(D.Defs.keep.if(h, d, r), js) == True{} : Bool}) -> {Lw.Defs.within(r, js) == True{} : Bool}:
  match h:
    case True{}:
      K.and.r(Bool.and(Lw.Term.within(T0, js), Lw.Term.within(v0, js)), Lw.Defs.within(r, js), (%ed : {Lw.Defs.within(Con{_, r}, js) == True{} : Bool}; hw))
    case False{}:
      hw

# a def of the part names only names of js
def in_at(ds: List<&2, Bk.Def>, j: Nat, +ks: Pc.Ks(), +js: Pc.Ks(), -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  hw: {Lw.Defs.within(D.Defs.keep(ds, ks), js) == True{} : Bool}) -> Ar.Both<W(T, js), W(v, js)>:
  match ds j:
    case Nil{} j:
      K.none.some(Bk.Def, Ar.Both<W(T, js), W(v, js)>, Bk.Def{k, T, v, o}, e)
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 0n:
      in_here(Th.Names.has(ks, n), ks, n, T0, v0, o0, D.Defs.keep(rest, ks), js, k, T, v, o, {==}, hk, e, hw)
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 1n+i:
      in_at(rest, i, ks, js, k, T, v, o, hk, e, in_later(Th.Names.has(ks, n), Bk.Def{n, T0, v0, o0}, D.Defs.keep(rest, ks), js, n, T0, v0, o0, {==}, hw))

# Its places
# ----------

def drop_place(+i: U32, +n: Nat, +j: Nat, +x: Nat, h: {Nat.add(U32.to_nat(i), 1n+n) == 1n+Nat.add(j, x) : Nat}) -> {Nat.add(U32.to_nat(i), n) == Nat.add(j, x) : Nat}:
  K.succ.inj(Nat.add(U32.to_nat(i), n), Nat.add(j, x), (%K.add.succ(U32.to_nat(i), n) : {_ == 1n+Nat.add(j, x) : Nat}; h))

# St.Placed, with a variable for the number of the places: the literal is too long to look at
def At(x: U32, ds: List<&2, Bk.Def>, i: U32, +j: Nat) -> Data:
  {Nat.add(U32.to_nat(i), List.length(&2, Bk.Def, ds)) == Nat.add(j, St.Whole(x, j)) : Nat}

def place_here(h: Bool, -x: U32, -ks: Pc.Ks(), +n: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +rest: List<&2, Bk.Def>, +js: Pc.Ks(), -i: U32, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, eh: {Th.Names.has(ks, n) == h : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool},
  e: {Some{Bk.Def{n, T0, v0, o0}} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, p: At(x, Con{Bk.Def{n, T0, v0, o0}, rest}, i, 0n)) -> At(x, Pf.filled.if(h, Con{Bk.Def{n, T0, v0, o0}, Pf.fill(rest, js, Bk.Def{n, T0, v0, o0})}, Pf.filled(rest, js)), i, 0n):
  match h:
    case True{}:
      %Equal.sym(Nat, List.length(&2, Bk.Def, Pf.fill(rest, js, Bk.Def{n, T0, v0, o0})), List.length(&2, Bk.Def, rest), Pf.len_fill(rest, js, Bk.Def{n, T0, v0, o0})) : {Nat.add(U32.to_nat(i), 1n+_) == Nat.add(0n, St.Whole(x, 0n)) : Nat}
      p
    case False{}:
      Pf.not_out(At(x, Pf.filled(rest, js), i, 0n), ks, n, T0, v0, o0, k, T, v, o, eh, hk, e)

def place_next(h: Bool, -x: U32, +n: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +rest: List<&2, Bk.Def>, +ks: Pc.Ks(), -i: U32, -q: Nat, p: At(x, Con{Bk.Def{n, T0, v0, o0}, rest}, i, 1n+q), -q2: Nat, later: At(x, Pf.filled(rest, ks), i, q2))
  -> At(x, Pf.filled.if(h, Con{Bk.Def{n, T0, v0, o0}, Pf.fill(rest, ks, Bk.Def{n, T0, v0, o0})}, Pf.filled(rest, ks)), i, Pf.shift.if(h, 1n+q, q2)):
  match h:
    case True{}:
      %Equal.sym(Nat, List.length(&2, Bk.Def, Pf.fill(rest, ks, Bk.Def{n, T0, v0, o0})), List.length(&2, Bk.Def, rest), Pf.len_fill(rest, ks, Bk.Def{n, T0, v0, o0})) : {Nat.add(U32.to_nat(i), 1n+_) == Nat.add(1n+q, St.Whole(x, 1n+q)) : Nat}
      p
    case False{}:
      later

def place_all(ds: List<&2, Bk.Def>, j: Nat, +x: U32, +ks: Pc.Ks(), +i: U32, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  +p: At(x, ds, i, j)) -> At(x, Pf.filled(ds, ks), i, Pf.shift(ds, ks, j)):
  match ds j:
    case Nil{} j:
      p
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 0n:
      place_here(Th.Names.has(ks, n), x, ks, n, T0, v0, o0, rest, ks, i, k, T, v, o, {==}, hk, e, p)
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 1n++q:
      place_next(Th.Names.has(ks, n), x, n, T0, v0, o0, rest, ks, i, q, p, Pf.shift(rest, ks, q),
        place_all(rest, q, x, ks, i, k, T, v, o, hk, e, drop_place(i, List.length(&2, Bk.Def, rest), q, St.Whole(x, q), p)))

# a kept def has the same place
def place_cut(ds: List<&2, Bk.Def>, j: Nat, +ks: Pc.Ks(), +i: U32, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  +p: St.Placed(ds, i, j)) -> St.Placed(Pf.filled(ds, ks), i, Pf.shift(ds, ks, j)):
  place_all(ds, j, 16777216, ks, i, k, T, v, o, hk, e, p)

def add_left(n: Nat, -a: Nat, -b: Nat, h: {Nat.add(n, a) == Nat.add(n, b) : Nat}) -> {a == b : Nat}:
  match n:
    case 0n:
      h
    case 1n+p:
      add_left(p, a, b, K.succ.inj(Nat.add(p, a), Nat.add(p, b), h))

def one_place(+x: U32, -s: Nat, +a: Nat, +b: Nat, ha: {s == Nat.add(a, St.Whole(x, a)) : Nat}, hb: {s == Nat.add(b, St.Whole(x, b)) : Nat}) -> {a == b : Nat}:
  +n = U32.to_nat(x)
  add_left(n, a, b,
    Equal.trans(Nat, Nat.add(n, a), Nat.add(a, n), Nat.add(n, b), K.add.comm(n, a),
      Equal.trans(Nat, Nat.add(a, n), s, Nat.add(n, b), Equal.sym(Nat, s, Nat.add(a, n), (%St.whole_is(x, a) : {s == Nat.add(a, _) : Nat}; ha)),
        Equal.trans(Nat, s, Nat.add(b, n), Nat.add(n, b), (%St.whole_is(x, b) : {s == Nat.add(b, _) : Nat}; hb), K.add.comm(b, n)))))

# a place has one index
def one_index(-ds: List<&2, Bk.Def>, -i: U32, +a: Nat, +b: Nat, ha: St.Placed(ds, i, a), hb: St.Placed(ds, i, b)) -> {a == b : Nat}:
  one_place(16777216, Nat.add(U32.to_nat(i), List.length(&2, Bk.Def, ds)), a, b, ha, hb)

# The table of the defs
# ---------------------

def and_t(+a: Bool, h: {Bool.and(a, True{}) == True{} : Bool}) -> {a == True{} : Bool}:
  K.and.l(a, True{}, h)

def mul_names(+a: Bool, +b: Bool, h: {Bool.and(Bool.and(Bool.and(a, True{}), Bool.and(Bool.and(b, True{}), True{})), True{}) == True{} : Bool}) -> {a == True{} : Bool}:
  and_t(a, K.and.l(Bool.and(a, True{}), Bool.and(Bool.and(b, True{}), True{}), and_t(Bool.and(Bool.and(a, True{}), Bool.and(Bool.and(b, True{}), True{})), h)))

# the body of Nat.mul names Nat.add
def mul_add(+ks: Pc.Ks(), h: W(Kt.Kt.mul(), ks)) -> {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 6n)) == True{} : Bool}:
  mul_names(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 6n)), Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 10n)), and_t(Bool.and(Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 6n)), True{}), Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 10n)), True{}), True{})), True{}), h))

# the body of U32.from_nat names U32.inc and the literal 0
def nat_names(+z: Bool, +i: Bool, +f: Bool, h: {Bool.and(Bool.and(z, True{}), Bool.and(Bool.and(Bool.and(i, Bool.and(f, True{})), True{}), True{})) == True{} : Bool}) -> Ar.Both<{i == True{} : Bool}, {z == True{} : Bool}>:
  +g = h
  +a = Bool.and(i, Bool.and(f, True{}))
  Ar.Both{K.and.l(i, Bool.and(f, True{}), and_t(a, and_t(Bool.and(a, True{}), K.and.r(Bool.and(z, True{}), Bool.and(Bool.and(a, True{}), True{}), g)))), and_t(z, K.and.l(Bool.and(z, True{}), Bool.and(Bool.and(a, True{}), True{}), g))}

def nat_two(+ks: Pc.Ks(), h: W(Kt.Kt.nat(), ks)) -> Ar.Both<{Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 12n)) == True{} : Bool}, {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 14n)) == True{} : Bool}>:
  nat_names(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 14n)), Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 12n)), Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 11n)), h)

# the body of Word.from_nat names Word.inc and Word.zero
def wnat_two(+ks: Pc.Ks(), +h: W(Kt.Kt.wnat(), ks)) -> Ar.Both<{Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)) == True{} : Bool}, {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 20n)) == True{} : Bool}>:
  Ar.Both{K.and.l(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)), True{}, K.and.l(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)), True{}), Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 21n)), True{}), True{}), K.and.l(Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)), True{}), Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 21n)), True{}), True{})), True{}, K.and.l(Bool.and(Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)), True{}), Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 21n)), True{}), True{})), True{}), True{}, K.and.r(Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 20n)), True{}), True{}), Bool.and(Bool.and(Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)), True{}), Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 21n)), True{}), True{})), True{}), True{}), h))))), K.and.l(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 20n)), True{}, K.and.l(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 20n)), True{}), True{}, K.and.l(Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 20n)), True{}), True{}), Bool.and(Bool.and(Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)), True{}), Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 21n)), True{}), True{})), True{}), True{}), h)))}

def five_t(+a: Bool, h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, True{}), True{}), True{}), True{}), True{}) == True{} : Bool}) -> {a == True{} : Bool}:
  +b = Bool.and(a, True{})
  +c = Bool.and(b, True{})
  +d = Bool.and(c, True{})
  and_t(a, and_t(b, and_t(c, and_t(d, and_t(Bool.and(d, True{}), h)))))

# the body of U32.inc names Word.inc
def inc_step(+ks: Pc.Ks(), h: W(Kt.Kt.inc(), ks)) -> {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)) == True{} : Bool}:
  five_t(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)), h)

def Found.T(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{Bk.Def{_, T, _, _}}:
      T

def Found.v(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{Bk.Def{_, _, v, _}}:
      v

def is_none(m: Maybe<Bk.Def>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def in_got_if(b: Bool, -n0: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, -o0: Bool, +r: List<&2, Bk.Def>, +js: Pc.Ks(), -g: Maybe<Bk.Def>, -n: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool,
  +e: {Ev.Book.get.if(b, Bk.Def{n0, T0, v0, o0}, g) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, hw: {Lw.Defs.within(Con{Bk.Def{n0, T0, v0, o0}, r}, js) == True{} : Bool},
  later: {g == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> {Lw.Defs.within(r, js) == True{} : Bool} -> Ar.Both<W(T, js), W(v, js)>) -> Ar.Both<W(T, js), W(v, js)>:
  match b:
    case True{}:
      %Equal.cong(Maybe<Bk.Def>, Bk.Term, z => Found.T(z), Some{Bk.Def{n0, T0, v0, o0}}, Some{Bk.Def{n, T, v, o}}, e) : Ar.Both<W(_, js), W(v, js)>
      %Equal.cong(Maybe<Bk.Def>, Bk.Term, z => Found.v(z), Some{Bk.Def{n0, T0, v0, o0}}, Some{Bk.Def{n, T, v, o}}, e) : Ar.Both<W(T0, js), W(_, js)>
      in_def(n0, T0, v0, o0, r, js, hw)
    case False{}:
      later(e, K.and.r(Bool.and(Lw.Term.within(T0, js), Lw.Term.within(v0, js)), Lw.Defs.within(r, js), hw))

# the def that a book has for k names only names of js
def in_got(ds: List<&2, Bk.Def>, +js: Pc.Ks(), +k: Pb.Name(), -n: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, hw: {Lw.Defs.within(ds, js) == True{} : Bool}) -> Ar.Both<W(T, js), W(v, js)>:
  match ds:
    case Nil{}:
      Empty.absurd(Ar.Both<W(T, js), W(v, js)>, (%e : is_none(_); Unit{}))
    case Con{Bk.Def{+n0, +T0, +v0, +o0}, +rest}:
      in_got_if(Sd.Name.is_eq(n0, k), n0, T0, v0, o0, rest, js, Ev.Book.get(rest, k), n, T, v, o, e, hw, e2 => h2 => in_got(rest, js, k, n, T, v, o, e2, h2))

# a name of ks has the same def
def get_cut(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +k: Pb.Name(), hk: {Th.Names.has(ks, k) == True{} : Bool}) -> {Ev.Book.get(ds, k) == Ev.Book.get(Pf.filled(ds, ks), k) : Maybe<Bk.Def>}:
  Equal.trans(Maybe<Bk.Def>, Ev.Book.get(ds, k), Ev.Book.get(D.Defs.keep(ds, ks), k), Ev.Book.get(Pf.filled(ds, ks), k), Pb.get_keep(ds, ks, k, hk),
    Equal.sym(Maybe<Bk.Def>, Ev.Book.get(Pf.filled(ds, ks), k), Ev.Book.get(D.Defs.keep(ds, ks), k), Pf.get_filled(ds, ks, k)))

def both_r(-A: Data, -B: Data, x: Ar.Both<A, B>) -> B:
  match x:
    case Ar.Both{_, b}:
      b

def step_in(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), hw: Closed.in(ds, ks), hi: {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 12n)) == True{} : Bool}, -n: Mg.Name, -T: Bk.Term, -o: Bool, e: {Ev.Book.get(ds, Mg.Names.go(Kt.Kt.names(), 12n)) == Some{Bk.Def{n, T, Kt.Kt.inc(), o}} : Maybe<Bk.Def>}) -> {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)) == True{} : Bool}:
  +I = Mg.Names.go(Kt.Kt.names(), 12n)
  inc_step(ks, both_r(W(T, ks), W(Kt.Kt.inc(), ks), in_got(D.Defs.keep(ds, ks), ks, I, n, T, Kt.Kt.inc(), o, (%Pb.get_keep(ds, ks, I, hi) : {_ == Some{Bk.Def{n, T, Kt.Kt.inc(), o}} : Maybe<Bk.Def>}; e), hw)))

# a def that a rule of the part rests on, when its name is in ks. Before the cut no body is shut
def dep_cut(-N: Mg.Names, uc: St.Uncut(N), -M: Mg.Names, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +j: Mg.Name, -v: Bk.Term, hj: {Th.Names.has(ks, j) == True{} : Bool}, h: St.Dep<N, ds, j, v>) -> St.Dep<M, Pf.filled(ds, ks), j, v>:
  match h:
    case St.Dep.is{+n, +T, +o, e}:
      St.Dep.is{n, T, o, (%get_cut(ds, ks, j, hj) : {_ == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}; e)}
    case St.Dep.shut{sh, n, T, u, e}:
      St.cut_open(St.Dep<M, Pf.filled(ds, ks), j, v>, St.Shut(N), sh, St.uncut_shut(N, uc))

def dep_step(-N: Mg.Names, uc: St.Uncut(N), +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), hw: Closed.in(ds, ks), hi: {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 12n)) == True{} : Bool}, h: St.Dep<N, ds, Mg.Names.go(Kt.Kt.names(), 12n), Kt.Kt.inc()>) -> {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)) == True{} : Bool}:
  match h:
    case St.Dep.is{n, T, o, e}:
      step_in(ds, ks, hw, hi, n, T, o, e)
    case St.Dep.shut{sh, n, T, u, e}:
      St.cut_open({Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)) == True{} : Bool}, St.Shut(N), sh, St.uncut_shut(N, uc))

def nat_cut(-N: Mg.Names, +uc: St.Uncut(N), -M: Mg.Names, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), hw: Closed.in(ds, ks), -k: Mg.Name, -v: Bk.Term, -f: U32, ef: {f == 6 : U32}, ek: {k == Mg.Names.go(Kt.Kt.names(), 11n) : Mg.Name}, ev: {v == Kt.Kt.nat() : Bk.Term},
  +e1: St.Dep<N, ds, Mg.Names.go(Kt.Kt.names(), 12n), Kt.Kt.inc()>, e2: St.Dep<N, ds, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step()>, e3: St.Dep<N, ds, Mg.Names.go(Kt.Kt.names(), 14n), Kt.Kt.u32(0n)>,
  h: Ar.Both<{Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 12n)) == True{} : Bool}, {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 14n)) == True{} : Bool}>) -> St.RuleOk<M, Pf.filled(ds, ks), k, v, f>:
  match h:
    case Ar.Both{+h1, h3}:
      St.RuleOk.nat{ef, ek, ev, dep_cut(N, uc, M, ds, ks, Mg.Names.go(Kt.Kt.names(), 12n), Kt.Kt.inc(), h1, e1),
        dep_cut(N, uc, M, ds, ks, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step(), dep_step(N, uc, ds, ks, hw, h1, e1), e2),
        dep_cut(N, uc, M, ds, ks, Mg.Names.go(Kt.Kt.names(), 14n), Kt.Kt.u32(0n), h3, e3)}

def wnat_cut(-N: Mg.Names, +uc: St.Uncut(N), -M: Mg.Names, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), -k: Mg.Name, -v: Bk.Term, -f: U32, ef: {f == 7 : U32}, ek: {k == Mg.Names.go(Kt.Kt.names(), 21n) : Mg.Name}, ev: {v == Kt.Kt.wnat() : Bk.Term},
  e1: St.Dep<N, ds, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step()>, e2: St.Dep<N, ds, Mg.Names.go(Kt.Kt.names(), 20n), Kt.Kt.wzero()>,
  h: Ar.Both<{Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 13n)) == True{} : Bool}, {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 20n)) == True{} : Bool}>) -> St.RuleOk<M, Pf.filled(ds, ks), k, v, f>:
  match h:
    case Ar.Both{h1, h2}:
      St.RuleOk.wnat{ef, ek, ev, dep_cut(N, uc, M, ds, ks, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step(), h1, e1),
        dep_cut(N, uc, M, ds, ks, Mg.Names.go(Kt.Kt.names(), 20n), Kt.Kt.wzero(), h2, e2)}

# the body of Nat.divmod names Nat.divmod.go
def dm_go(+ks: Pc.Ks(), +h: W(Kt.Kt.divmod(), ks)) -> {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 23n)) == True{} : Bool}:
  five_t(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 23n)), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 23n)), True{}), True{}), True{}), True{}), True{}), True{}, h))

def dm_cut(-N: Mg.Names, +uc: St.Uncut(N), -M: Mg.Names, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), -k: Mg.Name, -v: Bk.Term, -f: U32, ef: {f == 8 : U32}, ek: {k == Mg.Names.go(Kt.Kt.names(), 24n) : Mg.Name}, ev: {v == Kt.Kt.divmod() : Bk.Term},
  e1: St.Dep<N, ds, Mg.Names.go(Kt.Kt.names(), 23n), Kt.Kt.divgo()>, h: {Th.Names.has(ks, Mg.Names.go(Kt.Kt.names(), 23n)) == True{} : Bool}) -> St.RuleOk<M, Pf.filled(ds, ks), k, v, f>:
  St.RuleOk.divmod{ef, ek, ev, dep_cut(N, uc, M, ds, ks, Mg.Names.go(Kt.Kt.names(), 23n), Kt.Kt.divgo(), h, e1)}

def rule_cut(-N: Mg.Names, uc: St.Uncut(N), -M: Mg.Names, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), -k: Mg.Name, -v: Bk.Term, -f: U32, hw: Closed.in(ds, ks), hv: W(v, ks), r: St.RuleOk<N, ds, k, v, f>) -> St.RuleOk<M, Pf.filled(ds, ks), k, v, f>:
  match r:
    case St.RuleOk.none{ef}:
      St.RuleOk.none{ef}
    case St.RuleOk.add{ef, ek, ev}:
      St.RuleOk.add{ef, ek, ev}
    case St.RuleOk.double{ef, ek, ev}:
      St.RuleOk.double{ef, ek, ev}
    case St.RuleOk.cmp{ef, ek, ev}:
      St.RuleOk.cmp{ef, ek, ev}
    case St.RuleOk.sub{ef, ek, ev}:
      St.RuleOk.sub{ef, ek, ev}
    case St.RuleOk.mul{ef, ek, +ev, +n, +T, ea}:
      St.RuleOk.mul{ef, ek, ev, n, T,
        (%get_cut(ds, ks, Mg.Names.go(Kt.Kt.names(), 6n), mul_add(ks, (%ev : W(_, ks); hv))) : {_ == Some{Bk.Def{n, T, Kt.Kt.add(), False{}}} : Maybe<Bk.Def>}; ea)}
    case St.RuleOk.nat{ef, ek, +ev, e1, e2, e3}:
      nat_cut(N, uc, M, ds, ks, hw, k, v, f, ef, ek, ev, e1, e2, e3, nat_two(ks, (%ev : W(_, ks); hv)))
    case St.RuleOk.wnat{ef, ek, +ev, e1, e2}:
      wnat_cut(N, uc, M, ds, ks, k, v, f, ef, ek, ev, e1, e2, wnat_two(ks, (%ev : W(_, ks); hv)))
    case St.RuleOk.divmod{ef, ek, +ev, e1}:
      dm_cut(N, uc, M, ds, ks, k, v, f, ef, ek, ev, e1, dm_go(ks, (%ev : W(_, ks); hv)))

# a def of the table whose name is n
type Named<-N: Mg.Names, -k: U32> is Data:
  Named{n: Mg.Name, e: {n == Mg.Names.get(N, k) : Mg.Name}}

def named(+ds: List<&2, Bk.Def>, +j: Nat, -N: Mg.Names, -k: U32, -T: Bk.Term, -v: Bk.Term, -o: Bool, gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>}) -> Named<N, k>:
  Named{Pf.Got.name(List.get(&2, Bk.Def, ds, j)), Equal.cong(Maybe<&2, Bk.Def>, Mg.Name, z => Pf.Got.name(z), List.get(&2, Bk.Def, ds, j), Some{Bk.Def{Mg.Names.get(N, k), T, v, o}}, gi)}

def def_in(-N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +sp: Pc.Split<N>, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), -w: Mg.Rows, +k: U32, -x: S.Def, +n: Mg.Name, +en: {n == Mg.Names.get(N, k) : Mg.Name}, +hn: {Th.Names.has(ks, n) == True{} : Bool},
  +i: U32, +t: U32, +b: U32, +f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, +j: Nat, +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Mg.Names.has(N, k) == True{} : Bool}, nz: {U32.is_zero(i) == False{} : Bool}, pl: St.Placed(ds, i, j),
  +gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>},
  gb: {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<Bk.Def>},
  gj: {Lv.Book.index(ds, Mg.Names.get(N, k)) == Some{j} : Maybe<&2, Nat>},
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: {St.Closed(T) == True{} : Bool}, cv: {St.Closed(v) == True{} : Bool},
  nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool}, op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, ru: St.RuleOk<N, ds, Mg.Names.get(N, k), v, U32.shr(f)>,
  hw: Closed.in(ds, ks), h: Ar.Both<W(T, ks), W(v, ks)>) -> St.DefOk<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, k, x>:
  match h:
    case Ar.Both{hT, +hv}:
      +hm : {Th.Names.has(ks, Mg.Names.get(N, k)) == True{} : Bool} = (%en : {Th.Names.has(ks, _) == True{} : Bool}; hn)
      +ec = Equal.sym(Mg.Name, Mg.Names.get(Pc.Cuts(N, ks), k), Mg.Names.get(N, k), Pc.get_cut(N, sp, ks, k, hk))
      St.DefOk.some{i, t, b, f, e, Pf.shift(ds, ks, j), T, v, o, Pc.has_cut(N, sp, ks, k, hk), nz, place_cut(ds, j, ks, i, Mg.Names.get(N, k), T, v, o, hm, gi, pl),
        (%ec : {List.get(&2, Bk.Def, Pf.filled(ds, ks), Pf.shift(ds, ks, j)) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; Pf.at_filled(ds, ks, j, Mg.Names.get(N, k), T, v, o, hm, gi)),
        (%ec : {Ev.Book.get(Pf.filled(ds, ks), _) == Some{Bk.Def{_, T, v, o}} : Maybe<Bk.Def>};
         %en : {Ev.Book.get(Pf.filled(ds, ks), _) == Some{Bk.Def{_, T, v, o}} : Maybe<Bk.Def>};
         %get_cut(ds, ks, n, hn) : {_ == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>};
         %Equal.sym(Mg.Name, n, Mg.Names.get(N, k), en) : {Ev.Book.get(ds, _) == Some{Bk.Def{_, T, v, o}} : Maybe<Bk.Def>};
         gb),
        (%ec : {Lv.Book.index(Pf.filled(ds, ks), _) == Some{Pf.shift(ds, ks, j)} : Maybe<&2, Nat>};
         %en : {Lv.Book.index(Pf.filled(ds, ks), _) == Some{Pf.shift(ds, ks, j)} : Maybe<&2, Nat>};
         Pf.index_filled(ds, ks, j, n, hn, (%Equal.sym(Mg.Name, n, Mg.Names.get(N, k), en) : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}; gj))),
        Pc.is_cut(N, no, ks, w, t, T, pt, hT), Pc.is_cut(N, no, ks, w, b, v, pb, hv), ct, cv, nt, nb, op,
        (%ec : St.RuleOk<Pc.Cuts(N, ks), Pf.filled(ds, ks), _, v, U32.shr(f)>; rule_cut(N, uc, Pc.Cuts(N, ks), ds, ks, Mg.Names.get(N, k), v, U32.shr(f), hw, hv, ru))}

def none_here(b: Bool, +n: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: List<&2, Bk.Def>, +ks: Pc.Ks(), +k: Pb.Name(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Th.Names.has(ks, n) == True{} : Bool}, hk: {Th.Names.has(ks, k) == False{} : Bool}, ih: {Ev.Book.get(r, k) == None{} : Maybe<Bk.Def>})
  -> {Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k)) == None{} : Maybe<Bk.Def>}:
  match b:
    case True{}:
      K.ff({Some{Bk.Def{n, T, v, o}} == None{} : Maybe<Bk.Def>}, Equal.trans(Bool, False{}, Th.Names.has(ks, n), True{}, (%Equal.sym(Pb.Name(), n, k, Pr.name.eq(n, k, eb)) : {False{} == Th.Names.has(ks, _) : Bool}; Equal.sym(Bool, Th.Names.has(ks, k), False{}, hk)), hn))
    case False{}:
      ih

def none_kept(b: Bool, +n: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -r: List<&2, Bk.Def>, +ks: Pc.Ks(), +k: Pb.Name(), eb: {Th.Names.has(ks, n) == b : Bool}, +hk: {Th.Names.has(ks, k) == False{} : Bool}, ih: {Ev.Book.get(r, k) == None{} : Maybe<Bk.Def>})
  -> {Ev.Book.get(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, r), k) == None{} : Maybe<Bk.Def>}:
  match b:
    case True{}:
      none_here(Sd.Name.is_eq(n, k), n, T, v, o, r, ks, k, {==}, eb, hk, ih)
    case False{}:
      ih

def none_keep(ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +k: Pb.Name(), +hk: {Th.Names.has(ks, k) == False{} : Bool}) -> {Ev.Book.get(D.Defs.keep(ds, ks), k) == None{} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, rest}:
      +r = rest
      none_kept(Th.Names.has(ks, n), n, T, v, o, D.Defs.keep(r, ks), ks, k, {==}, hk, none_keep(r, ks, k, hk))

# the part has no def of a name outside
def none_cut(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +k: Pb.Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}) -> {Ev.Book.get(Pf.filled(ds, ks), k) == None{} : Maybe<Bk.Def>}:
  Equal.trans(Maybe<Bk.Def>, Ev.Book.get(Pf.filled(ds, ks), k), Ev.Book.get(D.Defs.keep(ds, ks), k), None{}, Pf.get_filled(ds, ks, k), none_keep(ds, ks, k, hk))

def def_if(g: Bool, -N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +sp: Pc.Split<N>, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Closed.in(ds, ks), -w: Mg.Rows, +k: U32, -x: S.Def, +n: Mg.Name, +en: {n == Mg.Names.get(N, k) : Mg.Name}, +hn: {Th.Names.has(ks, n) == g : Bool},
  +i: U32, +t: U32, +b: U32, +f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, +j: Nat, +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Mg.Names.has(N, k) == True{} : Bool}, nz: {U32.is_zero(i) == False{} : Bool}, pl: St.Placed(ds, i, j),
  +gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>},
  gb: {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<Bk.Def>},
  gj: {Lv.Book.index(ds, Mg.Names.get(N, k)) == Some{j} : Maybe<&2, Nat>},
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: {St.Closed(T) == True{} : Bool}, cv: {St.Closed(v) == True{} : Bool},
  nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool}, op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, ru: St.RuleOk<N, ds, Mg.Names.get(N, k), v, U32.shr(f)>
) -> St.DefOk<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, k, x>:
  match g:
    case True{}:
      def_in(N, no, uc, sp, ds, ks, w, k, x, n, en, hn, i, t, b, f, e, j, T, v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru, hw,
        in_at(ds, j, ks, ks, Mg.Names.get(N, k), T, v, o, (%en : {Th.Names.has(ks, _) == True{} : Bool}; hn), gi, hw))
    case False{}:
      St.DefOk.out{Pc.cut_yes(N, sp, ks, k, hk, (%en : {Th.Names.has(ks, _) == False{} : Bool}; hn)), Pc.has_cut(N, sp, ks, k, hk),
        (%Equal.sym(Mg.Name, Mg.Names.get(Pc.Cuts(N, ks), k), Mg.Names.get(N, k), Pc.get_cut(N, sp, ks, k, hk)) : {Ev.Book.get(Pf.filled(ds, ks), _) == None{} : Maybe<Bk.Def>};
         %en : {Ev.Book.get(Pf.filled(ds, ks), _) == None{} : Maybe<Bk.Def>};
         none_cut(ds, ks, n, hn))}

def def_named(-N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +sp: Pc.Split<N>, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), hw: Closed.in(ds, ks), -w: Mg.Rows, +k: U32, -x: S.Def, nm: Named<N, k>,
  +i: U32, +t: U32, +b: U32, +f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, +j: Nat, +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Mg.Names.has(N, k) == True{} : Bool}, nz: {U32.is_zero(i) == False{} : Bool}, pl: St.Placed(ds, i, j),
  +gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>},
  gb: {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<Bk.Def>},
  gj: {Lv.Book.index(ds, Mg.Names.get(N, k)) == Some{j} : Maybe<&2, Nat>},
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: {St.Closed(T) == True{} : Bool}, cv: {St.Closed(v) == True{} : Bool},
  nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool}, op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, ru: St.RuleOk<N, ds, Mg.Names.get(N, k), v, U32.shr(f)>
) -> St.DefOk<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, k, x>:
  match nm:
    case Named{+n, +en}:
      def_if(Th.Names.has(ks, n), N, no, uc, sp, ds, ks, hw, w, k, x, n, en, {==}, i, t, b, f, e, j, T, v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru)

# what the table has for the number k, in the part
def def_cut(-N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +sp: Pc.Split<N>, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), hw: Closed.in(ds, ks), -w: Mg.Rows, +k: U32, -x: S.Def, q: St.DefOk<N, ds, w, k, x>) -> St.DefOk<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, k, x>:
  match q:
    case St.DefOk.none{e}:
      St.DefOk.none{e}
    case St.DefOk.shut{sh, i, t, b, f, e, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      St.cut_open(St.DefOk<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, k, x>, St.Shut(N), sh, St.uncut_shut(N, uc))
    case St.DefOk.out{kc, _, _}:
      St.cut_open(St.DefOk<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, k, x>, Mg.Names.cut(N, k), kc, St.uncut_open(N, k, uc))
    case St.DefOk.some{+i, +t, +b, +f, e, +j, +T, +v, +o, +hk, nz, pl, +gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      def_named(N, no, uc, sp, ds, ks, hw, w, k, x, named(ds, j, N, k, T, v, o, gi), i, t, b, f, e, j, T, v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru)

def defs_cut(n: Nat, -N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +sp: Pc.Split<N>, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Closed.in(ds, ks), -w: Mg.Rows, -defs: Ar.Tree<S.Def>, q: St.DefsOk(N, ds, w, defs, n)) -> St.DefsOk(Pc.Cuts(N, ks), Pf.filled(ds, ks), w, defs, n):
  match n q:
    case 0n _:
      Unit{}
    case 1n++p Ar.Both{l, r}:
      Ar.Both{def_cut(N, no, uc, sp, ds, ks, hw, w, U.U(p), P.At(S.Def, defs, U.U(p)), l), defs_cut(p, N, no, uc, sp, ds, ks, hw, w, defs, r)}

# The def that the core is asked for
# ----------------------------------

# the place self is that of a def of ks
type Asked<-ds: List<&2, Bk.Def>, -ks: Pc.Ks(), -self: U32> is Data:
  Asked{j: Nat, -n: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, ps: St.Placed(ds, self, j), at: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}, hn: {Th.Names.has(ks, n) == True{} : Bool}}

def meant_same(-N: Mg.Names, +sp: Pc.Split<N>, +ks: Pc.Ks(), -ds: List<&2, Bk.Def>, +k: U32, -x: S.Def, +self: U32, -i: U32, -T: Bk.Term, -v: Bk.Term, -o: Bool, +j: Nat, hk: {Mg.Names.has(N, k) == True{} : Bool}, es: {i == self : U32},
  pl: St.Placed(ds, i, j), gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>}, a: Asked<ds, ks, self>) -> I.Meant<Pc.Cuts(N, ks), k, x, self>:
  match a:
    case Asked{+j2, n, T2, v2, o2, ps, at, hn}:
      I.Meant.open{Pc.cut_no(N, sp, ks, k, hk,
        (%Equal.cong(Maybe<&2, Bk.Def>, Mg.Name, z => Pf.Got.name(z), Some{Bk.Def{n, T2, v2, o2}}, Some{Bk.Def{Mg.Names.get(N, k), T, v, o}},
            Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{n, T2, v2, o2}}, List.get(&2, Bk.Def, ds, j2), Some{Bk.Def{Mg.Names.get(N, k), T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, j2), Some{Bk.Def{n, T2, v2, o2}}, at),
              (%one_index(ds, self, j, j2, (%es : St.Placed(ds, _, j); pl), ps) : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>}; gi))) : {Th.Names.has(ks, _) == True{} : Bool}; hn)), St.shut_no(Pc.Cuts(N, ks), I.Def.open(x), Pc.shut_cut(N, sp, ks))}

def meant_if(y: Bool, -N: Mg.Names, sp: Pc.Split<N>, +ks: Pc.Ks(), -ds: List<&2, Bk.Def>, +k: U32, -x: S.Def, +self: U32, +i: U32, -t: U32, -b: U32, -f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, ey: {Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))) == y : Bool},
  -T: Bk.Term, -v: Bk.Term, -o: Bool, +j: Nat, hk: {Mg.Names.has(N, k) == True{} : Bool}, pl: St.Placed(ds, i, j), gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>}, a: Asked<ds, ks, self>)
  -> I.Meant<Pc.Cuts(N, ks), k, x, self>:
  match y:
    case False{}:
      I.Meant.other{(%Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : {Bool.and(U32.is_eq(I.Def.i(_), self), Bool.not(U32.is_zero(self))) == False{} : Bool}; ey)}
    case True{}:
      meant_same(N, sp, ks, ds, k, x, self, i, T, v, o, j, hk, Q.eq.of(i, self, K.and.l(U32.is_eq(i, self), Bool.not(U32.is_zero(self)), ey)), pl, gi, a)

# the def of the number k is not the one that is asked for, or its name is in ks
def meant(-N: Mg.Names, +uc: St.Uncut(N), +sp: Pc.Split<N>, -ds: List<&2, Bk.Def>, +ks: Pc.Ks(), -w: Mg.Rows, +k: U32, -x: S.Def, +self: U32, q: St.DefOk<N, ds, w, k, x>, a: Asked<ds, ks, self>) -> I.Meant<Pc.Cuts(N, ks), k, x, self>:
  match q:
    case St.DefOk.none{e}:
      I.Meant.other{(%Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : {Bool.and(U32.is_eq(I.Def.i(_), self), Bool.not(U32.is_zero(self))) == False{} : Bool}; I.no_place(self, U32.is_zero(self), {==}))}
    case St.DefOk.shut{sh, i, t, b, f, e, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      St.cut_open(I.Meant<Pc.Cuts(N, ks), k, x, self>, St.Shut(N), sh, St.uncut_shut(N, uc))
    case St.DefOk.out{kc, _, _}:
      St.cut_open(I.Meant<Pc.Cuts(N, ks), k, x, self>, Mg.Names.cut(N, k), kc, St.uncut_open(N, k, uc))
    case St.DefOk.some{+i, t, b, f, e, +j, T, v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      meant_if(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), N, sp, ks, ds, k, x, self, i, t, b, f, e, {==}, T, v, o, j, hk, pl, gi, a)
