# A successful Native operation returns the computed word unchanged, with a witness
# that it fits. Both linkers need the same result before proving their machine steps.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/view.bend as Nv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu

def take(b: Bool, -v: Nt.Wd, -w: Nt.Wd, e: {Nt.Op.fit(b, v) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}), w, e)

def ok(+b: Bool, +v: Nt.Wd, +w: Nt.Wd, e: {Nt.Op.fit(b, v) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({b == True{} : Bool}, {v == w : Nt.Wd}):
  +t = take(b, v, w, e)
  (K.p2.fst({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, t),
   K.some.inj(Nt.Wd, v, w, K.p2.snd({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, t)))

def cond(+b: Bool, -v: Nt.Wd, -w: Nt.Wd, e: {Nt.Op.fit(b, v) == Some{w} : Maybe<&2, Nt.Wd>}) -> {b == True{} : Bool}:
  K.p2.fst({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, take(b, v, w, e))

def kept(b: Bool, -v: Nt.Wd, -w: Nt.Wd, e: {Nt.Op.fit(b, v) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}:
  K.p2.snd({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, take(b, v, w, e))

def same(v: Nt.Wd, -w: Nt.Wd, e: {Nt.Wd.fit(v) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}:
  match v:
    case Nt.Wd.ptr{+t, +d, +a, +u}: kept(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, w, e)
    case Nt.Wd.ctor{_}: e
    case Nt.Wd.odd{_}: e
    case Nt.Wd.lab{_}: e
    case Nt.Wd.rfl{}: e
    case Nt.Wd.opq{}: e
    case Nt.Wd.nil{}: e
    case Nt.Wd.nat{+c}: kept(Nt.Nat.fits(c), Nt.Wd.nat{c}, w, e)
    case Nt.Wd.word{+c, +x0}: kept(Nat.is_le(c, Nu.n32()), Nt.Wd.word{c, x0}, w, e)
    case Nt.Wd.u32{_}: e
    case Nt.Wd.fun{_}: e
    case Nt.Wd.exp{_}: e
    case Nt.Wd.none{}: e
    case Nt.Wd.hdr{_, _}: e
    case Nt.Wd.fwd{+a}: kept(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, w, e)
    case Nt.Wd.adr{+a}: kept(Nt.Nat.fits(a), Nt.Wd.adr{a}, w, e)
    case Nt.Wd.num{+c}: kept(Nt.Nat.fits(c), Nt.Wd.num{c}, w, e)
    case Nt.Wd.slot{+a, +c}: kept(Nt.Nat.fits8(a) && Nt.Nat.fits(c), Nt.Wd.slot{a, c}, w, e)
    case Nt.Wd.raw{_}: e
    case Nt.Wd.flat{_, _}: e
    case Nt.Wd.arr{+ax, +sx, +kx, +u}: kept(Nt.Nat.fits8(ax) && Nt.Flat.fits(sx, kx), Nt.Wd.arr{ax, sx, kx, u}, w, e)

def eq(+v: Nt.Wd, +w: Nt.Wd, e: {Nt.Wd.fit(v) == Some{w} : Maybe<&2, Nt.Wd>}) -> {v == w : Nt.Wd}:
  K.some.inj(Nt.Wd, v, w, same(v, w, e))

def calc.if(c: Maybe<&2, Nt.Wd>, +w: Nt.Wd, e: {Maybe.bind(&2, Nt.Wd, Nt.Wd, c, x => Nt.Wd.fit(x)) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({c == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}):
  match c:
    case Some{+v}:
      +ee = {e : {Nt.Wd.fit(v) == Some{w} : Maybe<&2, Nt.Wd>}}
      +s = {same(v, w, ee) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      (s, (%K.some.inj(Nt.Wd, v, w, s) : {Nt.Wd.fit(_) == Some{w} : Maybe<&2, Nt.Wd>}; ee : {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}))
    case None{}:
      K.none.some(Nt.Wd, K.P2({None{} == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}), w, e)

def calc(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, e: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}):
  calc.if(Nt.Op.calc(o, x, y), w, e)

def nat(+a: Nat, h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.Wd.fit(Nt.Wd.nat{a}) == Some{Nt.Wd.nat{a}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Nat.fits(a), True{}, h) : {Nt.Op.fit(_, Nt.Wd.nat{a}) == Some{Nt.Wd.nat{a}} : Maybe<&2, Nt.Wd>}
  {==}

def word(+c: Nat, +w: Word(c), h: {Nat.is_le(c, Nu.n32()) == True{} : Bool}) -> {Nt.Wd.fit(Nt.Wd.word{c, w}) == Some{Nt.Wd.word{c, w}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nat.is_le(c, Nu.n32()), True{}, h) : {Nt.Op.fit(_, Nt.Wd.word{c, w}) == Some{Nt.Wd.word{c, w}} : Maybe<&2, Nt.Wd>}
  {==}

def with_u.self(w: Nt.Wd) -> {Nt.Wd.with_u(w, Nt.Wd.u(w)) == w : Nt.Wd}:
  Nv.wd.u_elim(u => {Nt.Wd.with_u(u, Nt.Wd.u(u)) == u : Nt.Wd}, w,
    _ => _ => _ => _ => {==}, _ => _ => _ => _ => {==},
    +x => +hu => hw => (%Equal.sym(Bool, Nt.Wd.u(x), False{}, hu) : {Nt.Wd.with_u(x, _) == x : Nt.Wd}; hw(False{})))

def raw.no(o: Nt.Test) -> {Nt.Test.is_ok(o, Nt.Sort.raw{}) == False{} : Bool}:
  Nv.test.eq(Bool, o, t => Nt.Test.is_ok(t, Nt.Sort.raw{}), _ => False{}, {==})

def count.eq(c: Bool, +i: Nat, +j: Nat, -b: Bool, e: {Nt.Test.count.if(c, i, j) == Some{b} : Maybe<&2, Bool>}) -> {Nat.is_eq(i, j) == b : Bool}:
  match c:
    case True{}:
      K.some.inj(Bool, Nat.is_eq(i, j), b, e)
    case False{}:
      K.none.some(Bool, {Nat.is_eq(i, j) == b : Bool}, b, e)
