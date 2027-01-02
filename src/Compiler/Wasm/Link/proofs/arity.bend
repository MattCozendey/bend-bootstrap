# Link: functions of the same type take the same number of words
# ==============================================================
#
# The model compares two types by the first index of each (canon). All types of a module are
# different, so each one has its own index (canon.all). kinds: what world.bend asks of them.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/valid.bend as Vd
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/inst.bend as In
import ./fits.bend as Fi
import ./state.bend as Sa
import ./world.bend as Wl

def Us() -> Data:
  List<&2, U32>

# Two types
# ---------

def words.eq(p: Nat, q: Nat, -c: Us(), -i: U32, -j: U32) -> {Vd.Wasm.valid.is_vals_eq(c, i, j, List.replicate(Sx.Wasm.Valtype, p, It.Width.type(True{})), List.replicate(Sx.Wasm.Valtype, q, It.Width.type(True{}))) == Nat.is_eq(p, q) : Bool}:
  match p q:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+a 1n+b:
      words.eq(a, b, c, i, j)

# the type of p words of 64 bits and that of q
def wide(+p: Nat, +q: Nat, +c: Us(), +i: U32, +j: U32) -> {Vd.Wasm.valid.is_type_eq(c, i, j, It.Ty.type(It.Ty{p, True{}}), It.Ty.type(It.Ty{q, True{}})) == Nat.is_eq(p, q) : Bool}:
  +x = Vd.Wasm.valid.is_vals_eq(c, i, j, List.replicate(Sx.Wasm.Valtype, p, It.Width.type(True{})), List.replicate(Sx.Wasm.Valtype, q, It.Width.type(True{})))
  %words.eq(p, q, c, i, j) : {Bool.and(x, True{}) == _ : Bool}
  K.and.t(x)

# and that of q numbers of 32 bits
def narrow(+p: Nat, +q: Nat, +c: Us(), +i: U32, +j: U32) -> K.No(Vd.Wasm.valid.is_type_eq(c, i, j, It.Ty.type(It.Ty{p, True{}}), It.Ty.type(It.Ty{q, False{}}))):
  K.and.f(Vd.Wasm.valid.is_vals_eq(c, i, j, List.replicate(Sx.Wasm.Valtype, p, It.Width.type(True{})), List.replicate(Sx.Wasm.Valtype, q, It.Width.type(False{}))))

# The first index of a type
# -------------------------

# the type of d + m words, in the types of m words, m + 1, and so on, which have the
# indices from j on
def find(n: Nat, d: Nat, +m: Nat, +j: Nat, +c: Us(), +i: U32, l: K.Yes(Nat.is_lt(d, n))) ->
  {Vd.Wasm.valid.canon.of(It.Tys.types(Mp.Types.words(n, m)), c, i, It.Ty.type(It.Ty{Nat.add(d, m), True{}}), U.U(j)) == U.U(Nat.add(d, j)) : U32}:
  match n d:
    case 0n +e:
      K.lt.zero({Vd.Wasm.valid.canon.of(Nil{}, c, i, It.Ty.type(It.Ty{Nat.add(e, m), True{}}), U.U(j)) == U.U(Nat.add(e, j)) : U32}, e, l)
    case 1n++p 0n:
      +t = It.Ty.type(It.Ty{m, True{}})
      -t1 = Vd.Wasm.valid.is_type_eq(c, i, U.U(j), t, t)
      %Equal.sym(Bool, t1, True{}, (%K.eq.refl(m) : {t1 == _ : Bool}; wide(m, m, c, i, U.U(j)))) :
        {Vd.Wasm.valid.canon.if(_, U.U(j), v => Vd.Wasm.valid.canon.of(It.Tys.types(Mp.Types.words(p, 1n+m)), c, i, t, U.U(1n+j))) == U.U(j) : U32}
      {==}
    case 1n++p 1n++e:
      -t2 = It.Tys.types(Mp.Types.words(p, 1n+m))
      +t = It.Ty.type(It.Ty{1n+Nat.add(e, m), True{}})
      +u = It.Ty.type(It.Ty{m, True{}})
      -t3 = Vd.Wasm.valid.is_type_eq(c, i, U.U(j), t, u)
      %Equal.sym(Bool, t3, False{}, (%Sa.above(e, m) : {t3 == _ : Bool}; wide(1n+Nat.add(e, m), m, c, i, U.U(j)))) :
        {Vd.Wasm.valid.canon.if(_, U.U(j), v => Vd.Wasm.valid.canon.of(t2, c, i, t, U.U(1n+j))) == U.U(1n+Nat.add(e, j)) : U32}
      %K.add.succ(e, m) : {Vd.Wasm.valid.canon.of(t2, c, i, It.Ty.type(It.Ty{_, True{}}), U.U(1n+j)) == U.U(1n+Nat.add(e, j)) : U32}
      %K.add.succ(e, j) : {Vd.Wasm.valid.canon.of(t2, c, i, It.Ty.type(It.Ty{Nat.add(e, 1n+m), True{}}), U.U(1n+j)) == U.U(_) : U32}
      find(p, e, 1n+m, 1n+j, c, i, l)

# All indices
# -----------

# the numbers j, j + 1, and so on
def Count(n: Nat, +j: Nat) -> Us():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{U.U(j), Count(p, 1n+j)}

def canon.words(n: Nat, +m: Nat, +w: Nat, +c: Us(), +l: K.Yes.of6(n, m, w)) ->
  {Vd.Wasm.valid.canon(It.Tys.types(Mp.Types.words(n, m)), It.Tys.types(Mp.Types(w)), c, U.U(2n+m)) == List.append(&2, U32, c, Count(n, 2n+m)) : Us()}:
  match n:
    case 0n:
      Equal.sym(Us(), List.append(&2, U32, c, Nil{}), c, K.app.nil(U32, c))
    case 1n++p:
      +x = U.U(2n+m)
      +all = It.Tys.types(Mp.Types(w))
      %Equal.sym(U32, Vd.Wasm.valid.canon.of(all, c, x, It.Ty.type(It.Ty{m, True{}}), 0), x, (+t = It.Ty.type(It.Ty{m, True{}}); +rest = It.Tys.types(Mp.Types.words(w, 0n)); %Equal.sym(Bool, Vd.Wasm.valid.is_type_eq(c, x, 0, t, It.Ty.type(It.Ty{1n, False{}})), False{}, narrow(m, 1n, c, x, 0)) : {Vd.Wasm.valid.canon.if(_, 0, v => Vd.Wasm.valid.canon.of(Con{It.Ty.type(It.Ty{2n, False{}}), rest}, c, x, t, 1)) == U.U(2n+m) : U32}; %Equal.sym(Bool, Vd.Wasm.valid.is_type_eq(c, x, 1, t, It.Ty.type(It.Ty{2n, False{}})), False{}, narrow(m, 2n, c, x, 1)) : {Vd.Wasm.valid.canon.if(_, 1, v => Vd.Wasm.valid.canon.of(rest, c, x, t, 2)) == U.U(2n+m) : U32}; %K.add.zero(m) : {Vd.Wasm.valid.canon.of(rest, c, x, It.Ty.type(It.Ty{_, True{}}), 2) == U.U(2n+m) : U32}; %K.add.comm(m, 2n) : {Vd.Wasm.valid.canon.of(rest, c, x, It.Ty.type(It.Ty{Nat.add(m, 0n), True{}}), 2) == U.U(_) : U32}; find(w, m, 0n, 2n, c, x, K.le.lt(m, w, K.le.trans(1n+m, 1n+Nat.add(p, m), w, (%K.add.comm(m, p) : K.Yes(Nat.is_le(1n+m, 1n+_)); K.le.add(m, p) : K.Yes(Nat.is_le(1n+m, 1n+Nat.add(p, m)))), l))))) :
        {Vd.Wasm.valid.canon(It.Tys.types(Mp.Types.words(p, 1n+m)), all, List.append(&2, U32, c, [_]), U.U(3n+m)) == List.append(&2, U32, c, Con{x, Count(p, 3n+m)}) : Us()}
      %K.app.assoc(U32, c, [x], Count(p, 3n+m)) : {Vd.Wasm.valid.canon(It.Tys.types(Mp.Types.words(p, 1n+m)), all, List.append(&2, U32, c, [x]), U.U(3n+m)) == _ : Us()}
      canon.words(p, 1n+m, w, List.append(&2, U32, c, [x]), (%Equal.sym(Nat, Nat.add(p, 1n+m), 1n+Nat.add(p, m), K.add.succ(p, m)) : K.Yes(Nat.is_le(_, w)); l : K.Yes(Nat.is_le(Nat.add(p, 1n+m), w))))

def count.get(n: Nat, i: Nat, +j: Nat, l: K.Yes(Nat.is_lt(i, n))) -> {List.get(&2, U32, Count(n, j), i) == Some{U.U(Nat.add(i, j))} : Maybe<&2, U32>}:
  match n i:
    case 0n +d:
      K.lt.zero({List.get(&2, U32, Nil{}, d) == Some{U.U(Nat.add(d, j))} : Maybe<&2, U32>}, d, l)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n++d:
      %K.add.succ(d, j) : {List.get(&2, U32, Count(p, 1n+j), d) == Some{U.U(_)} : Maybe<&2, U32>}
      count.get(p, d, 1n+j, l)

# the type of k words has its own index
def index(+w: Nat, +k: Nat, +hw: K.Yes(N.fits(32n, 2n+w)), +l: K.Yes(Nat.is_lt(k, w))) -> {Ex.Wasm.at(U32, Count(2n+w, 0n), Em.Type.words(k)) == Some{U.U(2n+k)} : Maybe<&2, U32>}:
  +t2 = Count(2n+w, 0n)
  -t1 = List.get(&2, U32, t2, 2n+k)
  %Equal.sym(U32, Em.Type.words(k), U.U(2n+k), Fi.type.nat(k)) : {Ex.Wasm.at(U32, t2, _) == Some{U.U(2n+k)} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Ex.Wasm.at(U32, t2, U.U(2n+k)), t1, Some{U.U(2n+k)}, I.at(U32, t2, 2n+k, N.fits.le(32n, 2n+k, 2n+w, K.lt.weak(k, w, l), hw)),
    (%K.add.zero(2n+k) : {t1 == Some{U.U(_)} : Maybe<&2, U32>}; count.get(2n+w, 2n+k, 0n, l) : {t1 == Some{U.U(2n+k)} : Maybe<&2, U32>}))

# Functions
# ---------

# the module with the functions gs
def Fx(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, lim: Word(64n), bits: List<&2, Bool>) -> Ex.Wasm.Fixed:
  In.Fx(Mp.Mod(w, gs, a, r, ns), lim, bits)

def arity(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, -lim: Word(64n), -bits: List<&2, Bool>, +k: Nat, +m: Nat, +hw: K.Yes(N.fits(32n, 2n+w)), +hk: K.Yes(Nat.is_lt(k, w)), +hm: K.Yes(Nat.is_lt(m, w))) ->
  Wl.Arity(Fx(w, gs, a, r, ns, lim, bits), k, m):
  -t1 = Ex.Wasm.at(U32, Count(2n+w, 0n), Em.Type.words(m))
  +all = It.Tys.types(Mp.Types(w))
  %Equal.sym(Us(), Vd.Wasm.valid.canon(all, all, Nil{}, 0), Count(2n+w, 0n), canon.words(w, 0n, w, [0, 1], (%Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : K.Yes(Nat.is_le(_, w)); K.le.refl(w) : K.Yes(Nat.is_le(Nat.add(w, 0n), w))))) : {Ex.Wasm.is_same(_, Em.Type.words(k), Em.Type.words(m)) == Nat.is_eq(k, m) : Bool}
  %Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, Count(2n+w, 0n), Em.Type.words(k)), Some{U.U(2n+k)}, index(w, k, hw, hk)) : {Ex.Wasm.is_same.of(_, t1) == Nat.is_eq(k, m) : Bool}
  %Equal.sym(Maybe<&2, U32>, t1, Some{U.U(2n+m)}, index(w, m, hw, hm)) : {Ex.Wasm.is_same.of(Some{U.U(2n+k)}, _) == Nat.is_eq(k, m) : Bool}
  %U.cmp(2n+k, 2n+m, N.fits.le(32n, 2n+k, 2n+w, K.lt.weak(k, w, hk), hw), N.fits.le(32n, 2n+m, 2n+w, K.lt.weak(m, w, hm), hw)) : {Cmp.is_eq(U32.cmp(U.U(2n+k), U.U(2n+m))) == Cmp.is_eq(_) : Bool}
  {==}

def upto(d: Nat, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, -lim: Word(64n), -bits: List<&2, Bool>, +k: Nat, +m: Nat, +hw: K.Yes(N.fits(32n, 2n+w)), +hk: K.Yes(Nat.is_lt(k, w)), +hm: K.Yes(Nat.is_lt(Nat.add(d, m), w))) ->
  Wl.Upto(d, Fx(w, gs, a, r, ns, lim, bits), k, m):
  match d:
    case 0n:
      arity(w, gs, a, r, ns, lim, bits, k, m, hw, hk, hm)
    case 1n++e:
      (arity(w, gs, a, r, ns, lim, bits, k, m, hw, hk, K.le.lt(m, w, K.le.trans(1n+m, 1n+Nat.add(1n+e, m), w, (%K.add.comm(m, 1n+e) : K.Yes(Nat.is_le(1n+m, 1n+_)); K.le.add(m, 1n+e) : K.Yes(Nat.is_le(1n+m, 1n+Nat.add(1n+e, m)))), K.lt.le(Nat.add(1n+e, m), w, hm)))),
        upto(e, w, gs, a, r, ns, lim, bits, k, 1n+m, hw, hk, (%Equal.sym(Nat, Nat.add(e, 1n+m), 1n+Nat.add(e, m), K.add.succ(e, m)) : K.Yes(Nat.is_lt(_, w)); hm : K.Yes(Nat.is_lt(Nat.add(e, 1n+m), w)))))

# the functions fs take fewer than w words
def kinds(fs: List<&2, Nt.Fun>, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, -lim: Word(64n), -bits: List<&2, Bool>, +k: Nat, +hw: K.Yes(N.fits(32n, 2n+w)), +hk: K.Yes(Nat.is_lt(k, w)), +hb: K.Yes(Fi.Below(fs, w))) ->
  Wl.Kinds(fs, Fx(w, gs, a, r, ns, lim, bits), k):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{_, +m, _}, +rest}:
      (upto(m, w, gs, a, r, ns, lim, bits, k, 0n, hw, hk, (%Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)) : K.Yes(Nat.is_lt(_, w)); K.and.l(Nat.is_lt(m, w), Fi.Below(rest, w), hb) : K.Yes(Nat.is_lt(Nat.add(m, 0n), w)))),
        kinds(rest, w, gs, a, r, ns, lim, bits, k, hw, hk, K.and.r(Nat.is_lt(m, w), Fi.Below(rest, w), hb)))
