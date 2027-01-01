# Link: functions of the same type take the same number of words
# ==============================================================
#
# The model compares two types by the first index of each (canon). All types of a module are
# different, so each one has its own index (canon.all). kinds: what world.bend asks of them.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/valid.bend as Vd
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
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
import ../../../../Shared/proofs/nums.bend as Nu

def Us() -> Data:
  List<&2, U32>

# Two types
# ---------

def words.eq(p: Nat, q: Nat, -c: Us(), -i: U32, -j: U32) -> {Vd.Wasm.valid.is_vals_eq(c, i, j, List.replicate(Sx.Wasm.Valtype, p, It.Width.type(True{})), List.replicate(Sx.Wasm.Valtype, q, It.Width.type(True{}))) == Nat.is_eq(p, q) : Bool}:
  match p q:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      words.eq(a, b, c, i, j)

# the type of p words of 64 bits and that of q
def wide(+p: Nat, +q: Nat, +c: Us(), +i: U32, +j: U32) -> {Vd.Wasm.valid.is_type_eq(c, i, j, It.Ty.type(It.Ty{p, True{}}), It.Ty.type(It.Ty{q, True{}})) == Nat.is_eq(p, q) : Bool}:
  +x = Vd.Wasm.valid.is_vals_eq(c, i, j, List.replicate(Sx.Wasm.Valtype, p, It.Width.type(True{})), List.replicate(Sx.Wasm.Valtype, q, It.Width.type(True{})))
  Equal.trans(Bool, Bool.and(x, True{}), x, Nat.is_eq(p, q), K.and.t(x), words.eq(p, q, c, i, j))

# and that of q numbers of 32 bits
def narrow(+p: Nat, +q: Nat, +c: Us(), +i: U32, +j: U32) -> {Vd.Wasm.valid.is_type_eq(c, i, j, It.Ty.type(It.Ty{p, True{}}), It.Ty.type(It.Ty{q, False{}})) == False{} : Bool}:
  K.and.f(Vd.Wasm.valid.is_vals_eq(c, i, j, List.replicate(Sx.Wasm.Valtype, p, It.Width.type(True{})), List.replicate(Sx.Wasm.Valtype, q, It.Width.type(False{}))))

# The first index of a type
# -------------------------

# the type of d + m words, in the types of m words, m + 1, and so on, which have the
# indices from j on
def find(n: Nat, d: Nat, +m: Nat, +j: Nat, +c: Us(), +i: U32, l: {Nat.is_lt(d, n) == True{} : Bool}) ->
  {Vd.Wasm.valid.canon.of(It.Tys.types(Mp.Types.words(n, m)), c, i, It.Ty.type(It.Ty{Nat.add(d, m), True{}}), U.U(j)) == U.U(Nat.add(d, j)) : U32}:
  match n d:
    case 0n +e:
      K.lt.zero({Vd.Wasm.valid.canon.of(Nil{}, c, i, It.Ty.type(It.Ty{Nat.add(e, m), True{}}), U.U(j)) == U.U(Nat.add(e, j)) : U32}, e, l)
    case 1n++p 0n:
      +t = It.Ty.type(It.Ty{m, True{}})
      %Equal.sym(Bool, Vd.Wasm.valid.is_type_eq(c, i, U.U(j), t, t), True{}, Equal.trans(Bool, Vd.Wasm.valid.is_type_eq(c, i, U.U(j), t, t), Nat.is_eq(m, m), True{}, wide(m, m, c, i, U.U(j)), K.eq.refl(m))) :
        {Vd.Wasm.valid.canon.if(_, U.U(j), v => Vd.Wasm.valid.canon.of(It.Tys.types(Mp.Types.words(p, 1n+m)), c, i, t, U.U(1n+j))) == U.U(j) : U32}
      {==}
    case 1n++p 1n++e:
      +t = It.Ty.type(It.Ty{1n+Nat.add(e, m), True{}})
      +u = It.Ty.type(It.Ty{m, True{}})
      %Equal.sym(Bool, Vd.Wasm.valid.is_type_eq(c, i, U.U(j), t, u), False{}, Equal.trans(Bool, Vd.Wasm.valid.is_type_eq(c, i, U.U(j), t, u), Nat.is_eq(1n+Nat.add(e, m), m), False{}, wide(1n+Nat.add(e, m), m, c, i, U.U(j)), Sa.above(e, m))) :
        {Vd.Wasm.valid.canon.if(_, U.U(j), v => Vd.Wasm.valid.canon.of(It.Tys.types(Mp.Types.words(p, 1n+m)), c, i, t, U.U(1n+j))) == U.U(1n+Nat.add(e, j)) : U32}
      %K.add.succ(e, m) : {Vd.Wasm.valid.canon.of(It.Tys.types(Mp.Types.words(p, 1n+m)), c, i, It.Ty.type(It.Ty{_, True{}}), U.U(1n+j)) == U.U(1n+Nat.add(e, j)) : U32}
      %K.add.succ(e, j) : {Vd.Wasm.valid.canon.of(It.Tys.types(Mp.Types.words(p, 1n+m)), c, i, It.Ty.type(It.Ty{Nat.add(e, 1n+m), True{}}), U.U(1n+j)) == U.U(_) : U32}
      find(p, e, 1n+m, 1n+j, c, i, l)

# in all types of a module, after those of the two exports
def own(+w: Nat, +q: Nat, +c: Us(), +i: U32, l: {Nat.is_lt(q, w) == True{} : Bool}) -> {Vd.Wasm.valid.canon.of(It.Tys.types(Mp.Types(w)), c, i, It.Ty.type(It.Ty{q, True{}}), 0) == U.U(2n+q) : U32}:
  +t = It.Ty.type(It.Ty{q, True{}})
  +rest = It.Tys.types(Mp.Types.words(w, 0n))
  %Equal.sym(Bool, Vd.Wasm.valid.is_type_eq(c, i, 0, t, It.Ty.type(It.Ty{1n, False{}})), False{}, narrow(q, 1n, c, i, 0)) :
    {Vd.Wasm.valid.canon.if(_, 0, v => Vd.Wasm.valid.canon.of(Con{It.Ty.type(It.Ty{2n, False{}}), rest}, c, i, t, 1)) == U.U(2n+q) : U32}
  %Equal.sym(Bool, Vd.Wasm.valid.is_type_eq(c, i, 1, t, It.Ty.type(It.Ty{2n, False{}})), False{}, narrow(q, 2n, c, i, 1)) :
    {Vd.Wasm.valid.canon.if(_, 1, v => Vd.Wasm.valid.canon.of(rest, c, i, t, 2)) == U.U(2n+q) : U32}
  %K.add.zero(q) : {Vd.Wasm.valid.canon.of(rest, c, i, It.Ty.type(It.Ty{_, True{}}), 2) == U.U(2n+q) : U32}
  %K.add.comm(q, 2n) : {Vd.Wasm.valid.canon.of(rest, c, i, It.Ty.type(It.Ty{Nat.add(q, 0n), True{}}), 2) == U.U(_) : U32}
  find(w, q, 0n, 2n, c, i, l)

# All indices
# -----------

# the numbers j, j + 1, and so on
def Count(n: Nat, +j: Nat) -> Us():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{U.U(j), Count(p, 1n+j)}

def canon.words(n: Nat, +m: Nat, +w: Nat, +c: Us(), +l: {Nat.is_le(Nat.add(n, m), w) == True{} : Bool}) ->
  {Vd.Wasm.valid.canon(It.Tys.types(Mp.Types.words(n, m)), It.Tys.types(Mp.Types(w)), c, U.U(2n+m)) == List.append(&2, U32, c, Count(n, 2n+m)) : Us()}:
  match n:
    case 0n:
      Equal.sym(Us(), List.append(&2, U32, c, Nil{}), c, K.app.nil(U32, c))
    case 1n++p:
      +x = U.U(2n+m)
      +all = It.Tys.types(Mp.Types(w))
      %Equal.sym(U32, Vd.Wasm.valid.canon.of(all, c, x, It.Ty.type(It.Ty{m, True{}}), 0), x, own(w, m, c, x, K.le.lt(m, w, K.le.trans(1n+m, 1n+Nat.add(p, m), w, (%K.add.comm(m, p) : {Nat.is_le(1n+m, 1n+_) == True{} : Bool}; K.le.add(m, p) : {Nat.is_le(1n+m, 1n+Nat.add(p, m)) == True{} : Bool}), l)))) :
        {Vd.Wasm.valid.canon(It.Tys.types(Mp.Types.words(p, 1n+m)), all, List.append(&2, U32, c, [_]), U.U(3n+m)) == List.append(&2, U32, c, Con{x, Count(p, 3n+m)}) : Us()}
      Equal.trans(Us(), Vd.Wasm.valid.canon(It.Tys.types(Mp.Types.words(p, 1n+m)), all, List.append(&2, U32, c, [x]), U.U(3n+m)), List.append(&2, U32, List.append(&2, U32, c, [x]), Count(p, 3n+m)), List.append(&2, U32, c, Con{x, Count(p, 3n+m)}),
        canon.words(p, 1n+m, w, List.append(&2, U32, c, [x]), (%Equal.sym(Nat, Nat.add(p, 1n+m), 1n+Nat.add(p, m), K.add.succ(p, m)) : {Nat.is_le(_, w) == True{} : Bool}; l : {Nat.is_le(Nat.add(p, 1n+m), w) == True{} : Bool})), K.app.assoc(U32, c, [x], Count(p, 3n+m)))

def canon.all(+w: Nat) -> {Vd.Wasm.valid.canon(It.Tys.types(Mp.Types(w)), It.Tys.types(Mp.Types(w)), Nil{}, 0) == Count(2n+w, 0n) : Us()}:
  canon.words(w, 0n, w, [0, 1], (%Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : {Nat.is_le(_, w) == True{} : Bool}; K.le.refl(w) : {Nat.is_le(Nat.add(w, 0n), w) == True{} : Bool}))

def count.get(n: Nat, i: Nat, +j: Nat, l: {Nat.is_lt(i, n) == True{} : Bool}) -> {List.get(&2, U32, Count(n, j), i) == Some{U.U(Nat.add(i, j))} : Maybe<&2, U32>}:
  match n i:
    case 0n +d:
      K.lt.zero({List.get(&2, U32, Nil{}, d) == Some{U.U(Nat.add(d, j))} : Maybe<&2, U32>}, d, l)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n++d:
      %K.add.succ(d, j) : {List.get(&2, U32, Count(p, 1n+j), d) == Some{U.U(_)} : Maybe<&2, U32>}
      count.get(p, d, 1n+j, l)

# the type of k words has its own index
def index(+w: Nat, +k: Nat, +hw: {N.fits(Nu.n32(), 2n+w) == True{} : Bool}, +l: {Nat.is_lt(k, w) == True{} : Bool}) -> {Ex.Wasm.at(U32, Count(2n+w, 0n), Em.Type.words(k)) == Some{U.U(2n+k)} : Maybe<&2, U32>}:
  %Equal.sym(U32, Em.Type.words(k), U.U(2n+k), Fi.type.nat(k)) : {Ex.Wasm.at(U32, Count(2n+w, 0n), _) == Some{U.U(2n+k)} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Ex.Wasm.at(U32, Count(2n+w, 0n), U.U(2n+k)), List.get(&2, U32, Count(2n+w, 0n), 2n+k), Some{U.U(2n+k)}, I.at(U32, Count(2n+w, 0n), 2n+k, N.fits.le(Nu.n32(), 2n+k, 2n+w, K.lt.weak(k, w, l), hw)),
    (%K.add.zero(2n+k) : {List.get(&2, U32, Count(2n+w, 0n), 2n+k) == Some{U.U(_)} : Maybe<&2, U32>}; count.get(2n+w, 2n+k, 0n, l) : {List.get(&2, U32, Count(2n+w, 0n), 2n+k) == Some{U.U(2n+k)} : Maybe<&2, U32>}))

def eq.nat(+a: Nat, +b: Nat, +ha: {N.fits(Nu.n32(), a) == True{} : Bool}, +hb: {N.fits(Nu.n32(), b) == True{} : Bool}) -> {U32.is_eq(U.U(a), U.U(b)) == Nat.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(U.U(a), U.U(b)), Nat.cmp(a, b), U.cmp(a, b, ha, hb))

# Functions
# ---------

# the module with the functions gs
def Fx(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, lim: Word(Nu.n64()), bits: List<&2, Bool>) -> Ex.Wasm.Fixed:
  In.Fx(Mp.Mod(w, gs, a, r, ns), lim, bits)

def arity(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, -lim: Word(Nu.n64()), -bits: List<&2, Bool>, +k: Nat, +m: Nat, +hw: {N.fits(Nu.n32(), 2n+w) == True{} : Bool}, +hk: {Nat.is_lt(k, w) == True{} : Bool}, +hm: {Nat.is_lt(m, w) == True{} : Bool}) ->
  Wl.Arity(Fx(w, gs, a, r, ns, lim, bits), k, m):
  +all = It.Tys.types(Mp.Types(w))
  %Equal.sym(Us(), Vd.Wasm.valid.canon(all, all, Nil{}, 0), Count(2n+w, 0n), canon.all(w)) : {Ex.Wasm.is_same(_, Em.Type.words(k), Em.Type.words(m)) == Nat.is_eq(k, m) : Bool}
  %Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, Count(2n+w, 0n), Em.Type.words(k)), Some{U.U(2n+k)}, index(w, k, hw, hk)) : {Ex.Wasm.is_same.of(_, Ex.Wasm.at(U32, Count(2n+w, 0n), Em.Type.words(m))) == Nat.is_eq(k, m) : Bool}
  %Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, Count(2n+w, 0n), Em.Type.words(m)), Some{U.U(2n+m)}, index(w, m, hw, hm)) : {Ex.Wasm.is_same.of(Some{U.U(2n+k)}, _) == Nat.is_eq(k, m) : Bool}
  eq.nat(2n+k, 2n+m, N.fits.le(Nu.n32(), 2n+k, 2n+w, K.lt.weak(k, w, hk), hw), N.fits.le(Nu.n32(), 2n+m, 2n+w, K.lt.weak(m, w, hm), hw))

def upto(d: Nat, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, -lim: Word(Nu.n64()), -bits: List<&2, Bool>, +k: Nat, +m: Nat, +hw: {N.fits(Nu.n32(), 2n+w) == True{} : Bool}, +hk: {Nat.is_lt(k, w) == True{} : Bool}, +hm: {Nat.is_lt(Nat.add(d, m), w) == True{} : Bool}) ->
  Wl.Upto(d, Fx(w, gs, a, r, ns, lim, bits), k, m):
  match d:
    case 0n:
      arity(w, gs, a, r, ns, lim, bits, k, m, hw, hk, hm)
    case 1n++e:
      (arity(w, gs, a, r, ns, lim, bits, k, m, hw, hk, K.le.lt(m, w, K.le.trans(1n+m, 1n+Nat.add(1n+e, m), w, (%K.add.comm(m, 1n+e) : {Nat.is_le(1n+m, 1n+_) == True{} : Bool}; K.le.add(m, 1n+e) : {Nat.is_le(1n+m, 1n+Nat.add(1n+e, m)) == True{} : Bool}), K.lt.le(Nat.add(1n+e, m), w, hm)))),
        upto(e, w, gs, a, r, ns, lim, bits, k, 1n+m, hw, hk, (%Equal.sym(Nat, Nat.add(e, 1n+m), 1n+Nat.add(e, m), K.add.succ(e, m)) : {Nat.is_lt(_, w) == True{} : Bool}; hm : {Nat.is_lt(Nat.add(e, 1n+m), w) == True{} : Bool})))

# the functions fs take fewer than w words
def kinds(fs: List<&2, Nt.Fun>, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, -lim: Word(Nu.n64()), -bits: List<&2, Bool>, +k: Nat, +hw: {N.fits(Nu.n32(), 2n+w) == True{} : Bool}, +hk: {Nat.is_lt(k, w) == True{} : Bool}, +hb: {Fi.Below(fs, w) == True{} : Bool}) ->
  Wl.Kinds(fs, Fx(w, gs, a, r, ns, lim, bits), k):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{_, +m, _}, +rest}:
      (upto(m, w, gs, a, r, ns, lim, bits, k, 0n, hw, hk, (%Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)) : {Nat.is_lt(_, w) == True{} : Bool}; K.and.l(Nat.is_lt(m, w), Fi.Below(rest, w), hb) : {Nat.is_lt(Nat.add(m, 0n), w) == True{} : Bool})),
        kinds(rest, w, gs, a, r, ns, lim, bits, k, hw, hk, K.and.r(Nat.is_lt(m, w), Fi.Below(rest, w), hb)))
