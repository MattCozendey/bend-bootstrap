# Link: the module of a source is that of a linked program
# ========================================================
#
# From the laws of ../numbers.bend. Mod: the program that the linker makes of a source, as the
# proofs see it (slots.bend). good: it is one of the functions of the source; bytes: its module
# is the one that the linker writes.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/module.bend as M
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./object.bend as Oj
import ./slots.bend as Sl
import ./fits.bend as Fi
import ./valid.bend as Va
import ./fine.bend as Fn
import ./num_known.bend as Kn
import ./homes.bend as Hm
import ./homes_find.bend as Fd
import ./laid.bend as La
import ./laid_good.bend as Lg
import ./laid_bytes.bend as Lb

def Bs() -> Data:
  List<&2, Word(8n)>

def Funs() -> Data:
  List<&2, Nt.Fun>

# The program of a source
# -----------------------

# the runtime rs, with the functions ss that start the program
def Gs(+rs: Funs(), +ss: Funs()) -> Funs():
  List.append(&2, Nt.Fun, rs, ss)

def All(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>) -> Funs():
  Nt.Parts.funs(Lg.Parts(Gs(rs, ss), ps))

def Rt(+rs: Funs(), +ss: Funs()) -> Ob.Obj:
  Lk.Runtime.with(Ob.Obj.of(rs), ss)

# l: what the linker makes of it
def Nums(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +l: Lk.Linked) -> Nu.Nums:
  Nu.Nums{Rt(rs, ss), Ls.Parts.objs(ps), l}

def Names(+nb: La.Ns(), +l: Lk.Linked) -> Bs():
  By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))

# nb: the functions of l; k: it has the types of the functions of fewer than k words
def Mod(+rs: Funs(), +ss: Funs(), +ps: List<&2, Nt.Part>, +l: Lk.Linked, +nb: La.Ns(), +k: Nat) -> Sl.Linked:
  +a = List.length(&2, Nt.Fun, Gs(rs, ss))
  Sl.Linked{La.Slots.of(nb, Fd.All(rs, ss, ps)), Nums(rs, ss, ps, l), k, a, 1n+a, Names(nb, l)}

# The laws of the numbers
# -----------------------

# nb and the names of l are small enough. Bend must not unfold l: small.of has the words of
# the law
def Small(+nb: La.Ns(), +l: Lk.Linked) -> Data:
  K.P2({N.fits(27n, List.length(&2, Nb.Slot, nb)) == True{} : Bool}, K.P2({N.fits(32n, 5n+Nb.Slots.size(nb)) == True{} : Bool}, K.P2({N.fits(32n, 11n+F.len(Names(nb, l))) == True{} : Bool}, {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool})))

def small.of(+nb: La.Ns(), +l: Lk.Linked, h: {N.fits(27n, List.length(&2, Nb.Slot, nb)) == True{} : Bool} & {N.fits(32n, Nat.add(5n, Nb.Slots.size(nb))) == True{} : Bool} &
  {N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nb.Slots.count(nb), Nb.Slots.named(nb, l))))) == True{} : Bool} & {U32.is_lt(Nb.Slots.top(nb, 0), 32768) == True{} : Bool}) -> Small(nb, l):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def fits.at(+l: Lk.Linked, +m: Lk.Linked, e: {l == m : Lk.Linked}, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {Lk.Linked.fits(m) == True{} : Bool}:
  %e : {Lk.Linked.fits(_) == True{} : Bool}
  h

def small(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  Small(nb, l):
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : Small(_, l)
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : Small(Nb.Linked.slots(_), _)
  small.of(Nb.Linked.slots(Nb.Parts.linked(rt, ps)), Nb.Parts.linked(rt, ps), Nb.a_module_that_fits_is_small(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits)))

def module(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  {Lk.Linked.bytes(l) == Nb.Slots.module(nb, rt, ps, l) : Bs()}:
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : {Lk.Linked.bytes(l) == Nb.Slots.module(_, rt, ps, l) : Bs()}
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : {Lk.Linked.bytes(_) == Nb.Slots.module(Nb.Linked.slots(_), rt, ps, _) : Bs()}
  Nb.the_module_is_its_functions(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits))

def known(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +nb: La.Ns(), +el: {l == Nb.Parts.linked(rt, ps) : Lk.Linked}, en: {nb == Nb.Linked.slots(l) : La.Ns()}, +new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(l) == True{} : Bool}) ->
  Kn.Slots.known(nb, Nu.Homes(rt, ps)):
  %Equal.sym(La.Ns(), nb, Nb.Linked.slots(l), en) : Kn.Slots.known(_, Nu.Homes(rt, ps))
  %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : Kn.Slots.known(Nb.Linked.slots(_), Nu.Homes(rt, ps))
  Kn.slots.known(rt, ps, new, fits.at(l, Nb.Parts.linked(rt, ps), el, fits))

# How many words a function takes
# -------------------------------

# each function of ds takes fewer than k words; 1 + k: the largest type
def below(ds: Funs(), +fs: Funs(), +dp: List<&2, Nat>, +nb: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +k: Nat, +a: Lb.All(nb, hs, rt, ps, l), +et: {1n+k == U32.to_nat(Nb.Slots.top(nb, 0)) : Nat},
  p: Sl.Placed(ds, La.Slots.of(nb, hs), Nu.Nums{rt, ps, l}), +v: {Nt.Fun.all_valid(ds, fs, dp) == True{} : Bool}) -> {Fi.Below(ds, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +m, +c}, +rest}:
      (e, more) = p
      +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
      +b1 = Nat.is_lt(m, Nt.Fun.limit())
      +b2 = Nt.Ins.is_valid(c, m, fs, dp, Nt.Fn.depth(f, dp))
      +b3 = Nt.Fun.all_valid(rest, fs, dp)
      +hm = {K.lt.weak(m, Nt.Fun.limit(), K.and.l(b1, b2, K.and.l(b1 && b2, b3, v))) : {Nat.is_le(m, Nt.Fun.limit()) == True{} : Bool}}
      +q = {Lb.type.le(nb, Sl.Num(n, f), 0, Sl.Slot.fun{Nt.Fun{f, m, c}}, hs, rt, ps, l, a, e) : {Nat.is_le(U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))), U32.to_nat(Nb.Slots.top(nb, 0))) == True{} : Bool}}
      +w = {Equal.trans(Nat, U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))), U32.to_nat(U32.from_nat(2n+m)), 2n+m,
        Equal.cong(U32, Nat, x => U32.to_nat(x), Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c})), U32.from_nat(2n+m), Equal.trans(U32, Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c})), Em.Type.words(m), U32.from_nat(2n+m), Va.put.type(f, m, c), Fi.type.nat(m))),
        I.to.from(2n+m, N.fits.le(32n, 2n+m, 2n+Nt.Fun.limit(), hm, Va.limit.fits()))) : {U32.to_nat(Va.Body.t(Em.Fun.put(Nt.Fun{f, m, c}))) == 2n+m : Nat}}
      K.and.i(Nat.is_lt(m, k), Fi.Below(rest, k),
        K.le.lt(m, k, (%Equal.sym(Nat, 1n+k, U32.to_nat(Nb.Slots.top(nb, 0)), et) : {Nat.is_le(2n+m, _) == True{} : Bool}; %w : {Nat.is_le(_, U32.to_nat(Nb.Slots.top(nb, 0))) == True{} : Bool}; q : {Nat.is_le(2n+m, 1n+k) == True{} : Bool})),
        below(rest, fs, dp, nb, hs, rt, ps, l, k, a, et, more, K.and.r(b1 && b2, b3, v)))
