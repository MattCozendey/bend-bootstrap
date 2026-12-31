# The store of the linker while a turn goes on
# ============================================
#
# St says all that holds of the store after each step of a turn: it is the row cs, with its table, its names, its callers and
# its marks. xs and m0 are the pieces and the names at the start of the turn. q: the name whose callers wait, while a function moves.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cell_table.bend as Ce
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./marks.bend as Mk
import ./marks_row.bend as Mr
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./sites.bend as Si
import ./trace.bend as Tc

# Each mark stands at its index
# -----------------------------

type Path<-js: Cl.Tr()> is Data:
  Path.none{e: {Bt.BitTree.none{} == js : Cl.Tr()}}
  Path.put{t: Cl.Tr(), x: Rl.Fragment, prev: Path<t>, e: {P.Put(x, t) == js : Cl.Tr()}}
  Path.join{t: Cl.Tr(), names: R.Names(), cl: Rl.Callers(), cs: R.Cells(), k: S.Name(), prev: Path<t>, wt: T.Wf(t), tr: Tc.Trace<names, cl, cs>, e: {T.Merge(t, Rl.Callers.get(cl, k)) == js : Cl.Tr()}}

def path.puts(xs: P.Fs(), +t: Cl.Tr(), h: Path<t>) -> Path<P.Puts(xs, t)>:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      path.puts(rest, P.Put(x, t), Path.put{t, x, h, {==}})

def hits.idx(b: Bool, +y: Rl.Fragment, +x: Rl.Fragment, +i: Nat, +eb: {Nat.is_eq(i, Mk.Idx(y)) == b : Bool}, a: Bool, h: {Si.Hits(a && b, y) == Some{x} : Si.Piece()}) -> {Mk.Idx(x) == i : Nat}:
  match b a:
    case True{} True{}:
      %K.some.inj(Rl.Fragment, y, x, h) : {Mk.Idx(_) == i : Nat}
      Equal.sym(Nat, i, Mk.Idx(y), K.eq.nat(i, Mk.Idx(y), eb))
    case True{} False{}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)
    case False{} True{}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)
    case False{} False{}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)

def own.idx(y: Rl.Fragment, +k: S.Name(), +i: Nat, +x: Rl.Fragment, h: {Si.Own(y, k, i) == Some{x} : Si.Piece()}) -> {Mk.Idx(x) == i : Nat}:
  match y:
    case Rl.Fragment{_, _, _, Nil{}}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)
    case Rl.Fragment{+j, +w, +t, Con{Cd.Word32.fn{+f}, Nil{}}}:
      hits.idx(Nat.is_eq(i, j), Rl.Fragment{j, w, t, [Cd.Word32.fn{f}]}, x, i, {==}, Sd.Name.is_eq(k, Lk.Fn.key(f)), h)
    case Rl.Fragment{_, _, _, Con{Cd.Word32.fn{_}, Con{_, _}}}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)
    case Rl.Fragment{_, _, _, Con{Cd.Word32.k{_}, _}}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)
    case Rl.Fragment{_, _, _, Con{Cd.Word32.label{_}, _}}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)
    case Rl.Fragment{_, _, _, Con{Cd.Word32.high{_, _}, _}}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)

def site.if(a: Si.Piece(), +y: Rl.Fragment, +rest: P.Fs(), +k: S.Name(), +i: Nat, +x: Rl.Fragment, e: {Si.Site(rest, k, i) == a : Si.Piece()}, ih: {Si.Site(rest, k, i) == Some{x} : Si.Piece()} -> {Mk.Idx(x) == i : Nat}, h: {Si.Else(a, Si.Own(y, k, i)) == Some{x} : Si.Piece()}) -> {Mk.Idx(x) == i : Nat}:
  match a:
    case None{}:
      own.idx(y, k, i, x, h)
    case Some{+z}:
      ih(Equal.trans(Si.Piece(), Si.Site(rest, k, i), Some{z}, Some{x}, e, h))

def site.idx(xs: P.Fs(), +k: S.Name(), +i: Nat, +x: Rl.Fragment, h: {Si.Site(xs, k, i) == Some{x} : Si.Piece()}) -> {Mk.Idx(x) == i : Nat}:
  match xs:
    case Nil{}:
      K.none.some(Rl.Fragment, {Mk.Idx(x) == i : Nat}, x, h)
    case Con{+y, +rest}:
      site.if(Si.Site(rest, k, i), y, rest, k, i, x, {==}, a => site.idx(rest, k, i, x, a), h)

def put.path(b: Bool, +y: Rl.Fragment, +t: Cl.Tr(), +w: U32, +x: Rl.Fragment, +eb: {U32.is_eq(w, U32.from_nat(Mk.Idx(y))) == b : Bool}, ih: {Bt.BitTree.get32(Rl.Fragment, t, w) == Some{x} : Si.Piece()} -> {U32.from_nat(Mk.Idx(x)) == w : U32},
  h: {Bt.BitTree.get32(Rl.Fragment, Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(Mk.Idx(y)), y), w) == Some{x} : Si.Piece()}) -> {U32.from_nat(Mk.Idx(x)) == w : U32}:
  match b:
    case True{}:
      +e = U.u32.eq(w, U32.from_nat(Mk.Idx(y)), eb)
      +got : {Some{y} == Some{x} : Si.Piece()} = Equal.trans(Si.Piece(), Some{y}, Bt.BitTree.get32(Rl.Fragment, Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(Mk.Idx(y)), y), U32.from_nat(Mk.Idx(y))), Some{x},
        Equal.sym(Si.Piece(), Bt.BitTree.get32(Rl.Fragment, Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(Mk.Idx(y)), y), U32.from_nat(Mk.Idx(y))), Some{y}, Btp.get32.set(Rl.Fragment, U32.from_nat(Mk.Idx(y)), y, t)),
        (%e : {Bt.BitTree.get32(Rl.Fragment, Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(Mk.Idx(y)), y), _) == Some{x} : Si.Piece()}; h))
      %K.some.inj(Rl.Fragment, y, x, got) : {U32.from_nat(Mk.Idx(_)) == w : U32}
      Equal.sym(U32, w, U32.from_nat(Mk.Idx(y)), e)
    case False{}:
      ih(Equal.trans(Si.Piece(), Bt.BitTree.get32(Rl.Fragment, t, w), Bt.BitTree.get32(Rl.Fragment, Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(Mk.Idx(y)), y), w), Some{x},
        Equal.sym(Si.Piece(), Bt.BitTree.get32(Rl.Fragment, Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(Mk.Idx(y)), y), w), Bt.BitTree.get32(Rl.Fragment, t, w), Btp.get32.other(Rl.Fragment, w, U32.from_nat(Mk.Idx(y)), y, t, eb)), h))

def put.is(y: Rl.Fragment, +t: Cl.Tr()) -> {P.Put(y, t) == Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(Mk.Idx(y)), y) : Cl.Tr()}:
  match y:
    case Rl.Fragment{_, _, _, _}:
      {==}

def callers.path(-names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +k: S.Name(), +w: U32, +x: Rl.Fragment, +tr: Tc.Trace<names, cl, cs>, h: {Bt.BitTree.get32(Rl.Fragment, Rl.Callers.get(cl, k), w) == Some{x} : Si.Piece()}) -> {U32.from_nat(Mk.Idx(x)) == w : U32}:
  +i = U32.to_nat(w)
  +got : {Si.Sites(cs, k, i) == Some{x} : Si.Piece()} = (%Cl.callers.are(names, cl, cs, k, i, Na.to.fits(w), tr) : {_ == Some{x} : Si.Piece()};
    (%Equal.sym(U32, U32.from_nat(i), w, Na.from.to(w)) : {Bt.BitTree.get32(Rl.Fragment, Rl.Callers.get(cl, k), _) == Some{x} : Si.Piece()}; h))
  %Equal.sym(Nat, Mk.Idx(x), i, site.idx(R.Frags(cs), k, i, x, got)) : {U32.from_nat(_) == w : U32}
  Na.from.to(w)

def join.if(a: Si.Piece(), +t: Cl.Tr(), +st: Cl.Tr(), +w: U32, +x: Rl.Fragment, +e: {Bt.BitTree.get32(Rl.Fragment, t, w) == a : Si.Piece()}, ih: {Bt.BitTree.get32(Rl.Fragment, t, w) == Some{x} : Si.Piece()} -> {U32.from_nat(Mk.Idx(x)) == w : U32},
  jh: {Bt.BitTree.get32(Rl.Fragment, st, w) == Some{x} : Si.Piece()} -> {U32.from_nat(Mk.Idx(x)) == w : U32}, h: {Si.Else(a, Bt.BitTree.get32(Rl.Fragment, st, w)) == Some{x} : Si.Piece()}) -> {U32.from_nat(Mk.Idx(x)) == w : U32}:
  match a:
    case None{}:
      jh(h)
    case Some{+z}:
      ih(Equal.trans(Si.Piece(), Bt.BitTree.get32(Rl.Fragment, t, w), Some{z}, Some{x}, e, h))

# FACT: a mark that one finds at w has the index w
def path.at(-js: Cl.Tr(), +w: U32, +x: Rl.Fragment, p: Path<js>, h: {Bt.BitTree.get32(Rl.Fragment, js, w) == Some{x} : Si.Piece()}) -> {U32.from_nat(Mk.Idx(x)) == w : U32}:
  match p:
    case Path.none{e}:
      K.none.some(Rl.Fragment, {U32.from_nat(Mk.Idx(x)) == w : U32}, x, (%Btp.get32.none(Rl.Fragment, w) : {_ == Some{x} : Si.Piece()}; (%Equal.sym(Cl.Tr(), Bt.BitTree.none{}, js, e) : {Bt.BitTree.get32(Rl.Fragment, _, w) == Some{x} : Si.Piece()}; h)))
    case Path.put{+t, +y, prev, e}:
      put.path(U32.is_eq(w, U32.from_nat(Mk.Idx(y))), y, t, w, x, {==}, a => path.at(t, w, x, prev, a),
        (%put.is(y, t) : {Bt.BitTree.get32(Rl.Fragment, _, w) == Some{x} : Si.Piece()}; (%Equal.sym(Cl.Tr(), P.Put(y, t), js, e) : {Bt.BitTree.get32(Rl.Fragment, _, w) == Some{x} : Si.Piece()}; h)))
    case Path.join{+t, +names, +cl, +cs, +k, prev, +wt, +tr, e}:
      +st = Rl.Callers.get(cl, k)
      join.if(Bt.BitTree.get32(Rl.Fragment, t, w), t, st, w, x, {==}, a => path.at(t, w, x, prev, a), a => callers.path(names, cl, cs, k, w, x, tr, a),
        (%Mr.merge.at(w, t, st, wt, T.sites.get(cl, k, Mk.trace.wf(names, cl, cs, tr))) : {_ == Some{x} : Si.Piece()}; (%Equal.sym(Cl.Tr(), T.Merge(t, st), js, e) : {Bt.BitTree.get32(Rl.Fragment, _, w) == Some{x} : Si.Piece()}; h)))
