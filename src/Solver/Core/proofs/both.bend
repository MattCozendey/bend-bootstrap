import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../store.bend as S
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./impl.bend as I
import ./known_terms.bend as Kt
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ./part_cut.bend as Pc
import ./part_run.bend as Rc
import ./part_told.bend as Pd
import ./read_named.bend as Rn
import ./seal_names.bend as Sn
import ./seal_book.bend as Sb
import ./sealed.bend as Se
import ./seal_told.bend as Tl
import ../laws.bend as La
import ../../spec.bend as D
import ./heads_typed.bend as Hd
import ./heads_live.bend as Hl
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/num.bend as N

# A part with a head for each opaque def
# =====================================
#
# This has both changes: first the part (part_told.bend), then the heads (seal_told.bend).

def Both(c: St.Ctx, +ks: Pc.Ks()) -> St.Ctx:
  Tl.Shut(Pd.Cut(c, ks))

def both_checks(x: St.Ctx, -ks: Pc.Ks()) -> Su.Checks(Both(x, ks)):
  match x:
    case St.Ctx{c, N, ds, w0, d}:
      {==}

def both_base(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, b: Sl.Base<x>) -> Sl.Base<Both(x, ks)>:
  match x:
    case St.Ctx{+c, +N, +ds, +w0, +d}:
      Tl.base_shut(St.Ctx{True{}, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d}, Pc.names_cut(N, no, ks), Pd.base_cut(St.Ctx{c, N, ds, w0, d}, ks, no, b))

def both_def(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), +k: U32, -y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>)
  -> St.DefOk<St.Ctx.N(Both(x, ks)), St.Ctx.ds(Both(x, ks)), St.Ctx.w0(Both(x, ks)), k, y>:
  match x:
    case St.Ctx{c, +N, +ds, +w0, d}:
      +no2 = Pc.names_cut(N, no, ks)
      +sp = Pc.split(N, no)
      Tl.def_sealed(Pc.Cuts(N, ks), no2, Pc.shut_cut(N, sp, ks), Pc.split(Pc.Cuts(N, ks), no2), Pf.filled(ds, ks), w0, k, y, Rc.def_cut(N, no, uc, sp, ds, ks, hw, w0, k, y, o))

def both_meant(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, +k: U32, -y: S.Def, -self: U32, hk: {Mg.Names.has(St.Ctx.N(x), k) == True{} : Bool}, op: {I.Def.open(y) == False{} : Bool}, me: I.Meant<St.Ctx.N(Pd.Cut(x, ks)), k, y, self>) -> I.Meant<St.Ctx.N(Both(x, ks)), k, y, self>:
  match x me:
    case St.Ctx{c, +N, +ds, +w0, d} I.Meant.open{cu, _}:
      I.Meant.open{Sn.is_open(Pc.Cuts(N, ks), Pc.split(Pc.Cuts(N, ks), Pc.names_cut(N, no, ks)), k, Pc.has_cut(N, Pc.split(N, no), ks, k, hk), cu), Tl.no_open(Sn.Shuts(Pc.Cuts(N, ks)), y, op)}
    case St.Ctx{c, +N, +ds, +w0, d} I.Meant.other{e}:
      I.Meant.other{e}
