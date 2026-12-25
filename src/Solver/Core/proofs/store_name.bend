import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_rows.bend as R
import ./store_chain.bend as Ch

import ./store_fill.bend as Fi

import ./store_grow.bend as Gr

import ./store_mk.bend as Mk
import ./store_is.bend as Si

import ./store_raw.bend as Rw
import ./store_loose.bend as Lo
import ./store_mat.bend as Mt

# The number of a name
# ====================

def small_24(-x: U32, s: B.Shape24<x>) -> {U32.is_lt(x, 16777216) == True{} : Bool}:
  match s:
    case B.Shape24{b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, e}:
      %Equal.sym(U32, x, B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), e) : {U32.is_lt(_, 16777216) == True{} : Bool}
      {==}

def name_small(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ok: St.Ok<c, w, m>, +k: U32, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}) -> {U32.is_lt(k, 16777216) == True{} : Bool}:
  small_24(k, B.shape24(k, Mt.name_fits(c, w, m, ok, k, hk), B.bits(k)))
