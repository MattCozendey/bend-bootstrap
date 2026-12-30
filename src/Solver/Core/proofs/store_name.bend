import Base
import ../../../Shared/proofs/word.bend as W
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_mat.bend as Mt

# The number of a name
# ====================

def small_24(-x: U32, s: B.Shape24<x>) -> {U32.is_lt(x, 16777216) == True{} : Bool}:
  match s:
    case B.Shape24{+iw, e}:
      %Equal.sym(U32, x, B.W24(iw), e) : {U32.is_lt(_, 16777216) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, iw, Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
        W.seq(Word.cmp(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)}), Word.cmp(24n, iw, Word.zero(24n))),
        W.cmp.cat(24n, 8n, iw, Word.zero(24n), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : {Cmp.is_lt(_) == True{} : Bool}
      {==}

def name_small(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ok: St.Ok<c, w, m>, +k: U32, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}) -> {U32.is_lt(k, 16777216) == True{} : Bool}:
  small_24(k, B.shape24(k, Mt.name_fits(c, w, m, ok, k, hk), B.bits(k)))
