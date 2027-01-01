import Base
import ../../../Shared/proofs/word.bend as W
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_mat.bend as Mt
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nu

# The number of a name
# ====================

def small_24(-x: U32, s: B.Shape24<x>) -> Bo.True(U32.is_lt(x, 16777216)):
  match s:
    case B.Shape24{+iw, e}:
      %Equal.sym(U32, x, B.W24(iw), e) : Bo.True(U32.is_lt(_, 16777216))
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n24(), 8n, iw, Word.zero(8n)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)})),
        W.seq(Word.cmp(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)}), Word.cmp(Nu.n24(), iw, Word.zero(Nu.n24()))),
        W.cmp.cat(Nu.n24(), 8n, iw, Word.zero(Nu.n24()), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : Bo.True(Cmp.is_lt(_))
      {==}

def name_small(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ok: St.Ok<c, w, m>, +k: U32, hk: Bo.True(Mg.Names.has(St.Ctx.N(c), k))) -> Bo.True(U32.is_lt(k, 16777216)):
  small_24(k, B.shape24(k, Mt.name_fits(c, w, m, ok, k, hk), B.bits(k)))
