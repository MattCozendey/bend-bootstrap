# Prims: a recognized def takes arguments
# =======================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./call.bend as L
import ./good.bend as G
import ./sound.bend as So

# the first def k of ds is a function: its body v takes arguments
type Fun<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Data:
  Fun.mk{n: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, o: Bool, hk: {El.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, hv: {El.Term.takes(v) == True{} : Bool}}

# all the primitives but the constant U32.lit0 are functions
def is.fun(p: Pm.Prim) -> Bool:
  match p:
    case Pm.Prim.u32_lit0{}:
      False{}
    case _:
      True{}

def tm.takes(p: Pm.Prim, -ns: List<&2, List<&2, Word(8n)>>, h: {is.fun(p) == True{} : Bool}) -> {El.Term.takes(G.tm(p, ns)) == True{} : Bool}:
  match p:
    case Pm.Prim.nat_add{}:
      {==}
    case Pm.Prim.nat_sub{}:
      {==}
    case Pm.Prim.nat_mul{}:
      {==}
    case Pm.Prim.nat_double{}:
      {==}
    case Pm.Prim.nat_cmp{}:
      {==}
    case Pm.Prim.nat_is_eq{}:
      {==}
    case Pm.Prim.nat_is_ne{}:
      {==}
    case Pm.Prim.nat_is_lt{}:
      {==}
    case Pm.Prim.nat_is_le{}:
      {==}
    case Pm.Prim.nat_is_gt{}:
      {==}
    case Pm.Prim.nat_is_ge{}:
      {==}
    case Pm.Prim.nat_min{}:
      {==}
    case Pm.Prim.nat_max{}:
      {==}
    case Pm.Prim.word_cmp{}:
      {==}
    case Pm.Prim.word_to_nat{}:
      {==}
    case Pm.Prim.u32_add{}:
      {==}
    case Pm.Prim.u32_sub{}:
      {==}
    case Pm.Prim.u32_mul{}:
      {==}
    case Pm.Prim.u32_and{}:
      {==}
    case Pm.Prim.u32_or{}:
      {==}
    case Pm.Prim.u32_xor{}:
      {==}
    case Pm.Prim.u32_not{}:
      {==}
    case Pm.Prim.u32_inc{}:
      {==}
    case Pm.Prim.u32_shl{}:
      {==}
    case Pm.Prim.u32_shr{}:
      {==}
    case Pm.Prim.u32_shln{}:
      {==}
    case Pm.Prim.u32_shrn{}:
      {==}
    case Pm.Prim.u32_cmp{}:
      {==}
    case Pm.Prim.u32_is_eq{}:
      {==}
    case Pm.Prim.u32_is_ne{}:
      {==}
    case Pm.Prim.u32_is_lt{}:
      {==}
    case Pm.Prim.u32_is_le{}:
      {==}
    case Pm.Prim.u32_is_gt{}:
      {==}
    case Pm.Prim.u32_is_ge{}:
      {==}
    case Pm.Prim.u32_is_zero{}:
      {==}
    case Pm.Prim.u32_min{}:
      {==}
    case Pm.Prim.u32_max{}:
      {==}
    case Pm.Prim.u32_to_nat{}:
      {==}
    case Pm.Prim.u32_from_nat{}:
      {==}
    case Pm.Prim.byte_is_eq{}:
      {==}
    case Pm.Prim.byte_from_u32{}:
      {==}
    case Pm.Prim.byte_to_u32{}:
      {==}
    case Pm.Prim.bool_not{}:
      {==}
    case Pm.Prim.bool_and{}:
      {==}
    case Pm.Prim.bool_or{}:
      {==}
    case Pm.Prim.bool_xor{}:
      {==}
    case Pm.Prim.bool_cmp{}:
      {==}
    case Pm.Prim.bool_full_add{}:
      {==}
    case Pm.Prim.bool_pick{}:
      {==}
    case Pm.Prim.cmp_is_eq{}:
      {==}
    case Pm.Prim.cmp_is_lt{}:
      {==}
    case Pm.Prim.cmp_is_le{}:
      {==}
    case Pm.Prim.cmp_is_gt{}:
      {==}
    case Pm.Prim.cmp_is_ge{}:
      {==}
    case Pm.Prim.word_zero{}:
      {==}
    case Pm.Prim.word_not{}:
      {==}
    case Pm.Prim.word_and{}:
      {==}
    case Pm.Prim.word_or{}:
      {==}
    case Pm.Prim.word_xor{}:
      {==}
    case Pm.Prim.word_shl_put{}:
      {==}
    case Pm.Prim.word_shl{}:
      {==}
    case Pm.Prim.word_shr_pad{}:
      {==}
    case Pm.Prim.word_shr{}:
      {==}
    case Pm.Prim.word_cmp_fin{}:
      {==}
    case Pm.Prim.word_inc{}:
      {==}
    case Pm.Prim.word_adc{}:
      {==}
    case Pm.Prim.word_add{}:
      {==}
    case Pm.Prim.word_sub{}:
      {==}
    case Pm.Prim.word_mul_go{}:
      {==}
    case Pm.Prim.word_mul{}:
      {==}
    case Pm.Prim.word_low{}:
      {==}
    case Pm.Prim.word_pad{}:
      {==}
    case Pm.Prim.u32_lit0{}:
      K.ff({False{} == True{} : Bool}, h)

def fun.of(m: Maybe<Bk.Def>, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +b: Bk.Term, hm: {El.Book.get(ds, k) == m : Maybe<Bk.Def>}, hb: {L.bod(m) == Some{b} : Maybe<Bk.Term>}, ht: {El.Term.takes(b) == True{} : Bool}) -> Fun<ds, k>:
  match m:
    case None{}:
      K.ns(Bk.Term, b, Fun<ds, k>, hb)
    case Some{Bk.Def{+n, +T, +v, +o}}:
      Fun.mk{n, T, v, o, hm, (%Equal.sym(Bk.Term, v, b, K.inj(Bk.Term, v, b, hb)) : {El.Term.takes(_) == True{} : Bool}; ht)}

def good.fun(+ds: List<&2, Bk.Def>, +p: Pm.Prim, +k: List<&2, Word(8n)>, h: {is.fun(p) == True{} : Bool}, g: G.Good<ds, p, k>) -> Fun<ds, k>:
  match g:
    case G.Good.mk{+ns, hb, _}:
      fun.of(El.Book.get(ds, k), ds, k, G.tm(p, Con{k, ns}), {==}, hb, tm.takes(p, Con{k, ns}, h))

# a def that is recognized as p is a function
def at.fun(+t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, h: Sp.Holds(t, ds), +k: List<&2, Word(8n)>, +p: Pm.Prim, hp: Sp.Is(t, k, p), hf: {is.fun(p) == True{} : Bool}) -> Fun<ds, k>:
  good.fun(ds, p, k, hf, So.at.ok(t, ds, h, k, p, hp))
