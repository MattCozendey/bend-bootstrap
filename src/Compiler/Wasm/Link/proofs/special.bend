# Link: the names of numbers
# ==========================
#
# Emit treats the constructors that can be numbers (Nt.Special) in their own way. Such a
# label is known; any other label is none of them.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/special.bend as Sn
import ../../../../Shared/proofs/kit.bend as K
import ./table.bend as Tb
import ../../../Select/proofs/terms.bend as Te
import ../../../Spirv/Link/proofs/terms.bend as Te2

# k is none of the names
def Other(+k: Tb.Key()) -> Data:
  K.P2(K.No(Sd.Name.is_eq(k, Nt.Name.zero())), K.P2(K.No(Sd.Name.is_eq(k, Nt.Name.succ())), K.P2(K.No(Te.is_eq.wnil(k)),
    K.P2(K.No(Te.is_eq.wcon(k)), K.No(Sd.Name.is_eq(k, Nt.Name.u32()))))))

# what s says of the label k
def Says(s: Nt.Special, +k: Tb.Key()) -> Data:
  match s:
    case Nt.Special.zero{}:
      {k == Nt.Name.zero() : Tb.Key()}
    case Nt.Special.succ{}:
      {k == Nt.Name.succ() : Tb.Key()}
    case Nt.Special.wnil{}:
      {k == Pg.Program.name.wnil() : Tb.Key()}
    case Nt.Special.wcon{}:
      {k == Pg.Program.name.wcon() : Tb.Key()}
    case Nt.Special.u32{}:
      {k == Nt.Name.u32() : Tb.Key()}
    case Nt.Special.none{}:
      Other(k)

def says.if(a: Bool, b: Bool, c: Bool, d: Bool, f: Bool, +k: Tb.Key(), +ea: {Sd.Name.is_eq(k, Nt.Name.zero()) == a : Bool}, +eb: {Sd.Name.is_eq(k, Nt.Name.succ()) == b : Bool}, +ec: {Te.is_eq.wnil(k) == c : Bool}, +ed: {Te.is_eq.wcon(k) == d : Bool}, +ef: {Sd.Name.is_eq(k, Nt.Name.u32()) == f : Bool}) ->
  Says(Nt.Special.if(a, Nt.Special.zero{}, u => Nt.Special.if(b, Nt.Special.succ{}, u => Nt.Special.if(c, Nt.Special.wnil{}, u => Nt.Special.if(d, Nt.Special.wcon{}, u => Nt.Special.if(f, Nt.Special.u32{}, u => Nt.Special.none{}))))), k):
  match a b c d f:
    case True{} _ _ _ _:
      Np.name.eq(k, Nt.Name.zero(), ea)
    case False{} True{} _ _ _:
      Np.name.eq(k, Nt.Name.succ(), eb)
    case False{} False{} True{} _ _:
      Np.name.eq(k, Pg.Program.name.wnil(), ec)
    case False{} False{} False{} True{} _:
      Np.name.eq(k, Pg.Program.name.wcon(), ed)
    case False{} False{} False{} False{} True{}:
      Np.name.eq(k, Nt.Name.u32(), ef)
    case False{} False{} False{} False{} False{}:
      (ea, (eb, (ec, (ed, ef))))

def says(+k: Tb.Key()) -> Says(Nt.Special.of(k), k):
  %Equal.sym(Nt.Special, Nt.Special.of(k), Sn.Plain(k), Sn.of.is(k)) : Says(_, k)
  says.if(Sd.Name.is_eq(k, Nt.Name.zero()), Sd.Name.is_eq(k, Nt.Name.succ()), Te.is_eq.wnil(k), Te.is_eq.wcon(k), Sd.Name.is_eq(k, Nt.Name.u32()), k, {==}, {==}, {==}, {==}, {==})

# the label is not the name of a number
def not.zero(+k: Tb.Key(), h: Other(k)) -> K.No(Te2.is_eq.zero(k)):
  (x, _) = h
  Np.name.sym(k, Nt.Name.zero(), x)

def not.succ(+k: Tb.Key(), h: Other(k)) -> K.No(Te2.is_eq.succ(k)):
  (_, h0) = h
  (x, _) = h0
  Np.name.sym(k, Nt.Name.succ(), x)

def not.wnil(+k: Tb.Key(), h: Other(k)) -> K.No(Te2.is_eq.wnil(k)):
  (_, h0) = h
  (_, h1) = h0
  (x, _) = h1
  Np.name.sym(k, Pg.Program.name.wnil(), x)

def not.wcon(+k: Tb.Key(), h: Other(k)) -> K.No(Te2.is_eq.wcon(k)):
  (_, h0) = h
  (_, h1) = h0
  (_, h2) = h1
  (x, _) = h2
  Np.name.sym(k, Pg.Program.name.wcon(), x)

def not.u32(+k: Tb.Key(), h: Other(k)) -> K.No(Te2.is_eq.u32(k)):
  (_, h0) = h
  (_, h1) = h0
  (_, h2) = h1
  (_, h3) = h2
  Np.name.sym(k, Nt.Name.u32(), h3)
