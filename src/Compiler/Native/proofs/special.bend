# Native: the labels that are numbers
# ===================================
#
# Special.of looks at the first byte of a label, and then compares with a function that stops
# at the first difference. It says the same as five plain comparisons (Plain): the other proofs
# start from these.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../impl.bend as Nt
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2

def if.same(+k: List<&2, Word(8n)>) -> Nt.Special:
  Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))

def Plain(+k: List<&2, Word(8n)>) -> Nt.Special:
  Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.zero()), Nt.Special.zero{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.succ()), Nt.Special.succ{}, u => Nt.Special.if(Te.is_eq.wnil(k), Nt.Special.wnil{}, u => Nt.Special.if(Te.is_eq.wcon(k), Nt.Special.wcon{}, u => Te2.if.is_eq(k)))))

def off(+k: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, hk: K.No(Nt.Special.may(k)), hc: K.Yes(Nt.Special.may(c))) -> {False{} == Sd.Name.is_eq(k, c) : Bool}:
  Equal.sym(Bool, Sd.Name.is_eq(k, c), False{}, By.bool.of(Sd.Name.is_eq(k, c), b => K.No(b), eb => K.ff(K.No(True{}), (%hk : {_ == True{} : Bool}; (%Equal.sym(List<&2, Word(8n)>, k, c, Np.name.eq(k, c, eb)) : K.Yes(Nt.Special.may(_)); hc))), eb => {==}))

# FACT: what Special.of says
def of.is(+k: List<&2, Word(8n)>) -> {Nt.Special.of(k) == Plain(k) : Nt.Special}:
  -t13 = Te2.if.is_eq(k)
  +t12 = Pg.Program.name.wcon()
  +t11 = Nt.Name.succ()
  -t10 = Te.is_eq.wcon(k)
  -t9 = Te.is_eq.wnil(k)
  -t8: Nt.Special = Nt.Special.wcon{}
  +t7 = Pg.Program.name.wnil()
  -t6: Nt.Special = Nt.Special.none{}
  -t5 = Sd.Name.is_eq(k, t11)
  -t4: Nt.Special = Nt.Special.wnil{}
  -t3: Nt.Special = Nt.Special.succ{}
  -t2: Nt.Special = Nt.Special.zero{}
  -t1 = Sd.Name.is_eq(k, Nt.Name.zero())
  By.bool.of(Nt.Special.may(k), m => {Nt.Special.pick(m, k) == Plain(k) : Nt.Special}, +em => (%Equal.sym(Bool, Nm.Name.same(k, Nt.Name.zero()), t1, Np.same.is(k, Nt.Name.zero())) : {Nt.Special.if(_, t2, u => Nt.Special.if(Nm.Name.same(k, t11), t3, u => Nt.Special.if(Nm.Name.same(k, t7), t4, u => if.same(k)))) == Plain(k) : Nt.Special}; %Equal.sym(Bool, Nm.Name.same(k, t11), t5, Np.same.is(k, t11)) : {Nt.Special.if(t1, t2, u => Nt.Special.if(_, t3, u => Nt.Special.if(Nm.Name.same(k, t7), t4, u => if.same(k)))) == Plain(k) : Nt.Special}; %Equal.sym(Bool, Nm.Name.same(k, t7), t9, Np.same.is(k, t7)) : {Nt.Special.if(t1, t2, u => Nt.Special.if(t5, t3, u => Nt.Special.if(_, t4, u => if.same(k)))) == Plain(k) : Nt.Special}; %Equal.sym(Bool, Nm.Name.same(k, t12), t10, Np.same.is(k, t12)) : {Nt.Special.if(t1, t2, u => Nt.Special.if(t5, t3, u => Nt.Special.if(t9, t4, u => Nt.Special.if(_, t8, u => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u => t6))))) == Plain(k) : Nt.Special}; %Equal.sym(Bool, Nm.Name.same(k, Nt.Name.u32()), Sd.Name.is_eq(k, Nt.Name.u32()), Np.same.is(k, Nt.Name.u32())) : {Nt.Special.if(t1, t2, u => Nt.Special.if(t5, t3, u => Nt.Special.if(t9, t4, u => Nt.Special.if(t10, t8, u => Nt.Special.if(_, Nt.Special.u32{}, u => t6))))) == Plain(k) : Nt.Special}; {==}), +em => (%off(k, Nt.Name.zero(), em, {==}) : {t6 == Nt.Special.if(_, t2, u => Nt.Special.if(t5, t3, u => Nt.Special.if(t9, t4, u => Nt.Special.if(t10, t8, u => t13)))) : Nt.Special}; %off(k, t11, em, {==}) : {t6 == Nt.Special.if(False{}, t2, u => Nt.Special.if(_, t3, u => Nt.Special.if(t9, t4, u => Nt.Special.if(t10, t8, u => t13)))) : Nt.Special}; %off(k, t7, em, {==}) : {t6 == Nt.Special.if(False{}, t2, u => Nt.Special.if(False{}, t3, u => Nt.Special.if(_, t4, u => Nt.Special.if(t10, t8, u => t13)))) : Nt.Special}; %off(k, t12, em, {==}) : {t6 == Nt.Special.if(False{}, t2, u => Nt.Special.if(False{}, t3, u => Nt.Special.if(False{}, t4, u => Nt.Special.if(_, t8, u => t13)))) : Nt.Special}; %off(k, Nt.Name.u32(), em, {==}) : {t6 == Nt.Special.if(False{}, t2, u => Nt.Special.if(False{}, t3, u => Nt.Special.if(False{}, t4, u => Nt.Special.if(False{}, t8, u => Nt.Special.if(_, Nt.Special.u32{}, u => t6))))) : Nt.Special}; {==}))
