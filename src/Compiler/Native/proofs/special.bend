# Native: the labels that are numbers
# ===================================
#
# Special.of looks at the first byte of a label, and then compares with a function that stops
# at the first difference. It says the same as five plain comparisons (Plain): the other proofs
# start from these.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../Names/proof.bend as Np
import ../impl.bend as Nt

def Plain(+k: List<&2, Word(8n)>) -> Nt.Special:
  Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.zero()), Nt.Special.zero{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.succ()), Nt.Special.succ{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{})))))

# a name that begins with another byte is not the name c
def off.if(b: Bool, +k: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, eb: {Sd.Name.is_eq(k, c) == b : Bool}, hk: {Nt.Special.may(k) == False{} : Bool}, hc: {Nt.Special.may(c) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nt.Special.may(k), True{}, Equal.sym(Bool, Nt.Special.may(k), False{}, hk), (%Equal.sym(List<&2, Word(8n)>, k, c, Np.name.eq(k, c, eb)) : {Nt.Special.may(_) == True{} : Bool}; hc)))

def off(+k: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, hk: {Nt.Special.may(k) == False{} : Bool}, hc: {Nt.Special.may(c) == True{} : Bool}) -> {False{} == Sd.Name.is_eq(k, c) : Bool}:
  Equal.sym(Bool, Sd.Name.is_eq(k, c), False{}, off.if(Sd.Name.is_eq(k, c), k, c, {==}, hk, hc))

def pick.is(m: Bool, +k: List<&2, Word(8n)>, +em: {Nt.Special.may(k) == m : Bool}) -> {Nt.Special.pick(m, k) == Plain(k) : Nt.Special}:
  match m:
    case True{}:
      %Equal.sym(Bool, Sd.Name.same(k, Nt.Name.zero()), Sd.Name.is_eq(k, Nt.Name.zero()), Np.name.and(k, True{}, Nt.Name.zero())) : {Nt.Special.if(_, Nt.Special.zero{}, u => Nt.Special.if(Sd.Name.same(k, Nt.Name.succ()), Nt.Special.succ{}, u => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))))) == Plain(k) : Nt.Special}
      %Equal.sym(Bool, Sd.Name.same(k, Nt.Name.succ()), Sd.Name.is_eq(k, Nt.Name.succ()), Np.name.and(k, True{}, Nt.Name.succ())) : {Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.zero()), Nt.Special.zero{}, u => Nt.Special.if(_, Nt.Special.succ{}, u => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))))) == Plain(k) : Nt.Special}
      %Equal.sym(Bool, Sd.Name.same(k, Pg.Program.name.wnil()), Sd.Name.is_eq(k, Pg.Program.name.wnil()), Np.name.and(k, True{}, Pg.Program.name.wnil())) : {Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.zero()), Nt.Special.zero{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.succ()), Nt.Special.succ{}, u => Nt.Special.if(_, Nt.Special.wnil{}, u => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))))) == Plain(k) : Nt.Special}
      %Equal.sym(Bool, Sd.Name.same(k, Pg.Program.name.wcon()), Sd.Name.is_eq(k, Pg.Program.name.wcon()), Np.name.and(k, True{}, Pg.Program.name.wcon())) : {Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.zero()), Nt.Special.zero{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.succ()), Nt.Special.succ{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u => Nt.Special.if(_, Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))))) == Plain(k) : Nt.Special}
      %Equal.sym(Bool, Sd.Name.same(k, Nt.Name.u32()), Sd.Name.is_eq(k, Nt.Name.u32()), Np.name.and(k, True{}, Nt.Name.u32())) : {Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.zero()), Nt.Special.zero{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.succ()), Nt.Special.succ{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(_, Nt.Special.u32{}, u => Nt.Special.none{}))))) == Plain(k) : Nt.Special}
      {==}
    case False{}:
      %off(k, Nt.Name.zero(), em, {==}) : {Nt.Special.none{} == Nt.Special.if(_, Nt.Special.zero{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.succ()), Nt.Special.succ{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))))) : Nt.Special}
      %off(k, Nt.Name.succ(), em, {==}) : {Nt.Special.none{} == Nt.Special.if(False{}, Nt.Special.zero{}, u => Nt.Special.if(_, Nt.Special.succ{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))))) : Nt.Special}
      %off(k, Pg.Program.name.wnil(), em, {==}) : {Nt.Special.none{} == Nt.Special.if(False{}, Nt.Special.zero{}, u => Nt.Special.if(False{}, Nt.Special.succ{}, u => Nt.Special.if(_, Nt.Special.wnil{}, u => Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))))) : Nt.Special}
      %off(k, Pg.Program.name.wcon(), em, {==}) : {Nt.Special.none{} == Nt.Special.if(False{}, Nt.Special.zero{}, u => Nt.Special.if(False{}, Nt.Special.succ{}, u => Nt.Special.if(False{}, Nt.Special.wnil{}, u => Nt.Special.if(_, Nt.Special.wcon{}, u => Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))))) : Nt.Special}
      %off(k, Nt.Name.u32(), em, {==}) : {Nt.Special.none{} == Nt.Special.if(False{}, Nt.Special.zero{}, u => Nt.Special.if(False{}, Nt.Special.succ{}, u => Nt.Special.if(False{}, Nt.Special.wnil{}, u => Nt.Special.if(False{}, Nt.Special.wcon{}, u => Nt.Special.if(_, Nt.Special.u32{}, u => Nt.Special.none{}))))) : Nt.Special}
      {==}

# FACT: what Special.of says
def of.is(+k: List<&2, Word(8n)>) -> {Nt.Special.of(k) == Plain(k) : Nt.Special}:
  pick.is(Nt.Special.may(k), k, {==})
