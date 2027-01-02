# flat: a term with a variable for another one
# ============================================
#
# The law let of weight_spec.bend. The frame puts the value in front of the environment list,
# when the body needs it; a dead value that it does not need does not run at all.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as L
import ./bytes.bend as By
import ./weight_nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_two.bend as Tw
import ./weight_spec.bend as Ws
import ./weight_wait.bend as Sweight
import ./terms.bend as Te

def list.at() -> By.Know:
  By.Know.list{By.Know.at{2n}, By.Know.at{6n}}

def p.V() -> L.E:
  L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{8n}, L.V{0n}}}}

def p.P() -> L.E:
  L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.V{0n}}}}}

def p.C() -> L.E:
  L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.P{L.C{1n}, L.V{1n}}}}}}

def Mask() -> Data:
  List<&2, Bool>

# The frame
# ---------

# the code c with the value 1 in front of the list when the mask s has it. two: the value is one
# that is used often, so it must be data
def Bind(two: Bool, +s: Mask(), +c: Cd.Code) -> Cd.Code:
  match two:
    case False{}:
      Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), c)
    case True{}:
      Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), c)

def bind.at(held: Bool, two: Bool, s: Mask(), +c: Cd.Code, +w: Nat, go: Pc.Claims.of2(s, c, w), hy: Ws.Is.held(Nv.Mask.tail(s), Tw.Got(held))) ->
  K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nv.Mask.tail(s))), Ws.Frame.cost(Bind(two, s, c), Tw.Got(held))), Nat.add(w, Nat.add(78n, Pc.Bare(Nv.Mask.tail(s), 264n, 170n))))):
  match held two s:
    case False{} False{} Nil{}:
      (g1, g2) = go
      (g3, g4) = g2
      +t2: L.E = L.P{L.V{1n}, L.C{Nu.n342()}}
      +t1: L.E = L.C{Nu.n320()}
      Lo.block.near(Nat.add(320n, Pc.Charge(s)), Bind(held, s, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t1, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n264()}}}], L.P{t1, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.V{0n}}}}, t2, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t1, L.p.C3()}, L.P{L.V{1n}, t1}}], L.P{t1, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{Nu.n123()}, t2}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t1, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n280()}}}], L.P{t1, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{Nu.n300()}, t2}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})))
    case False{} False{} Con{True{}, Nil{}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t4: L.E = L.P{L.V{1n}, L.C{Nu.n342()}}
      +t3: L.E = L.C{Nu.n320()}
      Lo.block.near(Pc.add.of3(), Bind(held, s, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.list.at()], 6n, held), w], [L.F{L.P{t3, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n170()}}}], L.P{t3, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.P{L.C{8n}, p.V()}}}}, t4, (g1(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.list.at()], 6n, held), w], [L.F{L.P{t3, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n192()}}}], L.P{t3, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.P{L.C{10n}, p.V()}}}}, L.P{L.C{Nu.n123()}, t4}, (g3(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.list.at()], 6n, held), w], [L.F{L.P{t3, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n238()}}}], L.P{t3, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.P{L.C{16n}, p.V()}}}}, L.P{L.C{Nu.n300()}, t4}, (g4(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})))
    case False{} False{} Con{True{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t6: L.E = L.P{L.V{2n}, L.C{Nu.n248()}}
      +t5: L.E = L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{1n}}}
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(held, s, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.list.at()], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t5, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.P{L.C{8n}, p.V()}}}}, t6, (g1(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.list.at()], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t5, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.P{L.C{10n}, p.V()}}}}, L.P{L.C{Nu.n123()}, t6}, (g3(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.list.at()], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t5, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.P{L.C{16n}, p.V()}}}}, L.P{L.C{Nu.n300()}, t6}, (g4(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})))
    case False{} False{} Con{False{}, Nil{}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t8: L.E = L.P{L.V{1n}, L.C{Nu.n342()}}
      +t7: L.E = L.C{Nu.n320()}
      Lo.block.near(Pc.add.of3(), Bind(held, Con{held, Nil{}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t7, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n170()}}}], L.P{t7, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.V{0n}}}}, t8, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t7, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n192()}}}], L.P{t7, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{Nu.n123()}, t8}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t7, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n238()}}}], L.P{t7, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{Nu.n300()}, t8}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})))
    case False{} False{} Con{False{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t10: L.E = L.P{L.V{2n}, L.C{Nu.n248()}}
      +t9: L.E = L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{1n}}}
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(held, Con{held, Con{b, r}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t9, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.V{0n}}}}, t10, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t9, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{Nu.n123()}, t10}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t9, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{Nu.n300()}, t10}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})))
    case False{} True{} Nil{}:
      (g1, g2) = go
      (g3, g4) = g2
      +t12: L.E = L.P{L.V{1n}, L.C{Nu.n342()}}
      +t11: L.E = L.C{Nu.n320()}
      Lo.block.near(Nat.add(320n, Pc.Charge(s)), Bind(two, s, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t11, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n264()}}}], L.P{t11, L.P{L.C{Nu.n42()}, p.P()}}, t12, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t11, L.p.C3()}, L.P{L.V{1n}, t11}}], L.P{t11, L.P{L.C{Nu.n47()}, p.P()}}, L.P{L.C{Nu.n123()}, t12}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t11, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n280()}}}], L.P{t11, L.P{L.C{Nu.n61()}, p.P()}}, L.P{L.C{Nu.n300()}, t12}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})))
    case False{} True{} Con{True{}, Nil{}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t14: L.E = L.P{L.V{1n}, L.C{Nu.n342()}}
      +t13: L.E = L.C{Nu.n320()}
      Lo.block.near(Pc.add.of3(), Bind(two, Con{two, Nil{}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.list.at()], 6n, held), w], [L.F{L.P{t13, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n170()}}}], L.P{t13, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{8n}, p.V()}}}}}}}, t14, (g1(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.list.at()], 6n, held), w], [L.F{L.P{t13, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n192()}}}], L.P{t13, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{10n}, p.V()}}}}}}}, L.P{L.C{Nu.n123()}, t14}, (g3(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.list.at()], 6n, held), w], [L.F{L.P{t13, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n238()}}}], L.P{t13, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{16n}, p.V()}}}}}}}, L.P{L.C{Nu.n300()}, t14}, (g4(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})))
    case False{} True{} Con{True{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t16: L.E = L.P{L.V{2n}, L.C{Nu.n248()}}
      +t15: L.E = L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{1n}}}
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(two, Con{two, Con{b, r}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.list.at()], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t15, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{8n}, p.V()}}}}}}}, t16, (g1(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.list.at()], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t15, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{10n}, p.V()}}}}}}}, L.P{L.C{Nu.n123()}, t16}, (g3(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.list.at()], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t15, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{16n}, p.V()}}}}}}}, L.P{L.C{Nu.n300()}, t16}, (g4(By.list.at(), By.Know.nil{}, By.Know.nil{}, 6n, held, (({==}, {==}), {==})), {==})))
    case False{} True{} Con{False{}, Nil{}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t18: L.E = L.P{L.V{1n}, L.C{Nu.n342()}}
      +t17: L.E = L.C{Nu.n320()}
      Lo.block.near(Pc.add.of3(), Bind(two, Con{held, Nil{}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t17, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n170()}}}], L.P{t17, L.P{L.C{Nu.n42()}, p.P()}}, t18, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t17, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n192()}}}], L.P{t17, L.P{L.C{Nu.n47()}, p.P()}}, L.P{L.C{Nu.n123()}, t18}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, held), w], [L.F{L.P{t17, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n238()}}}], L.P{t17, L.P{L.C{Nu.n61()}, p.P()}}, L.P{L.C{Nu.n300()}, t18}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})))
    case False{} True{} Con{False{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t20: L.E = L.P{L.V{2n}, L.C{Nu.n248()}}
      +t19: L.E = L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{1n}}}
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(two, Con{held, Con{b, r}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t19, L.P{L.C{Nu.n42()}, p.P()}}, t20, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t19, L.P{L.C{Nu.n47()}, p.P()}}, L.P{L.C{Nu.n123()}, t20}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, held), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t19, L.P{L.C{Nu.n61()}, p.P()}}, L.P{L.C{Nu.n300()}, t20}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, held, ({==}, {==})), {==})))
    case True{} False{} Nil{}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s)), Ws.Frame.cost(Bind(two, s, c), Tw.Got(held))), Nat.add(w, Nat.add(78n, 264n))) == held : Bool}, hy)
    case True{} False{} Con{True{}, Nil{}}:
      K.ff({Nat.is_le(Nat.add(Pc.add.of3(), Ws.Frame.cost(Bind(two, Con{held, Nil{}}, c), Tw.Got(held))), Nat.add(w, Nat.add(78n, 264n))) == held : Bool}, hy)
    case True{} False{} Con{True{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t23: L.E = L.P{L.V{2n}, L.C{Nu.n248()}}
      +t22: L.E = L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{1n}}}
      +t21: L.E = L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{6n}, L.V{0n}}}}
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(two, Con{held, Con{b, r}}, c), [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [list.at()], 6n, two), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t22, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.P{L.C{8n}, t21}}}}, t23, (g1(list.at(), By.Know.nil{}, By.Know.nil{}, 6n, two, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [list.at()], 6n, two), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t22, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.P{L.C{10n}, t21}}}}, L.P{L.C{Nu.n123()}, t23}, (g3(list.at(), By.Know.nil{}, By.Know.nil{}, 6n, two, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [list.at()], 6n, two), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t22, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.P{L.C{16n}, t21}}}}, L.P{L.C{Nu.n300()}, t23}, (g4(list.at(), By.Know.nil{}, By.Know.nil{}, 6n, two, (({==}, {==}), {==})), {==})))
    case True{} False{} Con{False{}, Nil{}}:
      K.ff({Nat.is_le(Nat.add(Pc.add.of3(), Ws.Frame.cost(Bind(two, Con{two, Nil{}}, c), Tw.Got(held))), Nat.add(w, Nat.add(78n, 264n))) == held : Bool}, hy)
    case True{} False{} Con{False{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t26: L.E = L.P{L.V{2n}, L.C{Nu.n248()}}
      +t25: By.Know = By.Know.at{6n}
      +t24: L.E = L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{1n}}}
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(two, Con{two, Con{b, r}}, c), [t25, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [t25], 6n, two), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t24, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.V{0n}}}}, t26, (g1(t25, By.Know.nil{}, By.Know.nil{}, 6n, two, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [t25], 6n, two), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t24, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{Nu.n123()}, t26}, (g3(t25, By.Know.nil{}, By.Know.nil{}, 6n, two, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [t25], 6n, two), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t24, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{Nu.n300()}, t26}, (g4(t25, By.Know.nil{}, By.Know.nil{}, 6n, two, ({==}, {==})), {==})))
    case True{} True{} Nil{}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s)), Ws.Frame.cost(Bind(held, s, c), Tw.Got(held))), Nat.add(w, Nat.add(78n, 264n))) == held : Bool}, hy)
    case True{} True{} Con{True{}, Nil{}}:
      K.ff({Nat.is_le(Nat.add(Pc.add.of3(), Ws.Frame.cost(Bind(held, Con{held, Nil{}}, c), Tw.Got(held))), Nat.add(w, Nat.add(78n, 264n))) == held : Bool}, hy)
    case True{} True{} Con{True{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t29: L.E = L.P{L.V{2n}, L.C{Nu.n248()}}
      +t28: L.E = L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{1n}}}
      +t27: L.E = L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{6n}, L.V{0n}}}}
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(held, Con{held, Con{b, r}}, c), [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [list.at()], 6n, False{}), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t28, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{8n}, t27}}}}}}}, t29, (g1(list.at(), By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [list.at()], 6n, False{}), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t28, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{10n}, t27}}}}}}}, L.P{L.C{Nu.n123()}, t29}, (g3(list.at(), By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [list.at()], 6n, False{}), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t28, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.P{L.C{13n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{16n}, t27}}}}}}}, L.P{L.C{Nu.n300()}, t29}, (g4(list.at(), By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})))
    case True{} True{} Con{False{}, Nil{}}:
      K.ff({Nat.is_le(Nat.add(Pc.add.of3(), Ws.Frame.cost(Bind(held, s, c), Tw.Got(held))), Nat.add(w, Nat.add(78n, 264n))) == held : Bool}, hy)
    case True{} True{} Con{False{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      +t32: L.E = L.P{L.V{2n}, L.C{Nu.n248()}}
      +t31: By.Know = By.Know.at{6n}
      +t30: L.E = L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{1n}}}
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(held, s, c), [t31, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [t31], 6n, False{}), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t30, L.P{L.C{Nu.n42()}, p.P()}}, t32, (g1(t31, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.mid{}, [t31], 6n, False{}), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t30, L.P{L.C{Nu.n47()}, p.P()}}, L.P{L.C{Nu.n123()}, t32}, (g3(t31, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        L.le([Pc.Cost(c, Pc.Size.large{}, [t31], 6n, False{}), Pc.Len(r), w], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t30, L.P{L.C{Nu.n61()}, p.P()}}, L.P{L.C{Nu.n300()}, t32}, (g4(t31, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))

def Own(+s: Mask(), +f: Cd.Code, +w: Nat) -> Data:
  K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nv.Mask.tail(s))), Tw.Top(Nv.Mask.tail(s), f)), Nat.add(w, Nat.add(78n, Pc.Bare(Nv.Mask.tail(s), 264n, 170n)))))

def bind.own(+two: Bool, +s: Mask(), +c: Cd.Code, +w: Nat, go: Pc.Claims.of2(s, c, w)) -> Own(s, Bind(two, s, c), w):
  Tw.top.le(Nv.Mask.tail(s), Bind(two, s, c), Nat.add(320n, Pc.Charge(Nv.Mask.tail(s))), Nat.add(w, Nat.add(78n, Pc.Bare(Nv.Mask.tail(s), 264n, 170n))), held => hy => bind.at(held, two, s, c, w, go, hy))

# The value runs
# --------------

def lives(+raw: Bool, +z: Pc.Size, +q: Bk.Quan, +s: Mask(), +c: Cd.Code, +sv: Mask(), +cv: Cd.Code, +v: Nat, +w: Nat, val: Pc.Claims.of2(sv, cv, v), body: Pc.Claims.of2(s, c, w)) ->
  Pc.Low(raw, Nv.Mask.or(Nv.Mask.tail(s), sv), Pc.Out.of(raw, Nv.Let.live(q, s, c, sv, cv)), Nat.add(576n, Nat.add(v, w)), z):
  +t = Nv.Mask.tail(s)
  +f = Te.bind.loc(q, s, c)
  +d = Nv.Code.wait(t, sv, f, cv)
  +m = Nat.add(576n, Nat.add(v, w))
  Lo.runs(raw, z, Nv.Mask.or(t, sv), d, m, (%Sweight.or.comm(sv, t) : Lo.Lows(_, d, m); Tw.lows.two(t, sv, f, cv, v, w, 78n, 576n, {\{Bk.Quan.Q0: bind.own(False{}, s, c, w, body); \{Bk.Quan.Q1: bind.own(False{}, s, c, w, body); \{Bk.Quan.Q2: bind.own(True{}, s, c, w, body); \{}}}} : @q2: Bk.Quan -> Own(s, Te.bind.loc(q2, s, c), w)}(q), {==}, val)))

def tail.sum(s: Mask(), z: Pc.Size, +x: Nat, +v: Nat, +w: Nat, h: K.Yes(Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(x, Pc.Charge(s)))), Nat.add(w, Pc.Pot.of2(s, z))))) ->
  K.Yes(Nat.is_le(Nat.add(320n, Nat.add(x, Pc.Charge(Nv.Mask.tail(s)))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Low.pot(False{}, Nv.Mask.tail(s), z)))):
  match s z:
    case Nil{} Pc.Size.small{}:
      L.le([x, w, v], [L.F{L.P{L.C{Nu.n320()}, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n264()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{2n}, L.V{1n}}}, L.C{Nu.n160()}}, (h, {==}))
    case Nil{} Pc.Size.mid{}:
      L.le([x, w, v], [L.F{L.P{L.C{Nu.n320()}, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n320()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{2n}, L.V{1n}}}, L.C{Nu.n164()}}, (h, {==}))
    case Nil{} Pc.Size.large{}:
      L.le([x, w, v], [L.F{L.P{L.C{Nu.n320()}, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n280()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{2n}, L.V{1n}}}, L.C{Nu.n176()}}, (h, {==}))
    case Con{_, Nil{}} Pc.Size.small{}:
      L.le([x, w, v], [L.F{L.P{L.C{Nu.n320()}, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n170()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{2n}, L.V{1n}}}, L.C{Nu.n160()}}, (h, {==}))
    case Con{_, Nil{}} Pc.Size.mid{}:
      L.le([x, w, v], [L.F{L.P{L.C{Nu.n320()}, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n192()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{2n}, L.V{1n}}}, L.C{Nu.n164()}}, (h, {==}))
    case Con{_, Nil{}} Pc.Size.large{}:
      L.le([x, w, v], [L.F{L.P{L.C{Nu.n320()}, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n238()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{2n}, L.V{1n}}}, L.C{Nu.n176()}}, (h, {==}))
    case Con{_, Con{_, +r}} Pc.Size.small{}:
      L.le([x, Pc.Len(r), w, v], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{2n}}}, L.C{25n}}, (h, {==}))
    case Con{_, Con{_, +r}} Pc.Size.mid{}:
      L.le([x, Pc.Len(r), w, v], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{2n}}}, L.C{76n}}, (h, {==}))
    case Con{_, Con{_, +r}} Pc.Size.large{}:
      L.le([x, Pc.Len(r), w, v], [L.F{p.C(), L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.P{L.C{Nu.n576()}, L.P{L.V{3n}, L.V{2n}}}, L.C{190n}}, (h, {==}))

def tail.low(+s: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, +z: Pc.Size, go: Pc.Claim(Nil{}, None{}, False{}, 0n, s, c, w, z)) -> Pc.Low(False{}, Nv.Mask.tail(s), c, Nat.add(576n, Nat.add(v, w)), z):
  +e => +k => +late => he => hk => tail.sum(s, z, Pc.Cost(c, z, [e], k, late), v, w, go(e, By.Know.nil{}, By.Know.nil{}, k, late, ({\{Nil: h2 => h2; \{Con: _ => \{Nil: h2 => (%Equal.sym(By.Know, e, By.Know.nil{}, h2) : Pc.Is.list(_, z); {==}); \{Con: _ => _ => h2 => h2; \{}}}; \{}}} : @s2: Mask() -> @h2: Pc.Is.env(Nv.Mask.tail(s2), e, z) -> Pc.Is.env(s2, e, z)}(s, he), hk)))

def rests(+raw: Bool, +z: Pc.Size, +s: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, body: Pc.Claims.of2(s, c, w)) -> Pc.Low(raw, Nv.Mask.tail(s), Pc.Out.of(raw, Nv.Out.run(Nv.Mask.tail(s), c)), Nat.add(576n, Nat.add(v, w)), z):
  (g1, g2) = body
  (g3, g4) = g2
  Lo.runs(raw, z, Nv.Mask.tail(s), c, Nat.add(576n, Nat.add(v, w)), (tail.low(s, c, v, w, Pc.Size.small{}, g1), (tail.low(s, c, v, w, Pc.Size.mid{}, g3), tail.low(s, c, v, w, Pc.Size.large{}, g4))))

def Ws.let(z, q, raw, x, f, v, w, val, body):
  match q x f:
    case Bk.Quan.Q0{} Nv.Out{_, _, _, _, _} Nv.Out{Nil{}, +c, _, _, _}:
      rests(raw, z, Nil{}, c, v, w, body)
    case Bk.Quan.Q0{} Nv.Out{_, _, _, _, _} Nv.Out{Con{False{}, +s}, +c, _, _, _}:
      rests(raw, z, Con{False{}, s}, c, v, w, body)
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{Con{True{}, +s}, +c, _, _, _}:
      lives(raw, z, q, Con{True{}, s}, c, sv, rv, v, w, val, body)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+s, +c, _, _, _}:
      lives(raw, z, q, s, c, sv, cv, v, w, val, body)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+s, +c, _, _, _}:
      lives(raw, z, q, s, c, sv, cv, v, w, val, body)
