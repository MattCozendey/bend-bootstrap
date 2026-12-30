# flat: a function that takes a pair, the empty one, and terms that take no argument
# ==================================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kt
import ./weight_fun.bend as Fu
import ./weight_lam.bend as La

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Its code
# --------

# an argument
def arg.cost(p: By.Know, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(s, e, z), hp: Pc.Is.list(p, z), go: La.Go(Con{Nv.Pend.two{t}, rest}, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 63n, 69n, 87n), m)) == True{} : Bool}:
  match p z:
    case By.Know.at{+v} Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.at{2n}, a], k, False{})
      +ih = {go(e, By.Know.at{2n}, he, {==}) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.at{2n}, a], k, False{})
      +ih = {go(e, By.Know.at{2n}, he, {==}) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, +u} Pc.Size.small{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Kt.with.max(g, 2n, v2, Nat.add(63n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.at{+f1}, +u} Pc.Size.small{}:
      (hf0, hu) = hp
      +hf = hf0
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, +u} Pc.Size.small{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, +u} Pc.Size.small{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, +u} Pc.Size.small{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.at{+v} Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.at{3n}, a], k, False{})
      +ih = {go(e, By.Know.at{3n}, he, {==}) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{69n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.at{3n}, a], k, False{})
      +ih = {go(e, By.Know.at{3n}, he, {==}) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{69n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, +u} Pc.Size.mid{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Kt.with.max(g, 2n, v2, Nat.add(69n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{69n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{69n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.at{+f1}, +u} Pc.Size.mid{}:
      (hf0, hu) = hp
      +hf = hf0
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{69n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, +u} Pc.Size.mid{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{69n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, +u} Pc.Size.mid{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{69n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, +u} Pc.Size.mid{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{69n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.at{+v} Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.at{6n}, a], k, False{})
      +ih = {go(e, By.Know.at{6n}, he, {==}) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.at{6n}, a], k, False{})
      +ih = {go(e, By.Know.at{6n}, he, {==}) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, +u} Pc.Size.large{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Kt.with.max(g, 2n, v2, Nat.add(87n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.at{+f1}, +u} Pc.Size.large{}:
      (hf0, hu) = hp
      +hf = hf0
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, +u} Pc.Size.large{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, +u} Pc.Size.large{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, +u} Pc.Size.large{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.lab{} +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 63n, 69n, 87n), m)) == True{} : Bool}, hp)
    case By.Know.imm{} +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 63n, 69n, 87n), m)) == True{} : Bool}, hp)

# a pair in place of the next two arguments
def two.cost(p: By.Know, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(s, e, z), hp: Pc.Is.list(p, z), go: La.Go(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, s, c, a, k, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 139n, 162n, 231n), m)) == True{} : Bool}:
  match p z:
    case By.Know.at{+v} Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}}, he, ({==}, ({==}, ({==}, {==})))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{139n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}}, he, ({==}, ({==}, ({==}, {==})))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{139n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Pc.Size.small{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}}, he, ({==}, ({==}, ({==}, hu)))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, By.Price(x, 1n), By.Price(u, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{139n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (La.list.seven(u, Pc.Size.small{}, hu), {==}))))
    case By.Know.at{+v} Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}}, he, ({==}, ({==}, ({==}, {==})))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{162n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}}, he, ({==}, ({==}, ({==}, {==})))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{162n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Pc.Size.mid{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}}, he, ({==}, ({==}, ({==}, hu)))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, By.Price(x, 2n), By.Price(u, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{162n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (La.list.seven(u, Pc.Size.mid{}, hu), {==}))))
    case By.Know.at{+v} Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}}, he, ({==}, ({==}, ({==}, {==})))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{231n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}}, he, ({==}, ({==}, ({==}, {==})))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{231n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Pc.Size.large{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}}, he, ({==}, ({==}, ({==}, hu)))) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Li.lin([g, v2, m, By.Price(x, 5n), By.Price(u, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{231n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (La.list.seven(u, Pc.Size.large{}, hu), {==}))))
    case By.Know.lab{} +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 139n, 162n, 231n), m)) == True{} : Bool}, hp)
    case By.Know.imm{} +z0:
      K.ff({Nat.is_le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 139n, 162n, 231n), m)) == True{} : Bool}, hp)

# its own list
def near.cost(z: Pc.Size, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +g: Nat, +m: Nat, he: Pc.Is.env(s, e, z), go: La.Go([Nv.Pend.two{t}], None{}, s, c, By.Know.nil{}, 2n, g, m, z)) ->
  {Nat.is_le(Nat.add(g, Fu.Near.cost(Nv.Prj.code([Nv.Pend.arg{t}], c), e, z)), Nat.add(2n, m)) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}], 2n, False{})
      +ih = {go(e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, he, ({==}, {==})) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Kt.with.max(g, 2n, v2, Nat.add(2n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}], 2n, False{})
      +ih = {go(e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, he, ({==}, {==})) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Kt.with.max(g, 2n, v2, Nat.add(2n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}], 2n, False{})
      +ih = {go(e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, he, ({==}, {==})) : {Nat.is_le(Nat.add(g, v2), m) == True{} : Bool}}
      Kt.with.max(g, 2n, v2, Nat.add(2n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})))

# Arguments on the path
# ---------------------

# a term on the path whose part is not may take one argument
def Extra(path: Bool, on: Bool, z: Pc.Size) -> Nat:
  match path on:
    case True{} False{}:
      Pc.Path.pay(True{}, 1n, z)
    case _ _:
      0n

def pays(path: Bool, on: Bool, z: Pc.Size, +n: Nat, +m: Nat, h: Pc.Ok(Ws.Prj.pays(path, on, n, m))) -> {Nat.is_le(Pc.Path.pay(path, m, z), Nat.add(Pc.Path.pay(on, n, z), Extra(path, on, z))) == True{} : Bool}:
  match path on z:
    case False{} False{} _:
      {==}
    case False{} True{} +z0:
      K.ff({Nat.is_le(0n, Nat.add(Pc.Path.pay(True{}, n, z0), 0n)) == True{} : Bool}, h)
    case True{} True{} Pc.Size.small{}:
      Li.lin([m, n], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, {==}, (h, {==}))
    case True{} False{} Pc.Size.small{}:
      Li.lin([m], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{278n}}, {==}, (h, {==}))
    case True{} True{} Pc.Size.mid{}:
      Li.lin([m, n], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, {==}, (h, {==}))
    case True{} False{} Pc.Size.mid{}:
      Li.lin([m], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{273n}}, {==}, (h, {==}))
    case True{} True{} Pc.Size.large{}:
      Li.lin([m, n], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, {==}, (h, {==}))
    case True{} False{} Pc.Size.large{}:
      Li.lin([m], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{12n}}, {==}, (h, {==}))

def sum.arg(path: Bool, on: Bool, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +n: Nat, +m: Nat, h: Pc.Ok(Ws.Prj.pays(path, on, n, m))) ->
  {Nat.is_le(Nat.add(Pc.Size.pick(z, 63n, 69n, 87n), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, on, s, z), Extra(path, on, z))), Nat.add(256n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z))) == True{} : Bool}:
  match path on s z:
    case False{} False{} Nil{} Pc.Size.small{}:
      {==}
    case False{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case False{} False{} Nil{} Pc.Size.large{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.small{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.large{}:
      {==}
    case True{} True{} Nil{} Pc.Size.small{}:
      {==}
    case True{} True{} Nil{} Pc.Size.mid{}:
      {==}
    case True{} True{} Nil{} Pc.Size.large{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.small{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.mid{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.large{}:
      {==}
    case True{} False{} Nil{} Pc.Size.small{}:
      {==}
    case True{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case True{} False{} Nil{} Pc.Size.large{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.small{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.large{}:
      {==}
    case False{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 63n, 69n, 87n), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, True{}, s0, z0), 0n)), Nat.add(256n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, h)

def sum.two(path: Bool, on: Bool, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +n: Nat, +m: Nat, h: Pc.Ok(Ws.Prj.pays(path, on, n, m))) ->
  {Nat.is_le(Nat.add(Pc.Size.pick(z, 139n, 162n, 231n), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, on, s, z), Extra(path, on, z))), Nat.add(256n, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, s, z))) == True{} : Bool}:
  match path on s z:
    case False{} False{} Nil{} Pc.Size.small{}:
      {==}
    case False{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case False{} False{} Nil{} Pc.Size.large{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.small{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.large{}:
      {==}
    case True{} True{} Nil{} Pc.Size.small{}:
      {==}
    case True{} True{} Nil{} Pc.Size.mid{}:
      {==}
    case True{} True{} Nil{} Pc.Size.large{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.small{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.mid{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.large{}:
      {==}
    case True{} False{} Nil{} Pc.Size.small{}:
      {==}
    case True{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case True{} False{} Nil{} Pc.Size.large{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.small{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.large{}:
      {==}
    case False{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 139n, 162n, 231n), Nat.add(Pc.Pot(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, True{}, s0, z0), 0n)), Nat.add(256n, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, h)

def sum.fields(path: Bool, on: Bool, s: List<&2, Bool>, z: Pc.Size, +me: Pc.Me(), +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +n: Nat, +m: Nat, h: Pc.Ok(Ws.Prj.pays(path, on, n, m))) ->
  {Nat.is_le(Nat.add(Pc.Size.pick(z, 80n, 80n, 112n), Nat.add(Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, on, s, z), Extra(path, on, z))), Nat.add(256n, Pc.Pot(Con{Nv.Pend.fields{1n+f, t}, rest}, me, path, s, z))) == True{} : Bool}:
  match path on s z:
    case False{} False{} Nil{} Pc.Size.small{}:
      {==}
    case False{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case False{} False{} Nil{} Pc.Size.large{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.small{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case False{} False{} Con{_, _} Pc.Size.large{}:
      {==}
    case True{} True{} Nil{} Pc.Size.small{}:
      {==}
    case True{} True{} Nil{} Pc.Size.mid{}:
      {==}
    case True{} True{} Nil{} Pc.Size.large{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.small{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.mid{}:
      {==}
    case True{} True{} Con{_, _} Pc.Size.large{}:
      {==}
    case True{} False{} Nil{} Pc.Size.small{}:
      {==}
    case True{} False{} Nil{} Pc.Size.mid{}:
      {==}
    case True{} False{} Nil{} Pc.Size.large{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.small{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.mid{}:
      {==}
    case True{} False{} Con{_, _} Pc.Size.large{}:
      {==}
    case False{} True{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Size.pick(z0, 80n, 80n, 112n), Nat.add(Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, True{}, s0, z0), 0n)), Nat.add(256n, Pc.Pot(Con{Nv.Pend.fields{1n+f, t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, h)

def fields.more(+f: Nat, z: Pc.Size) -> {Nat.is_le(Pc.Fields.all(1n+f, z), Nat.add(Pc.Size.pick(z, 80n, 80n, 112n), Pc.Fields.all(f, z))) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      Li.lin([f], Nil{}, Li.Ex.mul{80n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{80n}, Li.Ex.mul{80n, Li.Ex.v{0n}}}, {==}, {==})
    case Pc.Size.mid{}:
      Li.lin([f], Nil{}, Li.Ex.mul{80n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{80n}, Li.Ex.mul{80n, Li.Ex.v{0n}}}, {==}, {==})
    case Pc.Size.large{}:
      Li.lin([f], Nil{}, Li.Ex.mul{112n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{112n}, Li.Ex.mul{112n, Li.Ex.v{0n}}}, {==}, {==})

def sum.near(s: List<&2, Bool>, z: Pc.Size, +t: Bool) -> {Nat.is_le(Nat.add(2n, Pc.Pot([Nv.Pend.two{t}], None{}, False{}, s, z)), Nat.add(256n, Fu.Near.pot(s, z))) == True{} : Bool}:
  match s z:
    case Nil{} Pc.Size.small{}:
      {==}
    case Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} Pc.Size.large{}:
      {==}
    case Con{_, _} Pc.Size.small{}:
      {==}
    case Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{_, _} Pc.Size.large{}:
      {==}

# a part is on the path only when the term is
def prj.on(path: Bool, on: Bool, +n: Nat, +m: Nat, h: Pc.Ok(Ws.Prj.pays(path, on, n, m))) -> Pc.Ok(Bool.or(Bool.not(on), path)):
  match path on:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ff(Pc.Ok(Bool.or(Bool.not(True{}), False{})), h)

def arg.of(+me: Pc.Me(), +path: Bool, +on: Bool, +n: Nat, +m: Nat, +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +pay: Pc.Ok(Ws.Prj.pays(path, on, n, m)), h: K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, on, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), 0n), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(Nat.add(256n, w), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +v = Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, False{})
  +r0 = Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, on, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, path, s, z)
  +x = Pc.Path.pay(on, n, z)
  +y = Pc.Path.pay(path, m, z)
  +i = Extra(path, on, z)
  +u = Pc.Charge(s)
  +d = Pc.Size.pick(z, 63n, 69n, 87n)
  +cost = {arg.cost(p, z, me, rest, s, c, t, e, a, k, La.Beside(Con{Nv.Pend.two{t}, rest}, on, n, s, z), Nat.add(w, r0), he, hp, La.go.of(Con{Nv.Pend.two{t}, rest}, me, on, n, s, c, w, z, a, k, Pc.a.to(path, on, a, z, ha, prj.on(path, on, n, m, pay)), hk, kid)) : {Nat.is_le(Nat.add(La.Beside(Con{Nv.Pend.two{t}, rest}, on, n, s, z), v), Nat.add(d, Nat.add(w, r0))) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(y, 0n), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, _), u))), Nat.add(Nat.add(256n, w), r1)) == True{} : Bool}
  Li.lin([x, u, v, d, w, r0, i, r1, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{7n}}}, Li.Hy{1n, Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{6n}}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{4n}}, Li.Ex.v{7n}}, {==}, (cost, (sum.arg(path, on, s, z, me, t, f, rest, n, m, pay), (pays(path, on, z, n, m, pay), {==}))))

def two.of(+me: Pc.Me(), +path: Bool, +on: Bool, +n: Nat, +m: Nat, +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +pay: Pc.Ok(Ws.Prj.pays(path, on, n, m)), h: K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, on, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), 0n), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(Nat.add(256n, w), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +v = Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, False{})
  +r0 = Pc.Pot(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, on, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, path, s, z)
  +x = Pc.Path.pay(on, n, z)
  +y = Pc.Path.pay(path, m, z)
  +i = Extra(path, on, z)
  +u = Pc.Charge(s)
  +d = Pc.Size.pick(z, 139n, 162n, 231n)
  +cost = {two.cost(p, z, me, rest, s, c, t, e, a, k, La.Beside(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, on, n, s, z), Nat.add(w, r0), he, hp, La.go.of(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, on, n, s, c, w, z, a, k, Pc.a.to(path, on, a, z, ha, prj.on(path, on, n, m, pay)), hk, kid)) : {Nat.is_le(Nat.add(La.Beside(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, on, n, s, z), v), Nat.add(d, Nat.add(w, r0))) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(y, 0n), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, _), u))), Nat.add(Nat.add(256n, w), r1)) == True{} : Bool}
  Li.lin([x, u, v, d, w, r0, i, r1, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{7n}}}, Li.Hy{1n, Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{6n}}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{4n}}, Li.Ex.v{7n}}, {==}, (cost, (sum.two(path, on, s, z, me, t, f, rest, n, m, pay), (pays(path, on, z, n, m, pay), {==}))))

def fields.of(+me: Pc.Me(), +path: Bool, +on: Bool, +n: Nat, +m: Nat, +t: Bool, +f: Nat, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +pay: Pc.Ok(Ws.Prj.pays(path, on, n, m)), h: K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool})), kid: Pc.Claim(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, on, n, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, m, z), Pc.Fields.all(1n+f, z)), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.fields{1n+f, t}, rest}, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(Nat.add(256n, w), Pc.Pot(Con{Nv.Pend.fields{1n+f, t}, rest}, me, path, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, hp) = h1
  (h3, hl) = h2
  (ha, hk) = h3
  +v = Pc.Cost(Nv.Prj.code(Con{Nv.Pend.fields{1n+f, t}, rest}, c), z, [e, p, a], k, False{})
  +r0 = Pc.Pot(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, on, s, z)
  +r1 = Pc.Pot(Con{Nv.Pend.fields{1n+f, t}, rest}, me, path, s, z)
  +x = Pc.Path.pay(on, n, z)
  +y = Pc.Path.pay(path, m, z)
  +i = Extra(path, on, z)
  +u = Pc.Charge(s)
  +d = Pc.Size.pick(z, 80n, 80n, 112n)
  +q = Pc.Fields.all(f, z)
  +q1 = Pc.Fields.all(1n+f, z)
  ks = {La.go.of(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, on, n, s, c, w, z, a, k, Pc.a.to(path, on, a, z, ha, prj.on(path, on, n, m, pay)), hk, kid) : La.Go(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me, s, c, a, k, La.Beside(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, on, n, s, z), Nat.add(w, r0), z)}
  +cost = {ks(e, p, he, hp) : {Nat.is_le(Nat.add(La.Beside(Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, on, n, s, z), v), Nat.add(w, r0)) == True{} : Bool}}
  %Equal.sym(Bool, late, False{}, hl) : {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(y, Pc.Fields.all(1n+f, z)), Nat.add(Pc.Cost(Nv.Prj.code(Con{Nv.Pend.fields{1n+f, t}, rest}, c), z, [e, p, a], k, _), u))), Nat.add(Nat.add(256n, w), r1)) == True{} : Bool}
  Li.lin([x, q, u, v, w, r0, q1, d, i, r1, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{9n}}}, Li.Hy{1n, Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{8n}}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{4n}}, Li.Ex.v{9n}}, {==}, (cost, (fields.more(f, z), (sum.fields(path, on, s, z, me, t, f, rest, n, m, pay), (pays(path, on, z, n, m, pay), {==})))))

def near.of(+n: Nat, +t: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Pc.Size, kid: Pc.Claim([Nv.Pend.two{t}], None{}, False{}, n, s, c, w, z)) -> Fu.Body(s, Nv.Prj.code([Nv.Pend.arg{t}], c), Nat.add(256n, w), z):
  +y => +hy =>
    +v = Fu.Near.cost(Nv.Prj.code([Nv.Pend.arg{t}], c), y, z)
    +u = Pc.Charge(s)
    +r0 = Pc.Pot([Nv.Pend.two{t}], None{}, False{}, s, z)
    +r1 = Fu.Near.pot(s, z)
    Li.lin([u, v, w, r0, r1], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{256n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}, {==}, (near.cost(z, s, c, t, y, La.Beside([Nv.Pend.two{t}], False{}, n, s, z), Nat.add(w, r0), hy, La.go.of([Nv.Pend.two{t}], None{}, False{}, n, s, c, w, z, By.Know.nil{}, 2n, La.nil.seven(z), {==}, kid)), (sum.near(s, z, t), {==})))

def prj.of(ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, on: Bool, +z: Pc.Size, +n: Nat, +m: Nat, +raw: Bool, +s: List<&2, Bool>, +c: Cd.Code, +r0: Cd.Code, +a0: Cd.Code, +sp: Nv.Spine, +w: Nat, +f0: Nat, pends: Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Fields.ok(1n+f0, ds))), tree: Pc.Ok(Ws.Path.ok(path, me)), +pay: Pc.Ok(Ws.Prj.pays(path, on, n, m)),
  body: Pc.Claims(Nv.Prj.rest(Nv.Pend.some(ds)), me, on, n, s, c, w)) ->
  Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Prj.out(me, ds, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(me, ds, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z):
  match ds me path on:
    case Nil{} None{} False{} False{}:
      (k1, k0) = body
      (k2, k3) = k0
      Fu.value(raw, z, m, False{}, s, Nv.Prj.code([Nv.Pend.arg{False{}}], c), Nat.add(256n, w), (near.of(n, False{}, s, c, w, Pc.Size.small{}, k1), (near.of(n, False{}, s, c, w, Pc.Size.mid{}, k2), near.of(n, False{}, s, c, w, Pc.Size.large{}, k3))))
    case Nil{} None{} False{} True{}:
      Empty.absurd(Pc.Claim(Nil{}, None{}, False{}, m, Pc.Out.needs(Nv.Prj.out(None{}, Nil{}, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(None{}, Nil{}, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z), K.ff(Empty, pay))
    case Nil{} None{} True{} +on0:
      Empty.absurd(Pc.Claim(Nil{}, None{}, True{}, m, Pc.Out.needs(Nv.Prj.out(None{}, Nil{}, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(None{}, Nil{}, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z), K.ff(Empty, tree))
    case Nil{} Some{+k0} +path0 +on0:
      Fu.tree(raw, z, path0, k0, m, False{}, s, Nv.Prj.code([Nv.Pend.arg{False{}}], c), Nat.add(256n, w),
        +e => +p => +a => +k => +late => h => arg.of(Some{k0}, path0, on0, n, m, False{}, 0n, Nil{}, s, c, w, z, e, p, a, k, late, pay, h, La.claim.at(z, [Nv.Pend.two{False{}}], Some{k0}, on0, n, s, c, w, body)))
    case Con{Nv.Pend.arg{+t}, +rest} +me0 +path0 +on0:
      Fu.wait(raw, z, path0, Nv.Pend.arg{t}, rest, me0, m, False{}, s, Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), Nat.add(256n, w),
        +e => +p => +a => +k => +late => h => arg.of(me0, path0, on0, n, m, t, 0n, rest, s, c, w, z, e, p, a, k, late, pay, h, La.claim.at(z, Con{Nv.Pend.two{t}, rest}, me0, on0, n, s, c, w, body)))
    case Con{Nv.Pend.two{+t}, +rest} +me0 +path0 +on0:
      Fu.wait(raw, z, path0, Nv.Pend.two{t}, rest, me0, m, False{}, s, Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), Nat.add(256n, w),
        +e => +p => +a => +k => +late => h => two.of(me0, path0, on0, n, m, t, 0n, rest, s, c, w, z, e, p, a, k, late, pay, h, La.claim.at(z, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me0, on0, n, s, c, w, body)))
    case Con{Nv.Pend.fields{1n+(+f), +t}, +rest} +me0 +path0 +on0:
      Fu.wait(raw, z, path0, Nv.Pend.fields{1n+f, t}, rest, me0, m, False{}, s, Nv.Prj.code(Con{Nv.Pend.fields{1n+f, t}, rest}, c), Nat.add(256n, w),
        +e => +p => +a => +k => +late => h => fields.of(me0, path0, on0, n, m, t, f, rest, s, c, w, z, e, p, a, k, late, pay, h, La.claim.at(z, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{f, t}, rest}}, me0, on0, n, s, c, w, body)))
    case Con{Nv.Pend.fields{0n, +t}, +rest} +me0 +path0 +on0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.fields{0n, t}, rest}, me0, path0, m, Pc.Out.needs(Nv.Prj.out(me0, Con{Nv.Pend.fields{0n, t}, rest}, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(me0, Con{Nv.Pend.fields{0n, t}, rest}, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z), K.ff(Empty, pends))
    case Con{Nv.Pend.field{+t}, +rest} +me0 +path0 +on0:
      Empty.absurd(Pc.Claim(Con{Nv.Pend.field{t}, rest}, me0, path0, m, Pc.Out.needs(Nv.Prj.out(me0, Con{Nv.Pend.field{t}, rest}, Nv.Out{s, c, r0, a0, sp})), Pc.Out.of(raw, Nv.Prj.out(me0, Con{Nv.Pend.field{t}, rest}, Nv.Out{s, c, r0, a0, sp})), Nat.add(256n, w), z), K.ff(Empty, pends))

def Ws.prj(z, ds, me, path, on, n, m, raw, b, w, f, pends, tree, pay, least, body):
  match b:
    case Nv.Out{+s, +c, +r0, +a0, +sp}:
      prj.of(ds, me, path, on, z, n, m, raw, s, c, r0, a0, sp, w, f, pends, tree, pay, body)

# The function that no label reaches
# ----------------------------------

def none.body(z: Pc.Size) -> Fu.Body(Nil{}, Cd.Code.stuck{}, 192n, z):
  match z:
    case Pc.Size.small{}:
      +y => +hy => {==}
    case Pc.Size.mid{}:
      +y => +hy => {==}
    case Pc.Size.large{}:
      +y => +hy => {==}

def none.nil(path: Bool, z: Pc.Size, late: Bool, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, me: Pc.Me(), h: K.P2(K.P2({e == By.Know.nil{} : By.Know}, Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool}))) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 0n, z), Pc.Fields.pay(Nil{}, z)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z, [e, p, a], k, late), 0n))), Nat.add(192n, Pc.Pot(Nil{}, me, path, Nil{}, z))) == True{} : Bool}:
  match path z late me:
    case False{} Pc.Size.small{} False{} None{}:
      {==}
    case False{} Pc.Size.small{} False{} Some{_}:
      {==}
    case False{} Pc.Size.mid{} False{} None{}:
      {==}
    case False{} Pc.Size.mid{} False{} Some{_}:
      {==}
    case False{} Pc.Size.large{} False{} None{}:
      {==}
    case False{} Pc.Size.large{} False{} Some{_}:
      {==}
    case True{} Pc.Size.small{} False{} None{}:
      {==}
    case True{} Pc.Size.small{} False{} Some{_}:
      {==}
    case True{} Pc.Size.mid{} False{} None{}:
      {==}
    case True{} Pc.Size.mid{} False{} Some{_}:
      {==}
    case True{} Pc.Size.large{} False{} None{}:
      {==}
    case True{} Pc.Size.large{} False{} Some{_}:
      {==}
    case +path0 +z0 True{} +me0:
      (_, h2) = h
      (_, hl) = h2
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(Nil{}, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, True{}), 0n))), Nat.add(192n, Pc.Pot(Nil{}, me0, path0, Nil{}, z0))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hl))

def none.own(+ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, z: Pc.Size, late: Bool, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, ok: Pc.Ok(Pc.Pends.ok(ds)), h: K.P2(K.P2({e == By.Know.nil{} : By.Know}, Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), Pc.A.most(path)) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool}))) ->
  {Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, 0n, z), Pc.Fields.pay(ds, z)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z, [e, p, a], k, late), 0n))), Nat.add(192n, Pc.Pot(ds, me, path, Nil{}, z))) == True{} : Bool}:
  match ds me path z late:
    case Con{Nv.Pend.arg{_}, _} None{} False{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} False{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} True{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} True{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} None{} True{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} False{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} True{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.arg{+t}, +rest} +me0 +path0 +z0 True{}:
      (_, h2) = h
      (_, hl) = h2
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(Con{Nv.Pend.arg{t}, rest}, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, True{}), 0n))), Nat.add(192n, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me0, path0, Nil{}, z0))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hl))
    case Con{Nv.Pend.two{_}, _} None{} False{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} False{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} False{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} True{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} True{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} None{} True{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} False{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} False{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} False{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} True{} Pc.Size.small{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} True{} Pc.Size.mid{} False{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} True{} Pc.Size.large{} False{}:
      {==}
    case Con{Nv.Pend.two{+t}, +rest} +me0 +path0 +z0 True{}:
      (_, h2) = h
      (_, hl) = h2
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(Con{Nv.Pend.two{t}, rest}, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, True{}), 0n))), Nat.add(192n, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me0, path0, Nil{}, z0))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hl))
    case Con{Nv.Pend.field{+t}, +rest} +me0 +path0 +z0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(Con{Nv.Pend.field{t}, rest}, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, late0), 0n))), Nat.add(192n, Pc.Pot(Con{Nv.Pend.field{t}, rest}, me0, path0, Nil{}, z0))) == True{} : Bool}, ok)
    case Con{Nv.Pend.fields{+f, +t}, +rest} +me0 +path0 +z0 +late0:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path0, 0n, z0), Pc.Fields.pay(Con{Nv.Pend.fields{f, t}, rest}, z0)), Nat.add(Pc.Cost(Cd.Code.stuck{}, z0, [e, p, a], k, late0), 0n))), Nat.add(192n, Pc.Pot(Con{Nv.Pend.fields{f, t}, rest}, me0, path0, Nil{}, z0))) == True{} : Bool}, ok)
    case Nil{} None{} +path0 +z0 +late0:
      none.nil(path0, z0, late0, e, p, a, k, None{}, h)
    case Nil{} Some{+k0} +path0 +z0 +late0:
      none.nil(path0, z0, late0, e, p, a, k, Some{k0}, h)

def efq.of(ds: List<&2, Nv.Pend>, me: Pc.Me(), path: Bool, +z: Pc.Size, +raw: Bool, ok: Pc.Ok(Pc.Pends.ok(ds)), tree: Pc.Ok(Ws.Path.ok(path, me))) ->
  Pc.Claim(ds, me, path, 0n, Pc.Out.needs(Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{})), Pc.Out.of(raw, Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{})), 192n, z):
  match ds me path:
    case Nil{} None{} False{}:
      Fu.value(raw, z, 0n, False{}, Nil{}, Cd.Code.stuck{}, 192n, (none.body(Pc.Size.small{}), (none.body(Pc.Size.mid{}), none.body(Pc.Size.large{}))))
    case Nil{} None{} True{}:
      Empty.absurd(Pc.Claim(Nil{}, None{}, True{}, 0n, Pc.Out.needs(Nv.Fun.out(Nil{}, None{}, False{}, Nil{}, Cd.Code.stuck{})), Pc.Out.of(raw, Nv.Fun.out(Nil{}, None{}, False{}, Nil{}, Cd.Code.stuck{})), 192n, z), K.ff(Empty, tree))
    case Nil{} Some{+k0} +path0:
      Fu.tree(raw, z, path0, k0, 0n, False{}, Nil{}, Cd.Code.stuck{}, 192n, +e => +p => +a => +k => +late => h => none.own([Nv.Pend.arg{False{}}], Some{k0}, path0, z, late, e, p, a, k, {==}, h))
    case Con{+d, +rest} +me0 +path0:
      +ok0 = ok
      Fu.wait(raw, z, path0, d, rest, me0, 0n, False{}, Nil{}, Cd.Code.stuck{}, 192n, +e => +p => +a => +k => +late => h => none.own(Con{d, rest}, me0, path0, z, late, e, p, a, k, ok0, h))

def Ws.efq(z, ds, me, path, raw, pends, tree):
  efq.of(ds, me, path, z, raw, pends, tree)

# A term that takes no argument on the path
# -----------------------------------------

def none.pot(ds: List<&2, Nv.Pend>, me: Pc.Me(), s: List<&2, Bool>, z: Pc.Size, tree: Pc.Ok(Nv.Me.tree(me))) -> {Nat.is_le(Nat.add(Pc.Path.pay(True{}, 0n, z), Pc.Pot(ds, me, False{}, s, z)), Pc.Pot(ds, me, True{}, s, z)) == True{} : Bool}:
  match ds me s z:
    case Nil{} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Nil{} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Nil{} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Nil{} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.field{_}, _} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Nil{} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Nil{} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Nil{} Pc.Size.large{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Con{_, _} Pc.Size.small{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Con{_, _} Pc.Size.mid{}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Some{_} Con{_, _} Pc.Size.large{}:
      {==}
    case +ds0 None{} +s0 +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(True{}, 0n, z0), Pc.Pot(ds0, None{}, False{}, s0, z0)), Pc.Pot(ds0, None{}, True{}, s0, z0)) == True{} : Bool}, tree)

def Ws.none(z, ds, me, s, c, w, tree, own):
  +e => +p => +a => +k => +late => h =>
    +x = Pc.Path.pay(True{}, 0n, z)
    +f = Pc.Fields.pay(ds, z)
    +v = Nat.add(Pc.Cost(c, z, Pc.Env.of(ds, me, e, p, a), k, late), Pc.Charge(s))
    +r0 = Pc.Pot(ds, me, False{}, s, z)
    +r1 = Pc.Pot(ds, me, True{}, s, z)
    Li.lin([f, v, w, r0, x, r1], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}, {==}, (own(e, p, a, k, late, Pc.place.off(ds, me, True{}, s, e, p, a, k, late, z, h)), (none.pot(ds, me, s, z, tree), {==})))
