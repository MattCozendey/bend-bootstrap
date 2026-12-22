# flat: a function that takes a pair, the empty one, and terms that take no argument
# ==================================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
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
  Le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 60n, 66n, 84n), m)):
  match p z:
    case By.Know.at{+v} Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.at{2n}, a], k, False{})
      +ih = {go(e, By.Know.at{2n}, he, {==}) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{60n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.at{2n}, a], k, False{})
      +ih = {go(e, By.Know.at{2n}, he, {==}) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{60n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, +u} Pc.Size.small{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Kt.with.max(g, 2n, v2, Nat.add(60n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{60n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{60n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.at{+f1}, +u} Pc.Size.small{}:
      (hf0, hu) = hp
      +hf = hf0
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{60n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, +u} Pc.Size.small{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{60n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, +u} Pc.Size.small{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{60n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, +u} Pc.Size.small{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{60n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.at{+v} Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.at{3n}, a], k, False{})
      +ih = {go(e, By.Know.at{3n}, he, {==}) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.at{3n}, a], k, False{})
      +ih = {go(e, By.Know.at{3n}, he, {==}) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, +u} Pc.Size.mid{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Kt.with.max(g, 2n, v2, Nat.add(66n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.at{+f1}, +u} Pc.Size.mid{}:
      (hf0, hu) = hp
      +hf = hf0
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, +u} Pc.Size.mid{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, +u} Pc.Size.mid{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, +u} Pc.Size.mid{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.at{+v} Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.at{6n}, a], k, False{})
      +ih = {go(e, By.Know.at{6n}, he, {==}) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{84n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.at{6n}, a], k, False{})
      +ih = {go(e, By.Know.at{6n}, he, {==}) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}, Li.Ex.add{Li.Ex.k{84n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.lab{}, +u} Pc.Size.large{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Kt.with.max(g, 2n, v2, Nat.add(84n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{84n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{84n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case By.Know.list{By.Know.at{+f1}, +u} Pc.Size.large{}:
      (hf0, hu) = hp
      +hf = hf0
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, f1], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{84n}, Li.Ex.v{2n}}, {==}, (ih, (hf, {==})))
    case By.Know.list{By.Know.list{+f1, +f2}, +u} Pc.Size.large{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{84n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.nil{}, +u} Pc.Size.large{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{84n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{By.Know.imm{}, +u} Pc.Size.large{}:
      (_, hu) = hp
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, u, a], k, False{})
      +ih = {go(e, u, he, hu) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.k{84n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.lab{} +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 60n, 66n, 84n), m)), hp)
    case By.Know.imm{} +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.arg{t}, rest}, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 60n, 66n, 84n), m)), hp)

# a pair in place of the next two arguments
def two.cost(p: By.Know, z: Pc.Size, +me: Pc.Me(), +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +a: By.Know, +k: Nat, +g: Nat, +m: Nat, he: Pc.Is.env(s, e, z), hp: Pc.Is.list(p, z), go: La.Go(Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}, me, s, c, a, k, g, m, z)) ->
  Le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z, [e, p, a], k, False{})), Nat.add(Pc.Size.pick(z, 136n, 159n, 228n), m)):
  match p z:
    case By.Know.at{+v} Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}}, he, ({==}, ({==}, ({==}, {==})))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{136n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, By.Know.at{2n}}}}, he, ({==}, ({==}, ({==}, {==})))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{136n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Pc.Size.small{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{6n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{6n}, u}}}, he, ({==}, ({==}, ({==}, hu)))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, By.Price(x, 1n), By.Price(u, 1n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{136n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (La.list.seven(u, Pc.Size.small{}, hu), {==}))))
    case By.Know.at{+v} Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}}, he, ({==}, ({==}, ({==}, {==})))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{159n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, By.Know.at{3n}}}}, he, ({==}, ({==}, ({==}, {==})))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{159n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Pc.Size.mid{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{7n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{7n}, u}}}, he, ({==}, ({==}, ({==}, hu)))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, By.Price(x, 2n), By.Price(u, 2n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{56n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{159n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (La.list.seven(u, Pc.Size.mid{}, hu), {==}))))
    case By.Know.at{+v} Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}}, he, ({==}, ({==}, ({==}, {==})))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{228n}, Li.Ex.v{2n}}, {==}, (ih, (hp, {==})))
    case By.Know.nil{} Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, By.Know.at{6n}}}}, he, ({==}, ({==}, ({==}, {==})))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{228n}, Li.Ex.v{2n}}, {==}, (ih, {==}))
    case By.Know.list{+x, +u} Pc.Size.large{}:
      (hx0, hu0) = hp
      +hx = hx0
      +hu = hu0
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}}, a], k, False{})
      +ih = {go(e, By.Know.list{By.Know.at{10n}, By.Know.list{By.Know.lab{}, By.Know.list{By.Know.at{10n}, u}}}, he, ({==}, ({==}, ({==}, hu)))) : Le(Nat.add(g, v2), m)}
      Li.lin([g, v2, m, By.Price(x, 5n), By.Price(u, 5n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{3n, Li.Ex.v{3n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{228n}, Li.Ex.v{2n}}, {==}, (ih, (hx, (La.list.seven(u, Pc.Size.large{}, hu), {==}))))
    case By.Know.lab{} +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z0, [e, By.Know.lab{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 136n, 159n, 228n), m)), hp)
    case By.Know.imm{} +z0:
      K.ff(Le(Nat.add(g, Pc.Cost(Nv.Prj.code(Con{Nv.Pend.two{t}, rest}, c), z0, [e, By.Know.imm{}, a], k, False{})), Nat.add(Pc.Size.pick(z0, 136n, 159n, 228n), m)), hp)

# its own list
def near.cost(z: Pc.Size, +s: List<&2, Bool>, +c: Cd.Code, +t: Bool, +e: By.Know, +g: Nat, +m: Nat, he: Pc.Is.env(s, e, z), go: La.Go([Nv.Pend.two{t}], None{}, s, c, By.Know.nil{}, 2n, g, m, z)) ->
  Le(Nat.add(g, Fu.Near.cost(Nv.Prj.code([Nv.Pend.arg{t}], c), e, z)), Nat.add(2n, m)):
  match z:
    case Pc.Size.small{}:
      +v2 = Pc.Cost(c, Pc.Size.small{}, [e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}], 2n, False{})
      +ih = {go(e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, he, ({==}, {==})) : Le(Nat.add(g, v2), m)}
      Kt.with.max(g, 2n, v2, Nat.add(2n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Pc.Size.mid{}:
      +v2 = Pc.Cost(c, Pc.Size.mid{}, [e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}], 2n, False{})
      +ih = {go(e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, he, ({==}, {==})) : Le(Nat.add(g, v2), m)}
      Kt.with.max(g, 2n, v2, Nat.add(2n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})))
    case Pc.Size.large{}:
      +v2 = Pc.Cost(c, Pc.Size.large{}, [e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}], 2n, False{})
      +ih = {go(e, By.Know.list{By.Know.at{2n}, By.Know.nil{}}, he, ({==}, {==})) : Le(Nat.add(g, v2), m)}
      Kt.with.max(g, 2n, v2, Nat.add(2n, m), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})), Li.lin([g, v2, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ih, {==})))

