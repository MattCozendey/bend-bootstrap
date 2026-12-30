# flat: what the match behind the fields costs
# ============================================
#
# Behind the last field of a constructor stands the label (), which the code knows. So there is
# no test, and the case takes the arguments that waited.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./weight_nums.bend as Nu
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_trim.bend as Tr
import ./weight_fun.bend as Fn
import ./weight_mat.bend as Ma

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# no field is left to pay for
def fields.zero(z: Pc.Size) -> {Nat.is_le(Pc.Fields.all(0n, z), 0n) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# FACT: the numbers. The bytes of the node are more than the case needs
def way(path: Bool, on: Bool, z: Pc.Size, +i: Nat, +m: Nat, +t: Bool, +rest: Ma.Pends(), +me: Pc.Me(), +s: Pc.Mask(), h: Pc.Ok(Ws.Mat.pays(path, on, i, False{}, 0n, m))) ->
  {Nat.is_le(Nat.add(Pc.Path.pay(path, m, z), Ma.Big(on, z)), Nat.add(576n, Nat.add(Pc.Pot(Con{Nv.Pend.fields{0n, t}, rest}, me, path, s, z), Pc.Path.pay(on, i, z)))) == True{} : Bool}:
  match path on z:
    case True{} True{} Pc.Size.small{}:
      Li.lin([m, i], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{588n}}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.k{422n}, Li.Ex.mul{278n, Li.Ex.v{1n}}}}, {==}, (h, {==}))
    case True{} True{} Pc.Size.mid{}:
      Li.lin([m, i], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{630n}}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.k{422n}, Li.Ex.mul{273n, Li.Ex.v{1n}}}}, {==}, (h, {==}))
    case True{} True{} Pc.Size.large{}:
      Li.lin([m, i], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{539n}}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.mul{12n, Li.Ex.v{1n}}}}, {==}, (h, {==}))
    case True{} False{} Pc.Size.small{}:
      Li.lin([m], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.k{396n}}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.k{422n}, Li.Ex.k{0n}}}, {==}, (h, {==}))
    case True{} False{} Pc.Size.mid{}:
      Li.lin([m], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.k{406n}}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.k{422n}, Li.Ex.k{0n}}}, {==}, (h, {==}))
    case True{} False{} Pc.Size.large{}:
      Li.lin([m], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.k{534n}}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.k{0n}}}, {==}, (h, {==}))
    case False{} True{} +z0:
      K.ff({Nat.is_le(Nat.add(Pc.Path.pay(False{}, m, z0), Ma.Big(True{}, z0)), Nat.add(576n, Nat.add(Pc.Pot(Con{Nv.Pend.fields{0n, t}, rest}, me, False{}, s, z0), Pc.Path.pay(True{}, i, z0)))) == True{} : Bool}, h)
    case False{} False{} Pc.Size.small{}:
      {==}
    case False{} False{} Pc.Size.mid{}:
      {==}
    case False{} False{} Pc.Size.large{}:
      {==}

# FACT: the case costs no more in front of its fields
def own(+z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: Ma.Pends(), +path: Bool, +on: Bool, +i: Nat, +m: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, +ok: Pc.Ok(Pc.Args.ok(rest)), +tree: Pc.Ok(Ws.Path.ok(path, me)), +pays: Pc.Ok(Ws.Mat.pays(path, on, i, False{}, 0n, m)),
  +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +ie: Pc.Is.env(s, e, z), +ip: Pc.Is.list(p, z), +ha: {Nat.is_le(By.Price(a, Tr.R(z)), Pc.A.most(path)) == True{} : Bool}, +hk: {Nat.is_le(k, 6n) == True{} : Bool}, hit: Pc.Claim(rest, me, on, i, s, c, w, z)) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(s))), Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}, c), z, [e, p, a], k, False{})), Nat.add(Nat.add(576n, w), Pc.Pot(Con{Nv.Pend.fields{0n, t}, rest}, me, path, s, z))) == True{} : Bool}:
  +x = Pc.Cost(c, z, Pc.Env.of(rest, me, e, p, a), k, False{})
  %Equal.sym(Nat, Pc.Cost(Nv.Code.enter(rest, me, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}, c), z, [e, p, a], k, False{}), x, Tr.enter.cost(rest, me, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}, c, Pc.Size.r(z), Pc.Size.o(z), [e, p, a], Nil{}, k, False{}, Ma.olds(rest, me, Cd.Atom.loc{1n}, 3n, {==}))) :
    {Nat.is_le(Nat.add(Nat.add(320n, Nat.add(Pc.Path.pay(path, m, z), Pc.Charge(s))), _), Nat.add(Nat.add(576n, w), Pc.Pot(Con{Nv.Pend.fields{0n, t}, rest}, me, path, s, z))) == True{} : Bool}
  Li.lin([Pc.Path.pay(on, i, z), Pc.Fields.pay(rest, z), x, Pc.Charge(s), w, Pc.Pot(rest, me, on, s, z), Ma.Big(on, z), Pc.Path.pay(path, m, z), Pc.Pot(Con{Nv.Pend.fields{0n, t}, rest}, me, path, s, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{0n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{3n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.v{4n}}, Li.Ex.v{8n}}, {==}, (hit(e, p, a, k, False{}, Ma.place(rest, me, on, s, e, p, a, k, z, ie, ip, Pc.a.to(path, on, a, z, ha, K.p2.fst(Pc.Ok(Bool.or(Bool.not(on), path)), Pc.Ok(Bool.or(Bool.not(False{}), path)), Ma.pays.on(path, on, False{}, i, 0n, m, pays))), hk)), (Ma.big.most(rest, me, on, s, z, ok, Ma.on.ok(path, on, False{}, i, 0n, m, me, pays, tree)), (way(path, on, z, i, m, t, rest, me, s, pays), {==}))))

# LAW
def Ws.unit(z, ds, me, fs, k, path, on, i, m, raw, h, d, w, pends, tree, pays, hit):
  match ds h d:
    case Nil{} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Nil{}, me, path, m, Pc.Out.needs(Nv.Mat.out(me, Nil{}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(me, Nil{}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, w), z), pends)
    case Con{Nv.Pend.arg{+t}, +rest} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.arg{t}, rest}, me, path, m, Pc.Out.needs(Nv.Mat.out(me, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(me, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, w), z), pends)
    case Con{Nv.Pend.two{+t}, +rest} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.two{t}, rest}, me, path, m, Pc.Out.needs(Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, w), z), pends)
    case Con{Nv.Pend.field{+t}, +rest} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{t}, rest}, me, path, m, Pc.Out.needs(Nv.Mat.out(me, Con{Nv.Pend.field{t}, rest}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(me, Con{Nv.Pend.field{t}, rest}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, w), z), pends)
    case Con{Nv.Pend.fields{1n+(+n), +t}, +rest} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{1n+n, t}, rest}, me, path, m, Pc.Out.needs(Nv.Mat.out(me, Con{Nv.Pend.fields{1n+n, t}, rest}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Pc.Out.of(raw, Nv.Mat.out(me, Con{Nv.Pend.fields{1n+n, t}, rest}, Nv.Mode.unit{}, k, Nv.Out{sh, ch, c1, c2, p1}, Nv.Out{sm, cm, d1, d2, p2})), Nat.add(576n, w), z), pends)
    case Con{Nv.Pend.fields{0n, +t}, +rest} Nv.Out{+sh, +ch, +c1, +c2, +p1} Nv.Out{+sm, +cm, +d1, +d2, +p2}:
      Fn.wait(raw, z, path, Nv.Pend.fields{0n, t}, rest, me, m, False{}, sh, Nv.Code.enter(rest, me, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}, ch), Nat.add(576n, w),
        +e => +p => +a => +l => +late => pl => Ma.placed(Nv.Pend.fields{0n, t}, rest, me, path, m, sh, Nv.Code.enter(rest, me, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}, ch), Nat.add(576n, w), z, fields.zero(z), e, p, a, l, late, pl,
          +ie => +ip => +ha => +hk => own(z, me, t, rest, path, on, i, m, sh, ch, w, pends, tree, pays, e, p, a, l, ie, ip, ha, hk, Tr.pick(z, rest, me, on, i, sh, ch, w, hit))))
