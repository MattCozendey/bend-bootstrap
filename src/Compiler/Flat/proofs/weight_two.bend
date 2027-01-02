# flat: a term with two parts
# ===========================
#
# The laws min and rwt of weight_spec.bend. Such a term makes a frame for one part and runs the
# other one. So its code costs what the law wait says, and the claims of the two parts
# bound the frame (own) and the rest (two).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as L
import ./bytes.bend as By
import ./weight_nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_spec.bend as Ws
import ./weight_trim.bend as Tr
import ./weight_wait.bend as Wt
import ../../../Shared/proofs/split.bend as Sz
import ../../../Shared/proofs/arith.bend as A1
import ./terms.bend as Te

def Block.at(h: Cd.Code) -> Nat:
  Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n)

def p.C() -> L.E:
  L.P{L.C{4n}, L.P{L.C{14n}, L.P{L.C{0n}, L.P{L.C{2n}, L.V{0n}}}}}

def Mask() -> Data:
  List<&2, Bool>

# The dearer list of a frame
# --------------------------
#
# A claim is a function, and can be used once. A frame has captured the empty list or a word, so
# one use of the claim, for the dearer of both, bounds the frame for each list (top.le).

def Got(held: Bool) -> By.Know:
  match held:
    case False{}:
      By.Know.nil{}
    case True{}:
      By.Know.at{6n}

def Top(s: Mask(), +f: Cd.Code) -> Nat:
  match s:
    case Nil{}:
      Ws.Frame.cost(f, By.Know.nil{})
    case Con{_, _}:
      Nat.max(Ws.Frame.cost(f, By.Know.nil{}), Ws.Frame.cost(f, By.Know.at{6n}))

def top.all(s: Mask(), +f: Cd.Code, y: By.Know, h: Ws.Is.held(s, y)) -> K.Yes(Nat.is_le(Ws.Frame.cost(f, y), Top(s, f))):
  match s y:
    case Nil{} By.Know.nil{}:
      K.le.refl(Ws.Frame.cost(f, y))
    case Con{_, _} By.Know.nil{}:
      A1.max.l(Ws.Frame.cost(f, y), Ws.Frame.cost(f, By.Know.at{6n}))
    case Con{_, _} By.Know.at{+x}:
      %Equal.sym(Nat, x, 6n, h) : K.Yes(Nat.is_le(Ws.Frame.cost(f, By.Know.at{_}), Top(s, f)))
      A1.max.r(Ws.Frame.cost(f, By.Know.nil{}), Ws.Frame.cost(f, By.Know.at{6n}))
    case Nil{} By.Know.at{_}:
      K.ff(K.Yes(Nat.is_le(Ws.Frame.cost(f, y), Top(s, f))), h)
    case _ By.Know.list{_, _}:
      K.ff(K.Yes(Nat.is_le(Ws.Frame.cost(f, y), Top(s, f))), h)
    case _ By.Know.lab{}:
      K.ff(K.Yes(Nat.is_le(Ws.Frame.cost(f, y), Top(s, f))), h)
    case _ By.Know.imm{}:
      K.ff(K.Yes(Nat.is_le(Ws.Frame.cost(f, y), Top(s, f))), h)
def max.one(b: Bool, +x: Nat, +y: Nat, +q: Nat, +m: Nat, +e: {Nat.is_lt(x, y) == b : Bool}, g: @+c: Bool -> K.Yes(Nat.is_le(Nat.add(q, By.Two(c, x, y)), m))) -> K.Yes(Nat.is_le(Nat.add(q, Nat.max(x, y)), m)):
  match b:
    case True{}:
      K.le.trans(Nat.add(q, Nat.max(x, y)), Nat.add(q, y), m, K.le.mono(q, Nat.max(x, y), y, A1.max.le(x, y, y, K.lt.weak(x, y, e), K.le.refl(y))), g(b))
    case False{}:
      K.le.trans(Nat.add(q, Nat.max(x, y)), Nat.add(q, x), m, K.le.mono(q, Nat.max(x, y), x, A1.max.le(x, y, x, K.le.refl(x), K.lt.not(x, y, e))), g(b))

def top.le(s: Mask(), +f: Cd.Code, +q: Nat, +m: Nat, g: @+c: Bool -> Ws.Is.held(s, Got(c)) -> K.Yes(Nat.is_le(Nat.add(q, Ws.Frame.cost(f, Got(c))), m))) -> K.Yes(Nat.is_le(Nat.add(q, Top(s, f)), m)):
  match s:
    case Nil{}:
      g(False{}, {==})
    case Con{+b, +r}:
      +x = Ws.Frame.cost(f, By.Know.nil{})
      +y = Ws.Frame.cost(f, By.Know.at{6n})
      max.one(Nat.is_lt(x, y), x, y, q, m, {==}, c => Sz.bool(c, c2 => @g2: (@+c2: Bool -> Ws.Is.held(Con{b, r}, Got(c2)) -> K.Yes(Nat.is_le(Nat.add(q, Ws.Frame.cost(f, Got(c2))), m))) -> K.Yes(Nat.is_le(Nat.add(q, By.Two(c2, Ws.Frame.cost(f, By.Know.nil{}), Ws.Frame.cost(f, By.Know.at{6n}))), m)), g2 => g2(True{}, {==}), g2 => g2(False{}, {==}))(g))

# The rest
# --------

# what a frame, its cell and the two cuts of the list cost
def Made(+z: Pc.Size, +a: Mask(), +b: Mask(), +k: Nat, +t: Nat) -> Nat:
  Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Ws.Frame.make(a, z), k), t))

# FACT: a frame of f, then c. go: c costs q bytes less than m
def core(+z: Pc.Size, +a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +q: Nat, +m: Nat, he: Pc.Is.env(Nv.Mask.or(a, b), e, z), go: @+x: By.Know -> @+l: Bool -> Pc.Is.env(b, x, z) -> K.Yes(Nat.is_le(Nat.add(q, Pc.Cost(c, z, [x], 1n+Pc.Size.r(z), l)), m))) ->
  K.Yes(Nat.is_le(Nat.add(q, Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late)), Nat.add(Made(z, a, b, k, Top(a, f)), m))):
  -t1 = K.Yes(Nat.is_le(Nat.add(q, Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late)), Nat.add(Made(z, a, b, k, Top(a, f)), m)))
  {\{True: +h2 => (+n = Nat.sub(m, q); +t = Top(a, f); L.le([Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late), Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Ws.Frame.make(a, z), k), t, n, q, m], [L.F{L.V{0n}, L.P{L.V{1n}, L.p.V6()}}, L.F{L.P{L.V{5n}, L.V{4n}}, L.V{6n}}], L.P{L.V{5n}, L.V{0n}}, L.P{L.p.V3(), L.V{6n}}, (Ws.wait(z, a, b, f, c, e, k, late, t, n, he, y => i => top.all(a, f, y, i), +x2 => +l2 => i => Lo.sub.fits(q, Pc.Cost(c, z, [x2], 1n+Pc.Size.r(z), l2), m, go(x2, l2, i), h2)), (L.eq.le(Nat.add(q, n), m, K.le.sub(q, m, h2)), {==})))); \{False: h2 => (+x2 = Pc.Cost(c, z, [By.Know.nil{}], 1n+Pc.Size.r(z), True{}); K.ft(t1, (%A1.le.left(q, x2, m, go(By.Know.nil{}, True{}, Lo.env.nil(b, z))) : {_ == False{} : Bool}; h2))); \{}}} : @ok2: Bool -> @+h2: {Nat.is_le(q, m) == ok2 : Bool} -> t1}(Nat.is_le(q, m), {==})

# Masks
# -----

def env.swap(a: Mask(), b: Mask(), -e: By.Know, -z: Pc.Size, h: Pc.Is.env(Nv.Mask.or(b, a), e, z)) -> Pc.Is.env(Nv.Mask.or(a, b), e, z):
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          h
        case Con{_, _}:
          h
    case Con{_, _}:
      match b:
        case Nil{}:
          h
        case Con{_, _}:
          h

def or.len(a: Mask(), b: Mask()) -> K.Yes(Nat.is_le(Nat.add(Pc.Len(Nv.Mask.or(b, a)), Nat.min(Pc.Len(a), Pc.Len(b))), Nat.add(Pc.Len(a), Pc.Len(b)))):
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, +y}:
      L.eq.le(1n+Nat.add(Pc.Len(y), 0n), 1n+Pc.Len(y), K.add.zero(1n+Pc.Len(y)))
    case Con{_, +x} Nil{}:
      K.le.refl(1n+Nat.add(Pc.Len(x), 0n))
    case Con{_, +x} Con{_, +y}:
      L.le([Pc.Len(Nv.Mask.or(y, x)), Nat.min(Pc.Len(x), Pc.Len(y)), Pc.Len(x), Pc.Len(y)], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}], L.P{L.C{1n}, L.p.P()}, L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}}, (or.len(x, y), {==}))

def len.or(a: Mask(), b: Mask()) -> K.Yes(Nat.is_le(Nat.add(Pc.Len(Nv.Mask.or(b, a)), Nat.min(Pc.Len(b), Pc.Len(a))), Nat.add(Pc.Len(a), Pc.Len(b)))):
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, +y}:
      L.eq.le(1n+Nat.add(Pc.Len(y), 0n), 1n+Pc.Len(y), K.add.zero(1n+Pc.Len(y)))
    case Con{_, +x} Nil{}:
      K.le.refl(1n+Nat.add(Pc.Len(x), 0n))
    case Con{_, +x} Con{_, +y}:
      L.le([Pc.Len(Nv.Mask.or(y, x)), Nat.min(Pc.Len(y), Pc.Len(x)), Pc.Len(x), Pc.Len(y)], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}], L.P{L.C{1n}, L.p.P()}, L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}}, (len.or(x, y), {==}))

# Sums
# ----

def state.rest(l: Bool, z: Pc.Size) -> Pc.State(1n+Pc.Size.r(z), l, z):
  match l:
    case False{}:
      match z:
        case Pc.Size.small{}:
          {==}
        case Pc.Size.mid{}:
          {==}
        case Pc.Size.large{}:
          {==}
    case True{}:
      K.le.refl(Pc.Size.pick(z, 1n, 2n, 5n))

# x: the bytes of the code; t: those of the frame, which costs g more than its code of w bytes;
# c has v
def two.sum(a: Mask(), b: Mask(), z: Pc.Size, +x: Nat, +k: Nat, +t: Nat, +v: Nat, +w: Nat, +g: Nat, +j: Nat, h: K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(b)), x), Nat.add(Made(z, a, b, k, t), Nat.add(v, Pc.Pot.of2(b, z))))), hk: K.Yes(Nat.is_le(k, 6n)),
  own: K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(a)), t), Nat.add(w, Nat.add(g, Pc.Bare(a, 264n, 170n))))), fit: K.Yes(Nat.is_le(Nat.add(168n, g), j))) -> K.Yes(Nat.is_le(Nat.add(320n, Nat.add(x, Pc.Charge(Nv.Mask.or(b, a)))), Nat.add(Nat.add(j, Nat.add(v, w)), Pc.Low.pot(False{}, Nv.Mask.or(b, a), z)))):
  match a b z:
    case Nil{} Nil{} Pc.Size.small{}:
      L.le([x, k, t, v, w, g, j], [L.F{L.P{L.C{Nu.n320()}, L.V{0n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.V{1n}}, L.V{2n}}}, L.P{L.V{3n}, L.C{Nu.n264()}}}}, L.F{L.V{1n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{2n}}, L.P{L.V{4n}, L.P{L.V{5n}, L.C{Nu.n264()}}}}, L.F{L.P{L.C{168n}, L.V{5n}}, L.V{6n}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.V{6n}, L.P{L.V{3n}, L.V{4n}}}, L.C{Nu.n160()}}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Nil{} Pc.Size.mid{}:
      L.le([x, k, t, v, w, g, j], [L.F{L.P{L.C{Nu.n320()}, L.V{0n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.V{1n}}, L.V{2n}}}, L.P{L.V{3n}, L.C{Nu.n320()}}}}, L.F{L.V{1n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{2n}}, L.P{L.V{4n}, L.P{L.V{5n}, L.C{Nu.n264()}}}}, L.F{L.P{L.C{168n}, L.V{5n}}, L.V{6n}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.V{6n}, L.P{L.V{3n}, L.V{4n}}}, L.C{Nu.n164()}}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Nil{} Pc.Size.large{}:
      L.le([x, k, t, v, w, g, j], [L.F{L.P{L.C{Nu.n320()}, L.V{0n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.V{1n}}, L.V{2n}}}, L.P{L.V{3n}, L.C{Nu.n280()}}}}, L.F{L.V{1n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{2n}}, L.P{L.V{4n}, L.P{L.V{5n}, L.C{Nu.n264()}}}}, L.F{L.P{L.C{168n}, L.V{5n}}, L.V{6n}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.V{6n}, L.P{L.V{3n}, L.V{4n}}}, L.C{Nu.n176()}}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.small{}:
      L.le([Pc.Len(x2), x, k, t, v, w, g, j], [L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{0n}}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.V{2n}}, L.V{3n}}}, L.P{L.V{4n}, L.C{Nu.n170()}}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{5n}, L.P{L.V{6n}, L.C{Nu.n264()}}}}, L.F{L.P{L.C{168n}, L.V{6n}}, L.V{7n}}], L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{0n}}}}, L.P{L.P{L.V{7n}, L.P{L.V{4n}, L.V{5n}}}, L.C{25n}}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.mid{}:
      L.le([Pc.Len(x2), x, k, t, v, w, g, j], [L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{0n}}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.V{2n}}, L.V{3n}}}, L.P{L.V{4n}, L.C{Nu.n192()}}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{5n}, L.P{L.V{6n}, L.C{Nu.n264()}}}}, L.F{L.P{L.C{168n}, L.V{6n}}, L.V{7n}}], L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{0n}}}}, L.P{L.P{L.V{7n}, L.P{L.V{4n}, L.V{5n}}}, L.C{76n}}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.large{}:
      L.le([Pc.Len(x2), x, k, t, v, w, g, j], [L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{0n}}}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.V{2n}}, L.V{3n}}}, L.P{L.V{4n}, L.C{Nu.n238()}}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.P{L.C{Nu.n320()}, L.V{3n}}, L.P{L.V{5n}, L.P{L.V{6n}, L.C{Nu.n264()}}}}, L.F{L.P{L.C{168n}, L.V{6n}}, L.V{7n}}], L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{0n}}}}, L.P{L.P{L.V{7n}, L.P{L.V{4n}, L.V{5n}}}, L.C{190n}}, (h, (hk, (own, (fit, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.small{}:
      L.le([x, k, t, v, Pc.Len(x1), w, g, j], [L.F{L.P{L.C{Nu.n320()}, L.V{0n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n49()}, L.V{1n}}, L.V{2n}}}, L.P{L.V{3n}, L.C{Nu.n264()}}}}, L.F{L.V{1n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{4n}}}, L.V{2n}}, L.P{L.V{5n}, L.P{L.V{6n}, L.C{Nu.n170()}}}}, L.F{L.P{L.C{168n}, L.V{6n}}, L.V{7n}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{4n}}}}, L.P{L.P{L.V{7n}, L.P{L.V{3n}, L.V{5n}}}, L.C{25n}}, (h, (hk, (own, (fit, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.mid{}:
      L.le([x, k, t, v, Pc.Len(x1), w, g, j], [L.F{L.P{L.C{Nu.n320()}, L.V{0n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.V{1n}}, L.V{2n}}}, L.P{L.V{3n}, L.C{Nu.n320()}}}}, L.F{L.V{1n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{4n}}}, L.V{2n}}, L.P{L.V{5n}, L.P{L.V{6n}, L.C{Nu.n170()}}}}, L.F{L.P{L.C{168n}, L.V{6n}}, L.V{7n}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{4n}}}}, L.P{L.P{L.V{7n}, L.P{L.V{3n}, L.V{5n}}}, L.C{76n}}, (h, (hk, (own, (fit, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.large{}:
      L.le([x, k, t, v, Pc.Len(x1), w, g, j], [L.F{L.P{L.C{Nu.n320()}, L.V{0n}}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{Nu.n78()}, L.V{1n}}, L.V{2n}}}, L.P{L.V{3n}, L.C{Nu.n280()}}}}, L.F{L.V{1n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{4n}}}, L.V{2n}}, L.P{L.V{5n}, L.P{L.V{6n}, L.C{Nu.n170()}}}}, L.F{L.P{L.C{168n}, L.V{6n}}, L.V{7n}}], L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{4n}}}}, L.P{L.P{L.V{7n}, L.P{L.V{3n}, L.V{5n}}}, L.C{190n}}, (h, (hk, (own, (fit, {==})))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.small{}:
      L.le([Pc.Len(x2), x, Pc.min.Len(x1, x2), Pc.min.Len(x2, x1), k, t, v, Pc.Len(x1), w, g, j, Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{0n}}}, L.V{1n}}, L.P{L.P{L.P{L.P{L.C{58n}, L.M{Nu.n128(), L.V{2n}}}, L.P{L.C{58n}, L.M{Nu.n128(), L.V{3n}}}}, L.P{L.P{L.C{Nu.n49()}, L.V{4n}}, L.V{5n}}}, L.P{L.V{6n}, L.C{Nu.n170()}}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{7n}}}, L.V{5n}}, L.P{L.V{8n}, L.P{L.V{9n}, L.C{Nu.n170()}}}}, L.F{L.P{L.C{168n}, L.V{9n}}, L.V{10n}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{2n}}, L.P{L.V{7n}, L.V{0n}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{3n}}, L.P{L.V{7n}, L.V{0n}}}], L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{11n}}}}, L.P{L.P{L.V{10n}, L.P{L.V{6n}, L.V{8n}}}, L.C{25n}}, (h, (hk, (own, (fit, (or.len(x1, x2), (len.or(x1, x2), {==})))))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.mid{}:
      L.le([Pc.Len(x2), x, Pc.min.Len(x1, x2), Pc.min.Len(x2, x1), k, t, v, Pc.Len(x1), w, g, j, Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{0n}}}, L.V{1n}}, L.P{L.P{L.P{L.P{L.C{67n}, L.M{Nu.n128(), L.V{2n}}}, L.P{L.C{67n}, L.M{Nu.n128(), L.V{3n}}}}, L.P{L.P{L.C{Nu.n57()}, L.V{4n}}, L.V{5n}}}, L.P{L.V{6n}, L.C{Nu.n192()}}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{7n}}}, L.V{5n}}, L.P{L.V{8n}, L.P{L.V{9n}, L.C{Nu.n170()}}}}, L.F{L.P{L.C{168n}, L.V{9n}}, L.V{10n}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{2n}}, L.P{L.V{7n}, L.V{0n}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{3n}}, L.P{L.V{7n}, L.V{0n}}}], L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{11n}}}}, L.P{L.P{L.V{10n}, L.P{L.V{6n}, L.V{8n}}}, L.C{76n}}, (h, (hk, (own, (fit, (or.len(x1, x2), (len.or(x1, x2), {==})))))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.large{}:
      L.le([Pc.Len(x2), x, Pc.min.Len(x1, x2), Pc.min.Len(x2, x1), k, t, v, Pc.Len(x1), w, g, j, Pc.Len(Nv.Mask.or(x2, x1))], [L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{0n}}}, L.V{1n}}, L.P{L.P{L.P{L.P{L.C{93n}, L.M{Nu.n128(), L.V{2n}}}, L.P{L.C{93n}, L.M{Nu.n128(), L.V{3n}}}}, L.P{L.P{L.C{Nu.n78()}, L.V{4n}}, L.V{5n}}}, L.P{L.V{6n}, L.C{Nu.n238()}}}}, L.F{L.V{4n}, L.C{6n}}, L.F{L.P{L.P{L.C{Nu.n320()}, L.B{Nu.n256(), L.V{7n}}}, L.V{5n}}, L.P{L.V{8n}, L.P{L.V{9n}, L.C{Nu.n170()}}}}, L.F{L.P{L.C{168n}, L.V{9n}}, L.V{10n}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{2n}}, L.P{L.V{7n}, L.V{0n}}}, L.W{Nu.n128(), L.P{L.V{11n}, L.V{3n}}, L.P{L.V{7n}, L.V{0n}}}], L.P{L.C{Nu.n320()}, L.P{L.V{1n}, L.B{Nu.n256(), L.V{11n}}}}, L.P{L.P{L.V{10n}, L.P{L.V{6n}, L.V{8n}}}, L.C{190n}}, (h, (hk, (own, (fit, (or.len(x1, x2), (len.or(x1, x2), {==})))))))

# FACT: a term that makes a frame of f and goes on with c
def two(+z: Pc.Size, +a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, +v: Nat, +w: Nat, +g: Nat, +j: Nat, +own: K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(a)), Top(a, f)), Nat.add(w, Nat.add(g, Pc.Bare(a, 264n, 170n))))), +fit: K.Yes(Nat.is_le(Nat.add(168n, g), j)),
  go: Pc.Claim(Nil{}, None{}, False{}, 0n, b, c, v, z)) -> Pc.Low(False{}, Nv.Mask.or(b, a), Nv.Code.wait(a, b, f, c), Nat.add(j, Nat.add(v, w)), z):
  +e => +k => +late => he => hk => two.sum(a, b, z, Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late), k, Top(a, f), v, w, g, j,
    core(z, a, b, f, c, e, k, late, Nat.add(320n, Pc.Charge(b)), Nat.add(v, Pc.Pot.of2(b, z)), env.swap(a, b, e, z, he),
      +x => +l => i => L.le([Pc.Cost(c, z, [x], 1n+Pc.Size.r(z), l), Pc.Charge(b), Nat.add(v, Pc.Pot.of2(b, z))], [L.F{L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.V{0n}, L.V{1n}}}}, L.V{2n}}], L.P{L.P{L.C{Nu.n320()}, L.V{1n}}, L.V{0n}}, L.V{2n}, (go(x, By.Know.nil{}, By.Know.nil{}, 1n+Pc.Size.r(z), l, (i, state.rest(l, z))), {==}))),
    Lo.state.le(k, late, z, hk), own, fit)

# FACT: the same in a function of any size
def lows.two(+a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, +v: Nat, +w: Nat, +g: Nat, +j: Nat, +own: K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(a)), Top(a, f)), Nat.add(w, Nat.add(g, Pc.Bare(a, 264n, 170n))))), +fit: K.Yes(Nat.is_le(Nat.add(168n, g), j)),
  go: Pc.Claims.of2(b, c, v)) -> Lo.Lows(Nv.Mask.or(b, a), Nv.Code.wait(a, b, f, c), Nat.add(j, Nat.add(v, w))):
  (g1, g2) = go
  (g3, g4) = g2
  (two(Pc.Size.small{}, a, b, f, c, v, w, g, j, own, fit, g1), (two(Pc.Size.mid{}, a, b, f, c, v, w, g, j, own, fit, g3), two(Pc.Size.large{}, a, b, f, c, v, w, g, j, own, fit, g4)))

# FACT
def then.own(+s: Mask(), +h: Cd.Code, +c: Cd.Code, +w: Nat, +u: Nat, go: Pc.Claims.of2(s, c, w), +hu: K.Yes(Nat.is_le(Block.at(h), u))) ->
  K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s)), Top(s, Nv.Code.then(h, c))), Nat.add(w, Nat.add(Nat.add(96n, u), Pc.Bare(s, 264n, 170n))))):
  +t11: By.Know = By.Know.at{6n}
  +t10 = Nv.Code.then(h, c)
  +t9: L.Hy = L.F{L.V{3n}, L.V{4n}}
  +t8: L.E = L.C{Nu.n320()}
  +t4: L.E = L.P{L.V{1n}, L.P{L.P{L.C{Nu.n96()}, L.V{3n}}, L.C{Nu.n264()}}}
  +t3: L.E = L.P{t8, L.B{Nu.n256(), L.V{1n}}}
  +t7: L.E = L.P{t3, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.P{L.C{Nu.n35()}, L.P{L.C{6n}, L.P{L.C{9n}, L.P{L.V{3n}, L.V{0n}}}}}}}}
  +t6: L.E = L.P{t3, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.P{L.C{Nu.n57()}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.V{3n}, L.V{0n}}}}}}}}
  +t5: L.E = L.P{t3, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.P{L.C{Nu.n41()}, L.P{L.C{6n}, L.P{L.C{11n}, L.P{L.V{3n}, L.V{0n}}}}}}}}
  +t2: L.E = L.P{L.V{2n}, L.P{L.P{L.C{Nu.n96()}, L.V{4n}}, L.C{Nu.n170()}}}
  +t1: L.E = L.P{t8, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}}
  top.le(s, t10, Nat.add(320n, Pc.Charge(s)), Nat.add(w, Nat.add(Nat.add(96n, u), Pc.Bare(s, 264n, 170n))), held => hy => {\{False: \{Nil: \{Tuple: g1 => \{Tuple: g3 => g4 => hy2 => Lo.block.near(Pc.add.of3(), t10, [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(Nat.add(96n, u), 264n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 2n, True{}), w, Block.at(h), u], [L.F{L.P{t8, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n264()}}}, L.F{L.V{2n}, L.V{3n}}], L.P{t8, L.P{L.C{Nu.n42()}, L.P{L.C{4n}, L.P{L.C{Nu.n35()}, L.P{L.C{6n}, L.P{L.C{9n}, L.P{L.V{2n}, L.V{0n}}}}}}}}, t4, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, True{}, ({==}, {==})), (hu, {==}))), L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 3n, True{}), w, Block.at(h), u], [L.F{L.P{t8, L.p.C3()}, L.P{L.V{1n}, t8}}, L.F{L.V{2n}, L.V{3n}}], L.P{t8, L.P{L.C{Nu.n47()}, L.P{L.C{4n}, L.P{L.C{Nu.n41()}, L.P{L.C{6n}, L.P{L.C{11n}, L.P{L.V{2n}, L.V{0n}}}}}}}}, L.P{L.C{Nu.n123()}, t4}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 3n, True{}, ({==}, {==})), (hu, {==}))), L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, True{}), w, Block.at(h), u], [L.F{L.P{t8, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n280()}}}, L.F{L.V{2n}, L.V{3n}}], L.P{t8, L.P{L.C{Nu.n61()}, L.P{L.C{4n}, L.P{L.C{Nu.n57()}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.V{2n}, L.V{0n}}}}}}}}, L.P{L.C{Nu.n300()}, t4}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, True{}, ({==}, {==})), (hu, {==})))); \{}}; \{}}; \{Con: b => +r => \{Tuple: g1 => \{Tuple: g3 => g4 => hy2 => Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), t10, [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(Nat.add(96n, u), 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 2n, True{}), Pc.Len(r), w, Block.at(h), u], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n170()}}}, t9], t7, t2, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, True{}, ({==}, {==})), (hu, {==}))), L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 3n, True{}), Pc.Len(r), w, Block.at(h), u], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n192()}}}, t9], t5, L.P{L.C{Nu.n123()}, t2}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 3n, True{}, ({==}, {==})), (hu, {==}))), L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, True{}), Pc.Len(r), w, Block.at(h), u], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n238()}}}, t9], t6, L.P{L.C{Nu.n300()}, t2}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, True{}, ({==}, {==})), (hu, {==})))); \{}}; \{}}; \{}}}; \{True: \{Nil: go2 => hy2 => K.ff(K.Yes(Nat.is_le(Nat.add(Pc.add.of3(), Ws.Frame.cost(t10, Got(True{}))), Nat.add(w, Nat.add(Nat.add(96n, u), 264n)))), hy2); \{Con: b => +r => \{Tuple: g1 => \{Tuple: g3 => g4 => hy2 => Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), t10, [t11, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(Nat.add(96n, u), 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [t11], 2n, True{}), Pc.Len(r), w, Block.at(h), u], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n170()}}}, t9], t7, t2, (g1(t11, By.Know.nil{}, By.Know.nil{}, 2n, True{}, ({==}, {==})), (hu, {==}))), L.le([Pc.Cost(c, Pc.Size.mid{}, [t11], 3n, True{}), Pc.Len(r), w, Block.at(h), u], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n192()}}}, t9], t5, L.P{L.C{Nu.n123()}, t2}, (g3(t11, By.Know.nil{}, By.Know.nil{}, 3n, True{}, ({==}, {==})), (hu, {==}))), L.le([Pc.Cost(c, Pc.Size.large{}, [t11], 6n, True{}), Pc.Len(r), w, Block.at(h), u], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n238()}}}, t9], t6, L.P{L.C{Nu.n300()}, t2}, (g4(t11, By.Know.nil{}, By.Know.nil{}, 6n, True{}, ({==}, {==})), (hu, {==})))); \{}}; \{}}; \{}}}; \{}}} : @held2: Bool -> @s2: Mask() -> @go2: Pc.Claims.of2(s2, c, w) -> @hy2: Ws.Is.held(s2, Got(held2)) -> K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s2)), Ws.Frame.cost(t10, Got(held2))), Nat.add(w, Nat.add(Nat.add(96n, u), Pc.Bare(s2, 264n, 170n)))))}(held, s, go, hy))

# a frame that waits for a proof
def Rfl(+c: Cd.Code) -> Cd.Code:
  Te.rfl.loc(c)

def rfl.own(+s: Mask(), +c: Cd.Code, +w: Nat, go: Pc.Claims.of2(s, c, w)) -> K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s)), Top(s, Rfl(c))), Nat.add(w, Nat.add(62n, Pc.Bare(s, 264n, 170n))))):
  +t9: L.E = L.P{L.C{Nu.n61()}, p.C()}
  +t8: L.E = L.P{L.C{Nu.n47()}, p.C()}
  +t7: L.E = L.P{L.C{Nu.n42()}, p.C()}
  +t6: L.E = L.P{L.V{1n}, L.C{326n}}
  +t5: By.Know = By.Know.at{6n}
  +t4: L.E = L.C{Nu.n320()}
  +t3: L.E = L.P{L.V{2n}, L.C{232n}}
  +t2: L.E = L.P{t4, L.B{Nu.n256(), L.V{1n}}}
  +t1: L.E = L.P{t4, L.P{L.C{0n}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}}
  top.le(s, Rfl(c), Nat.add(320n, Pc.Charge(s)), Nat.add(w, Nat.add(62n, Pc.Bare(s, 264n, 170n))), held => hy => {\{False: \{Nil: \{Tuple: g1 => \{Tuple: g3 => g4 => hy2 => Lo.block.near(Pc.add.of3(), Rfl(c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(62n, 264n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), w], [L.F{L.P{t4, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n264()}}}], L.P{t4, t7}, t6, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})), L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), w], [L.F{L.P{t4, L.p.C3()}, L.P{L.V{1n}, t4}}], L.P{t4, t8}, L.P{L.C{Nu.n123()}, t6}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})), L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), w], [L.F{L.P{t4, L.p.C3()}, L.P{L.V{1n}, L.C{Nu.n280()}}}], L.P{t4, t9}, L.P{L.C{Nu.n300()}, t6}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==}))); \{}}; \{}}; \{Con: b => +r => \{Tuple: g1 => \{Tuple: g3 => g4 => hy2 => Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Rfl(c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(62n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t2, t7}, t3, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})), L.le([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t2, t8}, L.P{L.C{Nu.n123()}, t3}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})), L.le([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t2, t9}, L.P{L.C{Nu.n300()}, t3}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==}))); \{}}; \{}}; \{}}}; \{True: \{Nil: go2 => hy2 => K.ff(K.Yes(Nat.is_le(Nat.add(Pc.add.of3(), Ws.Frame.cost(Rfl(c), Got(True{}))), Nat.add(w, Nat.add(62n, 264n)))), hy2); \{Con: b => +r => \{Tuple: g1 => \{Tuple: g3 => g4 => hy2 => Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Rfl(c), [t5, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(62n, 170n)), L.le([Pc.Cost(c, Pc.Size.small{}, [t5], 6n, False{}), Pc.Len(r), w], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n170()}}}], L.P{t2, t7}, t3, (g1(t5, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})), L.le([Pc.Cost(c, Pc.Size.mid{}, [t5], 6n, False{}), Pc.Len(r), w], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n192()}}}], L.P{t2, t8}, L.P{L.C{Nu.n123()}, t3}, (g3(t5, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})), L.le([Pc.Cost(c, Pc.Size.large{}, [t5], 6n, False{}), Pc.Len(r), w], [L.F{t1, L.P{L.V{2n}, L.C{Nu.n238()}}}], L.P{t2, t9}, L.P{L.C{Nu.n300()}, t3}, (g4(t5, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==}))); \{}}; \{}}; \{}}}; \{}}} : @held2: Bool -> @s2: Mask() -> @go2: Pc.Claims.of2(s2, c, w) -> @hy2: Ws.Is.held(s2, Got(held2)) -> K.Yes(Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s2)), Ws.Frame.cost(Rfl(c), Got(held2))), Nat.add(w, Nat.add(62n, Pc.Bare(s2, 264n, 170n)))))}(held, s, go, hy))

# The laws min and rwt
# --------------------

def Ws.min(z, raw, x, y, v, w, one, two):
  match x y:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      +h = {Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
      +f = Nv.Code.then(h, cb)
      Lo.runs(raw, z, Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, f, ca), Nat.add(320n, Nat.add(v, w)), lows.two(sb, sa, f, ca, v, w, 152n, 320n, then.own(sb, h, cb, w, 56n, two, {==}), {==}, one))

def Ws.rwt(z, raw, x, y, v, w, one, two):
  match x y:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      Lo.runs(raw, z, Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, Rfl(cb), ca), Nat.add(576n, Nat.add(v, w)), lows.two(sb, sa, Rfl(cb), ca, v, w, 62n, 576n, rfl.own(sb, cb, w, two), {==}, one))
