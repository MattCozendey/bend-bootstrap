# flat: a term with two parts
# ===========================
#
# The laws min and rwt of weight_spec.bend. Such a term makes a frame for one part and runs the
# other one. So its code costs what the law wait says, and the claims of the two parts
# bound the frame (own) and the rest (two).

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ./asks.bend as A
import ./bytes.bend as By
import ./weight_kit.bend as Kt
import ./weight_nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_spec.bend as Ws
import ./weight_trim.bend as Tr
import ./weight_wait.bend as Wt

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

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

def top.all(s: Mask(), +f: Cd.Code, y: By.Know, h: Ws.Is.held(s, y)) -> {Nat.is_le(Ws.Frame.cost(f, y), Top(s, f)) == True{} : Bool}:
  match s y:
    case Nil{} By.Know.nil{}:
      K.le.refl(Ws.Frame.cost(f, By.Know.nil{}))
    case Con{_, _} By.Know.nil{}:
      A.max.l(Ws.Frame.cost(f, By.Know.nil{}), Ws.Frame.cost(f, By.Know.at{6n}))
    case Con{+b, +r} By.Know.at{+x}:
      %Equal.sym(Nat, x, 6n, h) : {Nat.is_le(Ws.Frame.cost(f, By.Know.at{_}), Top(Con{b, r}, f)) == True{} : Bool}
      A.max.r(Ws.Frame.cost(f, By.Know.nil{}), Ws.Frame.cost(f, By.Know.at{6n}))
    case Nil{} By.Know.at{+x}:
      K.ff({Nat.is_le(Ws.Frame.cost(f, By.Know.at{x}), Top(Nil{}, f)) == True{} : Bool}, h)
    case Nil{} By.Know.list{+x1, +x2}:
      K.ff({Nat.is_le(Ws.Frame.cost(f, By.Know.list{x1, x2}), Top(Nil{}, f)) == True{} : Bool}, h)
    case Nil{} By.Know.lab{}:
      K.ff({Nat.is_le(Ws.Frame.cost(f, By.Know.lab{}), Top(Nil{}, f)) == True{} : Bool}, h)
    case Nil{} By.Know.imm{}:
      K.ff({Nat.is_le(Ws.Frame.cost(f, By.Know.imm{}), Top(Nil{}, f)) == True{} : Bool}, h)
    case Con{+b, +r} By.Know.list{+x1, +x2}:
      K.ff({Nat.is_le(Ws.Frame.cost(f, By.Know.list{x1, x2}), Top(Con{b, r}, f)) == True{} : Bool}, h)
    case Con{+b, +r} By.Know.lab{}:
      K.ff({Nat.is_le(Ws.Frame.cost(f, By.Know.lab{}), Top(Con{b, r}, f)) == True{} : Bool}, h)
    case Con{+b, +r} By.Know.imm{}:
      K.ff({Nat.is_le(Ws.Frame.cost(f, By.Know.imm{}), Top(Con{b, r}, f)) == True{} : Bool}, h)

def max.one(b: Bool, +x: Nat, +y: Nat, +q: Nat, +m: Nat, +e: {Nat.is_lt(x, y) == b : Bool}, g: @+c: Bool -> {Nat.is_le(Nat.add(q, By.Two(c, x, y)), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, Nat.max(x, y)), m) == True{} : Bool}:
  match b:
    case True{}:
      K.le.trans(Nat.add(q, Nat.max(x, y)), Nat.add(q, y), m, K.le.mono(q, Nat.max(x, y), y, A.max.le(x, y, y, K.lt.weak(x, y, e), K.le.refl(y))), g(True{}))
    case False{}:
      K.le.trans(Nat.add(q, Nat.max(x, y)), Nat.add(q, x), m, K.le.mono(q, Nat.max(x, y), x, A.max.le(x, y, x, K.le.refl(x), K.lt.not(x, y, e))), g(False{}))

def got(c: Bool, +b: Bool, +r: Mask(), +f: Cd.Code, +q: Nat, +m: Nat, g: @+c: Bool -> Ws.Is.held(Con{b, r}, Got(c)) -> {Nat.is_le(Nat.add(q, Ws.Frame.cost(f, Got(c))), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, By.Two(c, Ws.Frame.cost(f, By.Know.nil{}), Ws.Frame.cost(f, By.Know.at{6n}))), m) == True{} : Bool}:
  match c:
    case False{}:
      g(False{}, {==})
    case True{}:
      g(True{}, {==})

def top.le(s: Mask(), +f: Cd.Code, +q: Nat, +m: Nat, g: @+c: Bool -> Ws.Is.held(s, Got(c)) -> {Nat.is_le(Nat.add(q, Ws.Frame.cost(f, Got(c))), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, Top(s, f)), m) == True{} : Bool}:
  match s:
    case Nil{}:
      g(False{}, {==})
    case Con{+b, +r}:
      +x = Ws.Frame.cost(f, By.Know.nil{})
      +y = Ws.Frame.cost(f, By.Know.at{6n})
      max.one(Nat.is_lt(x, y), x, y, q, m, {==}, +c => got(c, b, r, f, q, m, g))

# The rest
# --------

def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.is_le(a, b) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  K.le.refl(a)

# what a frame, its cell and the two cuts of the list cost
def Made(+z: Pc.Size, +a: Mask(), +b: Mask(), +k: Nat, +t: Nat) -> Nat:
  Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Ws.Frame.make(a, z), k), t))

def core.sum(+q: Nat, +x: Nat, +u: Nat, +i: Nat, +t: Nat, +n: Nat, +m: Nat, h: {Nat.is_le(x, Nat.add(u, Nat.add(i, Nat.add(t, n)))) == True{} : Bool}, e: {Nat.is_le(Nat.add(q, n), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, x), Nat.add(Nat.add(u, Nat.add(i, t)), m)) == True{} : Bool}:
  Li.lin([x, u, i, t, n, q, m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{4n}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{6n}}, {==}, (h, (e, {==})))

def core.if(ok: Bool, +z: Pc.Size, +a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +q: Nat, +m: Nat, +h: {Nat.is_le(q, m) == ok : Bool}, he: Pc.Is.env(Nv.Mask.or(a, b), e, z),
  go: @+x: By.Know -> @+l: Bool -> Pc.Is.env(b, x, z) -> {Nat.is_le(Nat.add(q, Pc.Cost(c, z, [x], 1n+Pc.Size.r(z), l)), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late)), Nat.add(Made(z, a, b, k, Top(a, f)), m)) == True{} : Bool}:
  match ok:
    case True{}:
      +n = Nat.sub(m, q)
      +t = Top(a, f)
      core.sum(q, Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late), Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Ws.Frame.make(a, z), k), t, n, m,
        Ws.wait(z, a, b, f, c, e, k, late, t, n, he, +y => i => top.all(a, f, y, i), +x => +l => i => Lo.sub.fits(q, Pc.Cost(c, z, [x], 1n+Pc.Size.r(z), l), m, go(x, l, i), h)), le.eq(Nat.add(q, n), m, K.le.sub(q, m, h)))
    case False{}:
      +x = Pc.Cost(c, z, [By.Know.nil{}], 1n+Pc.Size.r(z), True{})
      K.ft({Nat.is_le(Nat.add(q, Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late)), Nat.add(Made(z, a, b, k, Top(a, f)), m)) == True{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_le(q, m), False{}, Equal.sym(Bool, Nat.is_le(q, m), True{}, Kt.least.left(q, x, m, go(By.Know.nil{}, True{}, Lo.env.nil(b, z)))), h))

# FACT: a frame of f, then c. go: c costs q bytes less than m
def core(+z: Pc.Size, +a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +q: Nat, +m: Nat, he: Pc.Is.env(Nv.Mask.or(a, b), e, z), go: @+x: By.Know -> @+l: Bool -> Pc.Is.env(b, x, z) -> {Nat.is_le(Nat.add(q, Pc.Cost(c, z, [x], 1n+Pc.Size.r(z), l)), m) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(q, Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late)), Nat.add(Made(z, a, b, k, Top(a, f)), m)) == True{} : Bool}:
  core.if(Nat.is_le(q, m), z, a, b, f, c, e, k, late, q, m, {==}, he, go)

# Masks
# -----

def env.swap(a: Mask(), b: Mask(), -e: By.Know, -z: Pc.Size, h: Pc.Is.env(Nv.Mask.or(b, a), e, z)) -> Pc.Is.env(Nv.Mask.or(a, b), e, z):
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          h
        case Con{head, tail}:
          h
    case Con{head, tail}:
      match b:
        case Nil{}:
          h
        case Con{head1, tail1}:
          h

def or.comm(a: Mask(), b: Mask()) -> {Nv.Mask.or(a, b) == Nv.Mask.or(b, a) : Mask()}:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          {==}
        case Con{head, tail}:
          {==}
    case Con{head, tail}:
      match b:
        case Nil{}:
          {==}
        case Con{head1, tail1}:
          match head1:
            case False{}:
              %Equal.sym(Mask(), Nv.Mask.or(tail, tail1), Nv.Mask.or(tail1, tail), or.comm(tail, tail1)) :
                {Bool.or(head, False{}) <> _ == Nv.Mask.or(False{} <> tail1, head <> tail) : Mask()}
              %Equal.sym(Bool, Bool.or(head, False{}), head, K.or.f(head)) :
                {_ <> Nv.Mask.or(tail1, tail) == Nv.Mask.or(False{} <> tail1, head <> tail) : Mask()}
              {==}
            case True{}:
              %Equal.sym(Mask(), Nv.Mask.or(tail, tail1), Nv.Mask.or(tail1, tail), or.comm(tail, tail1)) :
                {Bool.or(head, True{}) <> _ == Nv.Mask.or(True{} <> tail1, head <> tail) : Mask()}
              %Equal.sym(Bool, Bool.or(head, True{}), True{}, K.or.t(head)) :
                {_ <> Nv.Mask.or(tail1, tail) == Nv.Mask.or(True{} <> tail1, head <> tail) : Mask()}
              {==}

def or.len(a: Mask(), b: Mask()) -> {Nat.is_le(Nat.add(Pc.Len(Nv.Mask.or(b, a)), Nat.min(Pc.Len(a), Pc.Len(b))), Nat.add(Pc.Len(a), Pc.Len(b))) == True{} : Bool}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, +y}:
      le.eq(1n+Nat.add(Pc.Len(y), 0n), 1n+Pc.Len(y), K.add.zero(1n+Pc.Len(y)))
    case Con{_, +x} Nil{}:
      K.le.refl(1n+Nat.add(Pc.Len(x), 0n))
    case Con{_, +x} Con{_, +y}:
      Li.lin([Pc.Len(Nv.Mask.or(y, x)), Nat.min(Pc.Len(x), Pc.Len(y)), Pc.Len(x), Pc.Len(y)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, {==}, (or.len(x, y), {==}))

def len.or(a: Mask(), b: Mask()) -> {Nat.is_le(Nat.add(Pc.Len(Nv.Mask.or(b, a)), Nat.min(Pc.Len(b), Pc.Len(a))), Nat.add(Pc.Len(a), Pc.Len(b))) == True{} : Bool}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, +y}:
      le.eq(1n+Nat.add(Pc.Len(y), 0n), 1n+Pc.Len(y), K.add.zero(1n+Pc.Len(y)))
    case Con{_, +x} Nil{}:
      K.le.refl(1n+Nat.add(Pc.Len(x), 0n))
    case Con{_, +x} Con{_, +y}:
      Li.lin([Pc.Len(Nv.Mask.or(y, x)), Nat.min(Pc.Len(y), Pc.Len(x)), Pc.Len(x), Pc.Len(y)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, {==}, (len.or(x, y), {==}))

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

def rest.le(+x: Nat, +c: Nat, +m: Nat, h: {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(x, c))), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.add(320n, c), x), m) == True{} : Bool}:
  Li.lin([x, c, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (h, {==}))

# x: the bytes of the code; t: those of the frame, which costs g more than its code of w bytes;
# c has v
def two.sum(a: Mask(), b: Mask(), z: Pc.Size, +x: Nat, +k: Nat, +t: Nat, +v: Nat, +w: Nat, +g: Nat, +j: Nat, h: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(b)), x), Nat.add(Made(z, a, b, k, t), Nat.add(v, Pc.Pot(Nil{}, None{}, False{}, b, z)))) == True{} : Bool}, hk: {Nat.is_le(k, 6n) == True{} : Bool},
  own: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(a)), t), Nat.add(w, Nat.add(g, Pc.Bare(a, 264n, 170n)))) == True{} : Bool}, fit: {Nat.is_le(Nat.add(164n, g), j) == True{} : Bool}) -> {Nat.is_le(Nat.add(320n, Nat.add(x, Pc.Charge(Nv.Mask.or(b, a)))), Nat.add(Nat.add(j, Nat.add(v, w)), Pc.Low.pot(False{}, Nv.Mask.or(b, a), z))) == True{} : Bool}:
  match a b z:
    case Nil{} Nil{} Pc.Size.small{}:
      Li.lin([x, k, t, v, w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n264()}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{Nu.n264()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{5n}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.k{Nu.n160()}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Nil{} Pc.Size.mid{}:
      Li.lin([x, k, t, v, w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n320()}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{Nu.n264()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{5n}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.k{Nu.n164()}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Nil{} Pc.Size.large{}:
      Li.lin([x, k, t, v, w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n280()}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{Nu.n264()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{5n}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.k{Nu.n176()}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.small{}:
      Li.lin([Pc.Len(x2), x, k, t, v, w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n170()}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n264()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.k{22n}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.mid{}:
      Li.lin([Pc.Len(x2), x, k, t, v, w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n192()}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n264()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.k{Nu.n70()}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Nil{} Con{_, +x2} Pc.Size.large{}:
      Li.lin([Pc.Len(x2), x, k, t, v, w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n238()}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n264()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.k{Nu.n188()}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.small{}:
      Li.lin([x, k, t, v, Pc.Len(x1), w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n49()}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n264()}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n170()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}, Li.Ex.k{22n}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.mid{}:
      Li.lin([x, k, t, v, Pc.Len(x1), w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n320()}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n170()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}, Li.Ex.k{Nu.n70()}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Con{_, +x1} Nil{} Pc.Size.large{}:
      Li.lin([x, k, t, v, Pc.Len(x1), w, g, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n78()}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{Nu.n280()}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n170()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}, Li.Ex.k{Nu.n188()}}, {==}, (h, (hk, (own, (fit, {==})))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.small{}:
      Li.lin([Pc.Len(x2), x, Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), k, t, v, Pc.Len(x1), w, g, j, Pc.Len(Nv.Mask.or(x2, x1))], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n55()}, Li.Ex.mul{Nu.n128(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{Nu.n55()}, Li.Ex.mul{Nu.n128(), Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n49()}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n170()}}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{7n}}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.k{Nu.n170()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{9n}}, Li.Ex.v{10n}}, Li.Hy{Nu.n128(), Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}}, Li.Hy{Nu.n128(), Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{11n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}}, Li.Ex.k{22n}}, {==}, (h, (hk, (own, (fit, (or.len(x1, x2), (len.or(x1, x2), {==})))))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.mid{}:
      Li.lin([Pc.Len(x2), x, Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), k, t, v, Pc.Len(x1), w, g, j, Pc.Len(Nv.Mask.or(x2, x1))], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n64()}, Li.Ex.mul{Nu.n128(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{Nu.n64()}, Li.Ex.mul{Nu.n128(), Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n192()}}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{7n}}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.k{Nu.n170()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{9n}}, Li.Ex.v{10n}}, Li.Hy{Nu.n128(), Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}}, Li.Hy{Nu.n128(), Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{11n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}}, Li.Ex.k{Nu.n70()}}, {==}, (h, (hk, (own, (fit, (or.len(x1, x2), (len.or(x1, x2), {==})))))))
    case Con{_, +x1} Con{_, +x2} Pc.Size.large{}:
      Li.lin([Pc.Len(x2), x, Nat.min(Pc.Len(x1), Pc.Len(x2)), Nat.min(Pc.Len(x2), Pc.Len(x1)), k, t, v, Pc.Len(x1), w, g, j, Pc.Len(Nv.Mask.or(x2, x1))], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n90()}, Li.Ex.mul{Nu.n128(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{Nu.n90()}, Li.Ex.mul{Nu.n128(), Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n78()}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n238()}}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{7n}}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.k{Nu.n170()}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n164()}, Li.Ex.v{9n}}, Li.Ex.v{10n}}, Li.Hy{Nu.n128(), Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}}, Li.Hy{Nu.n128(), Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{11n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}}, Li.Ex.k{Nu.n188()}}, {==}, (h, (hk, (own, (fit, (or.len(x1, x2), (len.or(x1, x2), {==})))))))

# FACT: a term that makes a frame of f and goes on with c
def two(+z: Pc.Size, +a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, +v: Nat, +w: Nat, +g: Nat, +j: Nat, +own: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(a)), Top(a, f)), Nat.add(w, Nat.add(g, Pc.Bare(a, 264n, 170n)))) == True{} : Bool}, +fit: {Nat.is_le(Nat.add(164n, g), j) == True{} : Bool},
  go: Pc.Claim(Nil{}, None{}, False{}, 0n, b, c, v, z)) -> Pc.Low(False{}, Nv.Mask.or(b, a), Nv.Code.wait(a, b, f, c), Nat.add(j, Nat.add(v, w)), z):
  +e => +k => +late => he => hk => two.sum(a, b, z, Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late), k, Top(a, f), v, w, g, j,
    core(z, a, b, f, c, e, k, late, Nat.add(320n, Pc.Charge(b)), Nat.add(v, Pc.Pot(Nil{}, None{}, False{}, b, z)), env.swap(a, b, e, z, he),
      +x => +l => i => rest.le(Pc.Cost(c, z, [x], 1n+Pc.Size.r(z), l), Pc.Charge(b), Nat.add(v, Pc.Pot(Nil{}, None{}, False{}, b, z)), go(x, By.Know.nil{}, By.Know.nil{}, 1n+Pc.Size.r(z), l, (i, state.rest(l, z))))),
    Lo.state.le(k, late, z, hk), own, fit)

# FACT: the same in a function of any size
def lows.two(+a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, +v: Nat, +w: Nat, +g: Nat, +j: Nat, +own: {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(a)), Top(a, f)), Nat.add(w, Nat.add(g, Pc.Bare(a, 264n, 170n)))) == True{} : Bool}, +fit: {Nat.is_le(Nat.add(164n, g), j) == True{} : Bool},
  go: Pc.Claims(Nil{}, None{}, False{}, 0n, b, c, v)) -> Lo.Lows(Nv.Mask.or(b, a), Nv.Code.wait(a, b, f, c), Nat.add(j, Nat.add(v, w))):
  (g1, g2) = go
  (g3, g4) = g2
  (two(Pc.Size.small{}, a, b, f, c, v, w, g, j, own, fit, g1), (two(Pc.Size.mid{}, a, b, f, c, v, w, g, j, own, fit, g3), two(Pc.Size.large{}, a, b, f, c, v, w, g, j, own, fit, g4)))

# Frames
# ------

# a frame that runs c and then goes on with the frame of h
def then.at(held: Bool, s: Mask(), +h: Cd.Code, +c: Cd.Code, +w: Nat, +u: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w), +hu: {Nat.is_le(Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u) == True{} : Bool}, hy: Ws.Is.held(s, Got(held))) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s)), Ws.Frame.cost(Nv.Code.then(h, c), Got(held))), Nat.add(w, Nat.add(Nat.add(96n, u), Pc.Bare(s, 264n, 170n)))) == True{} : Bool}:
  match held s:
    case False{} Nil{}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Nil{})), Nv.Code.then(h, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(Nat.add(96n, u), 264n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 2n, True{}), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n264()}}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, True{}, ({==}, {==})), (hu, {==}))),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 3n, True{}), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{11n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n264()}}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 3n, True{}, ({==}, {==})), (hu, {==}))),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, True{}), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n264()}}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, True{}, ({==}, {==})), (hu, {==}))))
    case False{} Con{+b, +r}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Nv.Code.then(h, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(Nat.add(96n, u), 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 2n, True{}), Pc.Len(r), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{4n}}, Li.Ex.k{Nu.n170()}}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, True{}, ({==}, {==})), (hu, {==}))),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 3n, True{}), Pc.Len(r), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{11n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{4n}}, Li.Ex.k{Nu.n170()}}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 3n, True{}, ({==}, {==})), (hu, {==}))),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, True{}), Pc.Len(r), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{4n}}, Li.Ex.k{Nu.n170()}}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, True{}, ({==}, {==})), (hu, {==}))))
    case True{} Nil{}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nil{})), Ws.Frame.cost(Nv.Code.then(h, c), Got(True{}))), Nat.add(w, Nat.add(Nat.add(96n, u), 264n))) == True{} : Bool}, hy)
    case True{} Con{+b, +r}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Nv.Code.then(h, c), [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(Nat.add(96n, u), 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.at{6n}], 2n, True{}), Pc.Len(r), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{4n}}, Li.Ex.k{Nu.n170()}}}, {==}, (g1(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 2n, True{}, ({==}, {==})), (hu, {==}))),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.at{6n}], 3n, True{}), Pc.Len(r), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{11n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{4n}}, Li.Ex.k{Nu.n170()}}}}, {==}, (g3(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 3n, True{}, ({==}, {==})), (hu, {==}))),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.at{6n}], 6n, True{}), Pc.Len(r), w, Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.v{4n}}, Li.Ex.k{Nu.n170()}}}}, {==}, (g4(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, True{}, ({==}, {==})), (hu, {==}))))

# FACT
def then.own(+s: Mask(), +h: Cd.Code, +c: Cd.Code, +w: Nat, +u: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w), +hu: {Nat.is_le(Lo.Block(h, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), u) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s)), Top(s, Nv.Code.then(h, c))), Nat.add(w, Nat.add(Nat.add(96n, u), Pc.Bare(s, 264n, 170n)))) == True{} : Bool}:
  top.le(s, Nv.Code.then(h, c), Nat.add(320n, Pc.Charge(s)), Nat.add(w, Nat.add(Nat.add(96n, u), Pc.Bare(s, 264n, 170n))), +held => hy => then.at(held, s, h, c, w, u, go, hu, hy))

# a frame that waits for a proof
def Rfl(+c: Cd.Code) -> Cd.Code:
  Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], c}}

def rfl.at(held: Bool, s: Mask(), +c: Cd.Code, +w: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w), hy: Ws.Is.held(s, Got(held))) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s)), Ws.Frame.cost(Rfl(c), Got(held))), Nat.add(w, Nat.add(62n, Pc.Bare(s, 264n, 170n)))) == True{} : Bool}:
  match held s:
    case False{} Nil{}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Nil{})), Rfl(c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(62n, 264n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n326()}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n326()}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n326()}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case False{} Con{+b, +r}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Rfl(c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(62n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n232()}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n232()}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n232()}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case True{} Nil{}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nil{})), Ws.Frame.cost(Rfl(c), Got(True{}))), Nat.add(w, Nat.add(62n, 264n))) == True{} : Bool}, hy)
    case True{} Con{+b, +r}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Rfl(c), [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(62n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n232()}}, {==}, (g1(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n232()}}}, {==}, (g3(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n232()}}}, {==}, (g4(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))

def rfl.own(+s: Mask(), +c: Cd.Code, +w: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w)) -> {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(s)), Top(s, Rfl(c))), Nat.add(w, Nat.add(62n, Pc.Bare(s, 264n, 170n)))) == True{} : Bool}:
  top.le(s, Rfl(c), Nat.add(320n, Pc.Charge(s)), Nat.add(w, Nat.add(62n, Pc.Bare(s, 264n, 170n))), +held => hy => rfl.at(held, s, c, w, go, hy))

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
