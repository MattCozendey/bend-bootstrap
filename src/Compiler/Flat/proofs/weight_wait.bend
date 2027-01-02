# flat: what a frame below a code costs
# =====================================
#
# The list is cut down to the variables of the frame, the frame is pushed, and then the list is
# cut down to the variables of the code (Nv.Code.wait).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as L
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_ops.bend as Os
import ./weight_trim.bend as Tr
import ../../../Shared/proofs/split.bend as Sz

# Masks
# -----

def add.o(+z: Pc.Size) -> Nat:
  Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z))))

def or.comm(a: Pc.Mask(), b: Pc.Mask()) -> {Nv.Mask.or(a, b) == Nv.Mask.or(b, a) : Pc.Mask()}:
  match a b:
    case _ Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      %Sz.bool(x, a2 => {Bool.or(a2, y) == Bool.or(y, a2) : Bool}, Sz.bool(y, b2 => {Bool.or(True{}, b2) == Bool.or(b2, True{}) : Bool}, {==}, {==}), Sz.bool(y, b2 => {Bool.or(False{}, b2) == Bool.or(b2, False{}) : Bool}, {==}, {==})) : {Con{Bool.or(x, y), Nv.Mask.or(xs, ys)} == Con{_, Nv.Mask.or(ys, xs)} : Pc.Mask()}
      %or.comm(xs, ys) : {Con{Bool.or(x, y), Nv.Mask.or(xs, ys)} == Con{Bool.or(x, y), _} : Pc.Mask()}
      {==}

# The frame
# ---------

# the block of the frame f, which captures the value y
def Frame.of(+f: Cd.Code, y: By.Know) -> Nat:
  +fe = By.know.at(y)
  By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{}))

def Push(y: By.Know, +z: Pc.Size) -> Nat:
  Nat.add(add.o(z), By.Caps.cost([y], Tr.R(z), Pc.Size.o(z)))

def make.some(z: Pc.Size) -> K.Yes(Nat.is_le(Nat.add(add.o(z), Nat.add(Nat.add(4n, Nat.add(Tr.R(z), Pc.Size.o(z))), 7n)), Pc.Size.pick(z, 49n, 57n, 78n))):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def frame.made(a: Pc.Mask(), +y: By.Know, +z: Pc.Size, +f: Cd.Code, +own: Nat, i: Pc.Is.env(a, y, z), frame: @+x: By.Know -> Ws.Is.held(a, x) -> K.Yes(Nat.is_le(Ws.Frame.cost(f, x), own))) -> K.Yes(Nat.is_le(Nat.add(Push(y, z), Frame.of(f, y)), Nat.add(Ws.Frame.make(a, z), own))):
  match a:
    case Nil{}:
      %Equal.sym(By.Know, y, By.Know.nil{}, i) : K.Yes(Nat.is_le(Nat.add(Push(_, z), Frame.of(f, _)), Nat.add(Pc.Size.pick(z, 35n, 41n, 57n), own)))
      L.le([Ws.Frame.cost(f, By.Know.nil{}), own, add.o(z), Pc.Size.pick(z, 35n, 41n, 57n)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.C{0n}}, L.V{3n}}], L.P{L.P{L.V{2n}, L.C{0n}}, L.V{0n}}, L.P{L.V{3n}, L.V{1n}}, (frame(By.Know.nil{}, {==}), ({\{Pc.Size.small: {==}; \{Pc.Size.mid: {==}; \{Pc.Size.large: {==}; \{}}}} : @z2: Pc.Size -> K.Yes(Nat.is_le(Nat.add(add.o(z2), 0n), Pc.Size.pick(z2, 35n, 41n, 57n)))}(z), {==})))
    case Con{+v, +a2}:
      match y:
        case By.Know.at{+w}:
          L.le([w, Ws.Frame.cost(f, By.Know.at{6n}), own, add.o(z), Tr.R(z), Pc.Size.o(z), Pc.Size.pick(z, 49n, 57n, 78n)], [L.F{L.V{0n}, L.C{7n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{3n}, L.P{L.P{L.C{4n}, L.P{L.V{4n}, L.V{5n}}}, L.C{7n}}}, L.V{6n}}], L.P{L.P{L.V{3n}, L.P{L.P{L.C{4n}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.V{0n}, L.C{0n}}}}, L.V{1n}}, L.P{L.V{6n}, L.V{2n}}, (i, (frame(By.Know.at{6n}, {==}), (make.some(z), {==}))))
        case By.Know.list{_, _}:
          L.le([Tr.R(z), Ws.Frame.cost(f, By.Know.at{6n}), own, add.o(z), Pc.Size.o(z), Pc.Size.pick(z, 49n, 57n, 78n)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{7n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{3n}, L.P{L.P{L.C{4n}, L.P{L.V{0n}, L.V{4n}}}, L.C{7n}}}, L.V{5n}}], L.P{L.P{L.V{3n}, L.P{L.P{L.C{4n}, L.P{L.V{0n}, L.V{4n}}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}}, L.V{1n}}, L.P{L.V{5n}, L.V{2n}}, (Tr.loc.seven(z), (frame(By.Know.at{6n}, {==}), (make.some(z), {==}))))
        case By.Know.lab{}:
          K.ff(K.Yes(Nat.is_le(Nat.add(Push(y, z), Frame.of(f, y)), Nat.add(Pc.Size.pick(z, 49n, 57n, 78n), own))), i)
        case By.Know.nil{}:
          L.le([Ws.Frame.cost(f, y), own, add.o(z), Tr.R(z), Pc.Size.o(z), Pc.Size.pick(z, 49n, 57n, 78n)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.P{L.P{L.C{4n}, L.P{L.V{3n}, L.V{4n}}}, L.C{7n}}}, L.V{5n}}], L.P{L.P{L.V{2n}, L.C{0n}}, L.V{0n}}, L.P{L.V{5n}, L.V{1n}}, (frame(y, {==}), (make.some(z), {==})))
        case By.Know.imm{}:
          K.ff(K.Yes(Nat.is_le(Nat.add(Push(y, z), Frame.of(f, y)), Nat.add(Pc.Size.pick(z, 49n, 57n, 78n), own))), i)

# the code c behind the frame
def after(+z: Pc.Size, +a: Pc.Mask(), +b: Pc.Mask(), +c: Cd.Code, +e: By.Know, +env: Os.Env(), +n: Nat, +more: Os.Env(), +most: Nat, +list: Pc.Is.env(Nv.Mask.or(a, b), e, z), +h: {env == Os.with([e], more) : Os.Env()}, +s: {Os.size(env) == n : Nat},
  go: @+x: By.Know -> @+l: Bool -> Pc.Is.env(b, x, z) -> K.Yes(Nat.is_le(Pc.Cost(c, z, [x], 1n+Tr.R(z), l), most))) ->
  K.Yes(Nat.is_le(Pc.Cost(Nv.Code.trim(None{}, b, a, Cd.Atom.loc{0n}, n, Nil{}, Cd.Atom.loc{1n}, c), z, env, 1n+Tr.R(z), True{}), Nat.add(Pc.Cut(z, b, a), most))):
  Ws.trim(z, None{}, b, a, Cd.Atom.loc{0n}, n, Nil{}, Cd.Atom.loc{1n}, c, env, 1n+Tr.R(z), True{}, most, s, (%s : K.Yes(Nat.is_lt(0n, _)); %Equal.sym(Os.Env(), env, Os.with([e], more), h) : K.Yes(Nat.is_lt(0n, Os.size(_))); {==}), {==},
    (%or.comm(a, b) : Pc.Is.env(_, By.Atom.know(Cd.Atom.loc{0n}, env), z); %Equal.sym(Os.Env(), env, Os.with([e], more), h) : Pc.Is.env(Nv.Mask.or(a, b), By.Atom.know(Cd.Atom.loc{0n}, _), z); list), x => l => i => _ => go(x, l, i))

# the whole: the first cut, the frame, and the code c behind it
def waited(+z: Pc.Size, +a: Pc.Mask(), +b: Pc.Mask(), +f: Cd.Code, +c: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +own: Nat, +most: Nat, +ops: Tr.Steps(), +y: Cd.Atom, +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +h: Tr.At(z, [e], late, ops, n, x, env, l, more), +t: K.Yes(Nat.is_le(x, Pc.Cut(z, a, b))),
  +fr: K.Yes(Nat.is_le(Nat.add(Push(By.Atom.know(y, env), z), Frame.of(f, By.Atom.know(y, env))), Nat.add(Ws.Frame.make(a, z), own))),
  +g: K.Yes(Nat.is_le(Pc.Cost(Nv.Code.trim(None{}, b, a, Cd.Atom.loc{0n}, n, Nil{}, Cd.Atom.loc{1n}, c), z, env, 1n+Tr.R(z), True{}), Nat.add(Pc.Cut(z, b, a), most)))) ->
  K.Yes(Nat.is_le(Pc.Cost(Nv.Code.wait.of(Nv.Ops{ops, y, n}, a, b, f, c), z, [e], k, late), Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Ws.Frame.make(a, z), k), Nat.add(own, most))))):
  +rest = Nv.Code.trim(None{}, b, a, Cd.Atom.loc{0n}, n, Nil{}, Cd.Atom.loc{1n}, c)
  +d = {Cd.Code.push{f, [y], rest} : Cd.Code}
  +s0 = {Os.St{0n, [e], late} : Os.St}
  -t1 = Os.Ops.st(ops, Tr.R(z), Pc.Size.o(z), s0)
  +sum = Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Ws.Frame.make(a, z), k), Nat.add(own, most)))
  +kn = By.Atom.know(y, env)
  +w = Pc.Cost(rest, z, env, 1n+Tr.R(z), True{})
  +p0 = add.o(z)
  +cc = By.Caps.cost([kn], Tr.R(z), Pc.Size.o(z))
  %Equal.sym(Nat, Os.St.cost(s0, Nv.Ops.code(ops, d), Tr.R(z), Pc.Size.o(z), k), Os.St.cost(t1, d, Tr.R(z), Pc.Size.o(z), k), Os.ops.cost(ops, d, Tr.R(z), Pc.Size.o(z), k, s0)) : K.Yes(Nat.is_le(_, sum))
  %Equal.sym(Os.St, t1, Os.St{x, env, l}, Tr.at.st(z, [e], late, ops, n, x, env, l, more, h)) : K.Yes(Nat.is_le(Os.St.cost(_, d, Tr.R(z), Pc.Size.o(z), k), sum))
  L.le([x, Pc.Cut(z, a, b), p0, cc, Frame.of(f, kn), Ws.Frame.make(a, z), own, w, Pc.Cut(z, b, a), most, k], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}, L.P{L.V{5n}, L.V{6n}}}, L.F{L.V{7n}, L.P{L.V{8n}, L.V{9n}}}], L.P{L.V{0n}, L.P{L.V{2n}, L.P{L.V{10n}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{7n}}}}}}, L.P{L.P{L.V{1n}, L.V{8n}}, L.P{L.P{L.V{5n}, L.V{10n}}, L.P{L.V{6n}, L.V{9n}}}}, (t, (fr, (g, {==}))))

# LAW
def Ws.wait(z, a, b, f, c, e, k, late, own, most, list, frame, go):
  +li = {list : Pc.Is.env(Nv.Mask.or(a, b), e, z)}
  +sum = Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Ws.Frame.make(a, z), k), Nat.add(own, most)))
  Tr.cut(o => K.Yes(Nat.is_le(Pc.Cost(Nv.Code.wait.of(o, a, b, f, c), z, [e], k, late), sum)), a, b, z, [e], late, Cd.Atom.loc{0n}, 1n, {==}, li,
    +ops => +y => +n => +x => +env => +l => +more => +h => iy => t => waited(z, a, b, f, c, e, k, late, own, most, ops, y, n, x, env, l, more, h, t,
      frame.made(a, By.Atom.know(y, env), z, f, own, iy, frame), after(z, a, b, c, e, env, n, more, most, li, Tr.at.env(z, [e], late, ops, n, x, env, l, more, h), Tr.at.size(z, [e], late, ops, n, x, env, l, more, h), go)))
