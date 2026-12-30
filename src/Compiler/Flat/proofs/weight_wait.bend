# flat: what a frame below a code costs
# =====================================
#
# The list is cut down to the variables of the frame, the frame is pushed, and then the list is
# cut down to the variables of the code (Nv.Code.wait).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_ops.bend as Os
import ./weight_trim.bend as Tr

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Masks
# -----

def or.bool(a: Bool, b: Bool) -> {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def or.comm(a: Pc.Mask(), b: Pc.Mask()) -> {Nv.Mask.or(a, b) == Nv.Mask.or(b, a) : Pc.Mask()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      %or.bool(x, y) : {Con{Bool.or(x, y), Nv.Mask.or(xs, ys)} == Con{_, Nv.Mask.or(ys, xs)} : Pc.Mask()}
      Equal.cong(Pc.Mask(), Pc.Mask(), t => Con{Bool.or(x, y), t}, Nv.Mask.or(xs, ys), Nv.Mask.or(ys, xs), or.comm(xs, ys))

# The frame
# ---------

# the block of the frame f, which captures the value y
def Frame.of(+f: Cd.Code, y: By.Know) -> Nat:
  +fe = By.Caps.know([y], [By.Know.at{2n}])
  By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{}))

def Push(y: By.Know, +z: Pc.Size) -> Nat:
  Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z)))), By.Caps.cost([y], Tr.R(z), Pc.Size.o(z)))

def make.none(z: Pc.Size) -> {Nat.is_le(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z)))), 0n), Pc.Size.pick(z, 35n, 41n, 57n)) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def make.some(z: Pc.Size) -> {Nat.is_le(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z)))), Nat.add(Nat.add(4n, Nat.add(Tr.R(z), Pc.Size.o(z))), 7n)), Pc.Size.pick(z, 49n, 57n, 78n)) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# the frame has the list y, or no list
def frame.with(y: By.Know, +z: Pc.Size, +a: Pc.Mask(), +v: Bool, +f: Cd.Code, +own: Nat, i: Pc.Is.list(y, z), frame: @+x: By.Know -> Ws.Is.held(Con{v, a}, x) -> {Nat.is_le(Ws.Frame.cost(f, x), own) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Push(y, z), Frame.of(f, y)), Nat.add(Pc.Size.pick(z, 49n, 57n, 78n), own)) == True{} : Bool}:
  match y:
    case By.Know.at{+w}:
      Li.lin([w, Ws.Frame.cost(f, By.Know.at{6n}), own, Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z)))), Tr.R(z), Pc.Size.o(z), Pc.Size.pick(z, 49n, 57n, 78n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.k{7n}}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}, {==}, (i, (frame(By.Know.at{6n}, {==}), (make.some(z), {==}))))
    case By.Know.list{_, _}:
      Li.lin([Tr.R(z), Ws.Frame.cost(f, By.Know.at{6n}), own, Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z)))), Pc.Size.o(z), Pc.Size.pick(z, 49n, 57n, 78n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}}, Li.Ex.k{7n}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, {==}, (Tr.loc.seven(z), (frame(By.Know.at{6n}, {==}), (make.some(z), {==}))))
    case By.Know.lab{}:
      K.ff({Nat.is_le(Nat.add(Push(By.Know.lab{}, z), Frame.of(f, By.Know.lab{})), Nat.add(Pc.Size.pick(z, 49n, 57n, 78n), own)) == True{} : Bool}, i)
    case By.Know.nil{}:
      Li.lin([Ws.Frame.cost(f, By.Know.nil{}), own, Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z)))), Tr.R(z), Pc.Size.o(z), Pc.Size.pick(z, 49n, 57n, 78n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.k{7n}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}, {==}, (frame(By.Know.nil{}, {==}), (make.some(z), {==})))
    case By.Know.imm{}:
      K.ff({Nat.is_le(Nat.add(Push(By.Know.imm{}, z), Frame.of(f, By.Know.imm{})), Nat.add(Pc.Size.pick(z, 49n, 57n, 78n), own)) == True{} : Bool}, i)

def frame.made(a: Pc.Mask(), +y: By.Know, +z: Pc.Size, +f: Cd.Code, +own: Nat, i: Pc.Is.env(a, y, z), frame: @+x: By.Know -> Ws.Is.held(a, x) -> {Nat.is_le(Ws.Frame.cost(f, x), own) == True{} : Bool}) -> {Nat.is_le(Nat.add(Push(y, z), Frame.of(f, y)), Nat.add(Ws.Frame.make(a, z), own)) == True{} : Bool}:
  match a:
    case Nil{}:
      %Equal.sym(By.Know, y, By.Know.nil{}, i) : {Nat.is_le(Nat.add(Push(_, z), Frame.of(f, _)), Nat.add(Pc.Size.pick(z, 35n, 41n, 57n), own)) == True{} : Bool}
      Li.lin([Ws.Frame.cost(f, By.Know.nil{}), own, Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z)))), Pc.Size.pick(z, 35n, 41n, 57n)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, {==}, (frame(By.Know.nil{}, {==}), (make.none(z), {==})))
    case Con{+v, +a2}:
      frame.with(y, z, a2, v, f, own, i, frame)

# The code
# --------

def zero.old(+e: By.Know, +more: Os.Env(), +env: Os.Env(), +n: Nat, h: {env == Os.with([e], more) : Os.Env()}, s: {Os.size(env) == n : Nat}) -> Pc.Ok(Ws.Atom.is_old(Cd.Atom.loc{0n}, n)):
  %s : {Nat.is_lt(0n, _) == True{} : Bool}
  %Equal.sym(Os.Env(), env, Os.with([e], more), h) : {Nat.is_lt(0n, Os.size(_)) == True{} : Bool}
  {==}

# the code c behind the frame
def after(+z: Pc.Size, +a: Pc.Mask(), +b: Pc.Mask(), +c: Cd.Code, +e: By.Know, +env: Os.Env(), +n: Nat, +more: Os.Env(), +most: Nat, +list: Pc.Is.env(Nv.Mask.or(a, b), e, z), +h: {env == Os.with([e], more) : Os.Env()}, +s: {Os.size(env) == n : Nat},
  go: @+x: By.Know -> @+l: Bool -> Pc.Is.env(b, x, z) -> {Nat.is_le(Pc.Cost(c, z, [x], 1n+Tr.R(z), l), most) == True{} : Bool}) ->
  {Nat.is_le(Pc.Cost(Nv.Code.trim(None{}, b, a, Cd.Atom.loc{0n}, n, Nil{}, Cd.Atom.loc{1n}, c), z, env, 1n+Tr.R(z), True{}), Nat.add(Pc.Cut(z, b, a), most)) == True{} : Bool}:
  Ws.trim(z, None{}, b, a, Cd.Atom.loc{0n}, n, Nil{}, Cd.Atom.loc{1n}, c, env, 1n+Tr.R(z), True{}, most, s, zero.old(e, more, env, n, h, s), {==},
    (%or.comm(a, b) : Pc.Is.env(_, By.Atom.know(Cd.Atom.loc{0n}, env), z); %Equal.sym(Os.Env(), env, Os.with([e], more), h) : Pc.Is.env(Nv.Mask.or(a, b), By.Atom.know(Cd.Atom.loc{0n}, _), z); list), x => l => i => _ => go(x, l, i))

# the whole: the first cut, the frame, and the code c behind it
def waited(+z: Pc.Size, +a: Pc.Mask(), +b: Pc.Mask(), +f: Cd.Code, +c: Cd.Code, +e: By.Know, +k: Nat, +late: Bool, +own: Nat, +most: Nat, +ops: Tr.Steps(), +y: Cd.Atom, +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +h: Tr.At(z, [e], late, ops, n, x, env, l, more), +t: {Nat.is_le(x, Pc.Cut(z, a, b)) == True{} : Bool},
  +fr: {Nat.is_le(Nat.add(Push(By.Atom.know(y, env), z), Frame.of(f, By.Atom.know(y, env))), Nat.add(Ws.Frame.make(a, z), own)) == True{} : Bool},
  +g: {Nat.is_le(Pc.Cost(Nv.Code.trim(None{}, b, a, Cd.Atom.loc{0n}, n, Nil{}, Cd.Atom.loc{1n}, c), z, env, 1n+Tr.R(z), True{}), Nat.add(Pc.Cut(z, b, a), most)) == True{} : Bool}) ->
  {Nat.is_le(Pc.Cost(Nv.Code.wait.of(Nv.Ops{ops, y, n}, a, b, f, c), z, [e], k, late), Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Ws.Frame.make(a, z), k), Nat.add(own, most)))) == True{} : Bool}:
  +rest = Nv.Code.trim(None{}, b, a, Cd.Atom.loc{0n}, n, Nil{}, Cd.Atom.loc{1n}, c)
  +d = {Cd.Code.push{f, [y], rest} : Cd.Code}
  +s0 = {Os.St{0n, [e], late} : Os.St}
  +sum = Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Ws.Frame.make(a, z), k), Nat.add(own, most)))
  +kn = By.Atom.know(y, env)
  +w = Pc.Cost(rest, z, env, 1n+Tr.R(z), True{})
  +p0 = Nat.add(27n, Nat.add(Nat.mul(4n, Tr.R(z)), Nat.mul(2n, Pc.Size.o(z))))
  +cc = By.Caps.cost([kn], Tr.R(z), Pc.Size.o(z))
  %Equal.sym(Nat, Os.St.cost(s0, Nv.Ops.code(ops, d), Tr.R(z), Pc.Size.o(z), k), Os.St.cost(Os.Ops.st(ops, Tr.R(z), Pc.Size.o(z), s0), d, Tr.R(z), Pc.Size.o(z), k), Os.ops.cost(ops, d, Tr.R(z), Pc.Size.o(z), k, s0)) : {Nat.is_le(_, sum) == True{} : Bool}
  %Equal.sym(Os.St, Os.Ops.st(ops, Tr.R(z), Pc.Size.o(z), s0), Os.St{x, env, l}, Tr.at.st(z, [e], late, ops, n, x, env, l, more, h)) : {Nat.is_le(Os.St.cost(_, d, Tr.R(z), Pc.Size.o(z), k), sum) == True{} : Bool}
  Li.lin([x, Pc.Cut(z, a, b), p0, cc, Frame.of(f, kn), Ws.Frame.make(a, z), own, w, Pc.Cut(z, b, a), most, k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Hy{1n, Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{10n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{9n}}}}, {==}, (t, (fr, (g, {==}))))

# LAW
def Ws.wait(z, a, b, f, c, e, k, late, own, most, list, frame, go):
  +li = {list : Pc.Is.env(Nv.Mask.or(a, b), e, z)}
  +sum = Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Ws.Frame.make(a, z), k), Nat.add(own, most)))
  Tr.cut(o => {Nat.is_le(Pc.Cost(Nv.Code.wait.of(o, a, b, f, c), z, [e], k, late), sum) == True{} : Bool}, a, b, z, [e], late, Cd.Atom.loc{0n}, 1n, {==}, li,
    +ops => +y => +n => +x => +env => +l => +more => +h => +iy => +t => waited(z, a, b, f, c, e, k, late, own, most, ops, y, n, x, env, l, more, h, t,
      frame.made(a, By.Atom.know(y, env), z, f, own, iy, frame), after(z, a, b, c, e, env, n, more, most, li, Tr.at.env(z, [e], late, ops, n, x, env, l, more, h), Tr.at.size(z, [e], late, ops, n, x, env, l, more, h), go)))
