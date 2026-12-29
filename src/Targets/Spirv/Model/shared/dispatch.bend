import Base
import ./shared/syntax.bend as Sx
import ./shared/tree.bend as Tr
import ./memory.bend as Mm
import ./value.bend as Vl
import ./lane.bend as Ln

# Dispatches
# ==========
#
# All the lanes of a number of groups, which take their steps one at a time.

# Built-in inputs
# ---------------

# which lane it is: the number of its group in x, y and z, its own in the group, how many groups there are, and how many lanes a
# group has
type Which is Data:
  Which{group: Sx.Three, own: Sx.Three, groups: Sx.Three, size: Sx.Three}

def Three.val(t: Sx.Three) -> Sx.Val:
  match t:
    case Sx.Three{x, y, z}:
      Sx.Val.parts{[Vl.U32.val(x), Vl.U32.val(y), Vl.U32.val(z)]}

# a * b + c, for each of x, y and z
def Three.spot(a: Sx.Three, b: Sx.Three, c: Sx.Three) -> Sx.Three:
  match a b c:
    case Sx.Three{ax, ay, az} Sx.Three{bx, by, bz} Sx.Three{cx, cy, cz}:
      Sx.Three{U32.add(U32.mul(ax, bx), cx), U32.add(U32.mul(ay, by), cy), U32.add(U32.mul(az, bz), cz)}

def Three.all(t: Sx.Three) -> U32:
  match t:
    case Sx.Three{x, y, z}:
      U32.mul(x, U32.mul(y, z))

# the number of the place t in rows of the size s, x first
def Three.index(t: Sx.Three, s: Sx.Three) -> U32:
  match t s:
    case Sx.Three{x, y, z} Sx.Three{+sx, sy, _}:
      U32.add(x, U32.mul(sx, U32.add(y, U32.mul(sy, z))))

# the place of the number n in rows of the size s
def Three.place(+n: U32, s: Sx.Three) -> Sx.Three:
  match s:
    case Sx.Three{+x, +y, _}:
      Sx.Three{U32.mod(n, x), U32.mod(U32.div(n, x), y), U32.div(n, U32.mul(x, y))}

# the value of a built-in input (spec 3.21): NumWorkgroups, WorkgroupId, LocalInvocationId, GlobalInvocationId and
# LocalInvocationIndex
def Which.input(w: Which, n: U32) -> Maybe<&2, Sx.Val>:
  match w:
    case Which{group, +own, groups, +size}:
      match n:
        case 24:
          Some{Three.val(groups)}
        case 26:
          Some{Three.val(group)}
        case 27:
          Some{Three.val(own)}
        case 28:
          Some{Three.val(Three.spot(group, size, own))}
        case 29:
          Some{Vl.U32.val(Three.index(own, size))}
        case _:
          None{}

# the lane n of a dispatch
def Which.of(+n: U32, +groups: Sx.Three, +size: Sx.Three) -> Which:
  +all = Three.all(size)
  Which{Three.place(U32.div(n, all), groups), Three.place(U32.mod(n, all), size), groups, size}

# Lanes
# -----

# what is in the variables outside of the functions when a lane starts
def Globals.vars(gs: List<&2, Sx.Global>, +w: Which, vs: Tr.Tree<Sx.Val>) -> Maybe<&2, Tr.Tree<Sx.Val>>:
  match gs:
    case Nil{}:
      Some{vs}
    case Con{Sx.Global{id, _, t, s, init, _, b}, rest}:
      match s:
        case Sx.Storage.buffer{}:
          Globals.vars(rest, w, vs)
        case Sx.Storage.input{}:
          Maybe.bind(&2, U32, Tr.Tree<Sx.Val>, b, n => Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, Which.input(w, n),
            v => Globals.vars(rest, w, Tr.Tree.set(Sx.Val, vs, id, v))))
        case _:
          Globals.vars(rest, w, Tr.Tree.set(Sx.Val, vs, id, Maybe.default(&2, Sx.Val, init, Vl.Val.blank_of(t))))

# the values with a pointer to each of these variables
def Globals.base(gs: List<&2, Sx.Global>, vs: Tr.Tree<Sx.Val>) -> Tr.Tree<Sx.Val>:
  match gs:
    case Nil{}:
      vs
    case Con{Sx.Global{+id, _, t, s, _, b, _}, rest}:
      match s:
        case Sx.Storage.buffer{}:
          Globals.base(rest, Tr.Tree.set(Sx.Val, vs, id, Sx.Val.pointer{Sx.Place.buffer{Maybe.default(&2, U32, b, 0), 0}, t}))
        case _:
          Globals.base(rest, Tr.Tree.set(Sx.Val, vs, id, Sx.Val.pointer{Sx.Place.local{id, Nil{}}, t}))

def Consts.vals(cs: Tr.Tree<Sx.Const>) -> Tr.Tree<Sx.Val>:
  match cs:
    case Tr.Tree.none{}:
      Tr.Tree.none{}
    case Tr.Tree.leaf{Sx.Const{_, v}}:
      Tr.Tree.leaf{v}
    case Tr.Tree.node{a, b}:
      Tr.Tree.node{Consts.vals(a), Consts.vals(b)}

def Blocks.by_label(bs: List<&2, Sx.Block>, t: Tr.Tree<Sx.Block>) -> Tr.Tree<Sx.Block>:
  match bs:
    case Nil{}:
      t
    case Con{Sx.Block{+b, ps, code, m, e}, rest}:
      Blocks.by_label(rest, Tr.Tree.set(Sx.Block, t, b, Sx.Block{b, ps, code, m, e}))

def Funs.blocks(fs: List<&2, Sx.Fun>, t: Tr.Tree<Sx.Block>) -> Tr.Tree<Sx.Block>:
  match fs:
    case Nil{}:
      t
    case Con{Sx.Fun{_, _, _, bs}, rest}:
      Funs.blocks(rest, Blocks.by_label(bs, t))

def Funs.by_id(fs: List<&2, Sx.Fun>, t: Tr.Tree<Sx.Fun>) -> Tr.Tree<Sx.Fun>:
  match fs:
    case Nil{}:
      t
    case Con{Sx.Fun{+f, ty, ps, bs}, rest}:
      Funs.by_id(rest, Tr.Tree.set(Sx.Fun, t, f, Sx.Fun{f, ty, ps, bs}))

def Code.of(m: Sx.Module) -> Ln.Code:
  match m:
    case Sx.Module{_, _, _, x, cs, gs, +fs}:
      Ln.Code{x, Globals.base(gs, Consts.vals(cs)), Funs.by_id(fs, Tr.Tree.none{}), Funs.blocks(fs, Tr.Tree.none{})}

# a lane before its first step; turns: how many steps it may take
def Lane.new(n: U32, vars: Tr.Tree<Sx.Val>, turns: Nat) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{vars, 1073741824}, Nil{}, 0, Nil{}, Sx.Term.leave{}, None{}, turns}

def Lane.start(m: Sx.Module, c: Ln.Code, n: U32, w: Which, turns: Nat) -> Maybe<&2, Ln.Lane>:
  match m:
    case Sx.Module{_, f, _, _, _, gs, _}:
      Maybe.bind(&2, Tr.Tree<Sx.Val>, Ln.Lane, Globals.vars(gs, w, Tr.Tree.none{}), vs => Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(c, f),
        g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Lane.new(n, vs, turns), 0))))

def Module.size(m: Sx.Module) -> Sx.Three:
  match m:
    case Sx.Module{_, _, s, _, _, _, _}:
      s

# the lanes from the number n on, k of them
def Lanes.new(k: Nat, +n: U32, +m: Sx.Module, +c: Ln.Code, +groups: Sx.Three, +turns: Nat) -> Maybe<&2, List<&2, Ln.Lane>>:
  match k:
    case 0n:
      Some{Nil{}}
    case 1n+p:
      Maybe.bind(&2, Ln.Lane, List<&2, Ln.Lane>, Lane.start(m, c, n, Which.of(n, groups, Module.size(m)), turns),
        l => Maybe.map(&2, List<&2, Ln.Lane>, List<&2, Ln.Lane>, ls => Con{l, ls}, Lanes.new(p, U32.inc(n), m, c, groups, turns)))

# Steps
# -----

# the lanes that have not ended, and the buffers
type Run is Data:
  Run.on{ls: List<&2, Ln.Lane>, bs: Mm.Buffers}
  Run.unsupported{}

def Run.after(s: Maybe<&2, Ln.Stepped>, before: List<&2, Ln.Lane>, rest: List<&2, Ln.Lane>) -> Run:
  match s:
    case None{}:
      Run.unsupported{}
    case Some{Ln.Stepped{None{}, bs}}:
      Run.on{List.append(&2, Ln.Lane, before, rest), bs}
    case Some{Ln.Stepped{Some{l}, bs}}:
      Run.on{List.append(&2, Ln.Lane, before, Con{l, rest}), bs}

def Run.lane(ls: List<&2, Ln.Lane>, before: List<&2, Ln.Lane>, c: Ln.Code, bs: Mm.Buffers) -> Run:
  match ls:
    case Nil{}:
      Run.on{before, bs}
    case Con{l, rest}:
      Run.after(Ln.Lane.step(l, c, bs), before, rest)

# a step of the lane n of those that have not ended
def Run.step(r: Run, c: Ln.Code, +n: Nat) -> Run:
  match r:
    case Run.unsupported{}:
      Run.unsupported{}
    case Run.on{+ls, bs}:
      Run.lane(List.drop(&2, Ln.Lane, ls, n), List.take(&2, Ln.Lane, ls, n), c, bs)

def Run.first(r: Run, c: Ln.Code) -> Run:
  match r:
    case Run.unsupported{}:
      Run.unsupported{}
    case Run.on{ls, bs}:
      Run.lane(ls, Nil{}, c, bs)

def Run.count(r: Run) -> Nat:
  match r:
    case Run.unsupported{}:
      0n
    case Run.on{ls, _}:
      List.length(&2, Ln.Lane, ls)

# whether there is no step to take
def Run.is_over(r: Run) -> Bool:
  match r:
    case Run.on{Con{_, _}, _}:
      False{}
    case _:
      True{}

# after f steps at most: the run, what is left of f, and of the order
type Ran is Data:
  Ran{r: Run, left: Nat, order: List<&2, Nat>}

def Run.go.if(f: Nat, over: Bool, +r: Run, +c: Ln.Code, os: List<&2, Nat>) -> Ran:
  match f over os:
    case f True{} os:
      Ran{r, f, os}
    case 0n False{} os:
      Ran{r, 0n, os}
    case 1n+p False{} Nil{}:
      +s = Run.first(r, c)
      Run.go.if(p, Run.is_over(s), s, c, Nil{})
    case 1n+p False{} Con{o, rest}:
      +s = Run.step(r, c, Nat.mod(o, Run.count(r)))
      Run.go.if(p, Run.is_over(s), s, c, rest)

def Run.go(f: Nat, +r: Run, c: Ln.Code, order: List<&2, Nat>) -> Ran:
  Run.go.if(f, Run.is_over(r), r, c, order)

# the start of a dispatch of the module
def Run.start(ls: Maybe<&2, List<&2, Ln.Lane>>, bs: Mm.Buffers) -> Run:
  match ls:
    case None{}:
      Run.unsupported{}
    case Some{xs}:
      Run.on{xs, Mm.Buffers.settle(bs)}

def Run.new(+m: Sx.Module, +c: Ln.Code, +groups: Sx.Three, turns: Nat, bs: Mm.Buffers) -> Run:
  Run.start(Lanes.new(U32.to_nat(U32.mul(Three.all(groups), Three.all(Module.size(m)))), 0, m, c, groups, turns), bs)
