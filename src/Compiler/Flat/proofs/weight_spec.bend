# flat: the laws under the law weight
# ===================================
#
# The load of a def is that of its main block and of the blocks that this one makes, of three
# fixed blocks, and of the two small sides that take its arguments one by one or all at once.
#
# The main part goes by induction over the term: weight_place.bend says what a code may cost in
# each place, and here is one law for each constructor of a term. Each law needs only the table
# of prices (bytes.bend) and the claims for the parts of the term.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../impl.bend as Fa
import ./bytes.bend as By
import ./plain.bend as Pl
import ./weight_place.bend as Pc

def Blocks.load(bs: List<&2, Fl.Block>) -> Nat:
  Pl.Obj.load(Ob.Obj.of(Sl.Blocks.each(bs)))

# the blocks of a function besides its main one: two for a call with too few arguments, and
# the frame that goes on with its case tree
def Fixed.blocks(+k: List<&2, Word(8n)>) -> List<&2, Fl.Block>:
  [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}]

# LAW: the fixed blocks
law fixed:
  for +k: List<&2, Word(8n)>
  {Nat.is_le(Blocks.load(Fixed.blocks(k)), 312n) == True{} : Bool}

# LAW: the call side and the value side of a function whose calls give at most 19 arguments
# at once: q and qs say which of them are dead
law sides:
  for +ns: Nm.Trie<Fc.Info>
  for +k: List<&2, Word(8n)>
  for +dead: Bool
  for +c: Cd.Code
  for +q: Bool
  for +qs: List<&2, Bool>
  for few: {Nat.is_le(List.length(&2, Bool, qs), 18n) == True{} : Bool}
  {Nat.is_le(Nat.add(Blocks.load(Fa.Def.call(ns, Con{q, qs}, Cd.Def.fun{k, dead, c})), Blocks.load(Fa.Def.value(Con{q, qs}, Cd.Def.fun{k, dead, c}))), Nat.add(1060n, Nat.mul(279n, List.length(&2, Bool, qs)))) == True{} : Bool}

# Lists of variables
# ------------------

# an atom that the first n values of the environment have, or a constant
def Atom.is_old(a: Cd.Atom, n: Nat) -> Bool:
  match a:
    case Cd.Atom.loc{i}:
      Nat.is_lt(i, n)
    case _:
      True{}

# so are the lists that a code gets besides the environment list, when arguments wait
def Olds(ds: List<&2, Nv.Pend>, me: Pc.Me(), p: Cd.Atom, +n: Nat) -> Bool:
  match ds me:
    case Nil{} None{}:
      True{}
    case _ _:
      Atom.is_old(p, n) && Nat.is_lt(2n, n)

# LAW: a cut. The list e has the variables of a and of b; the code c gets the part of a. go: what
# c costs with any such list
law trim:
  for +z: Pc.Size
  for +me: Pc.Me()
  for +a: List<&2, Bool>
  for +b: List<&2, Bool>
  for +e: Cd.Atom
  for +n: Nat
  for +ds: List<&2, Nv.Pend>
  for +p: Cd.Atom
  for +c: Cd.Code
  for +env: List<&2, By.Know>
  for +k: Nat
  for +late: Bool
  for +most: Nat
  for size: {List.length(&2, By.Know, env) == n : Nat}
  for old: Pc.Ok(Atom.is_old(e, n))
  for olds: Pc.Ok(Olds(ds, me, p, n))
  for list: Pc.Is.env(Nv.Mask.or(a, b), By.Atom.know(e, env), z)
  for go: @+x: By.Know -> @+l: Bool -> Pc.Is.env(a, x, z) -> Pc.Ok(Bool.or(Bool.not(l), late)) -> Pc.Le(Pc.Cost(c, z, Pc.Env.of(ds, me, x, By.Atom.know(p, env), By.Atom.know(Cd.Atom.loc{2n}, env)), k, l), most)
  Pc.Le(Pc.Cost(Nv.Code.trim(me, a, b, e, n, ds, p, c), z, env, k, late), Nat.add(Pc.Cut(z, a, b), most))

# y is the environment list that a frame has captured: a word of its cell, or empty
def Is.held(s: List<&2, Bool>, y: By.Know) -> Data:
  match s y:
    case _ By.Know.nil{}:
      Pc.Ok(True{})
    case Con{_, _} By.Know.at{w}:
      {w == 6n : Nat}
    case _ _:
      Pc.Ok(False{})

# a frame of the code f, which gets the value that it waited for
def Frame.cost(+f: Cd.Code, y: By.Know) -> Nat:
  +env = {[y, By.Know.at{2n}] : List<&2, By.Know>}
  By.Block.cost(f, env, 2n, 6n, Pc.Cost(f, Pc.Size.small{}, env, 6n, False{}), Pc.Cost(f, Pc.Size.mid{}, env, 6n, False{}), Pc.Cost(f, Pc.Size.large{}, env, 6n, False{}))

# making it: small, middle and large, with a list and without one
def Frame.make(s: List<&2, Bool>, +z: Pc.Size) -> Nat:
  Pc.Bare(s, Pc.Size.pick(z, 35n, 41n, 57n), Pc.Size.pick(z, 49n, 57n, 78n))

# LAW: c with a frame of the code f below it. f needs the variables a, and c needs b
law wait:
  for +z: Pc.Size
  for +a: List<&2, Bool>
  for +b: List<&2, Bool>
  for +f: Cd.Code
  for +c: Cd.Code
  for +e: By.Know
  for +k: Nat
  for +late: Bool
  for +own: Nat
  for +most: Nat
  for list: Pc.Is.env(Nv.Mask.or(a, b), e, z)
  for frame: @+y: By.Know -> Is.held(a, y) -> Pc.Le(Frame.cost(f, y), own)
  for go: @+x: By.Know -> @+l: Bool -> Pc.Is.env(b, x, z) -> Pc.Le(Pc.Cost(c, z, [x], 1n+Pc.Size.r(z), l), most)
  Pc.Le(Pc.Cost(Nv.Code.wait(a, b, f, c), z, [e], k, late), Nat.add(Nat.add(Pc.Cut(z, a, b), Pc.Cut(z, b, a)), Nat.add(Nat.add(Frame.make(a, z), k), Nat.add(own, most))))

# Terms that take an argument
# ---------------------------

# on the path only when the code is that of the main function of a def
def Path.ok(path: Bool, me: Pc.Me()) -> Bool:
  Bool.or(Bool.not(path), Nv.Me.tree(me))

# LAW: a λ. n: how many arguments its body takes on the path
law lam:
  for +z: Pc.Size
  for +ds: List<&2, Nv.Pend>
  for +me: Pc.Me()
  for +path: Bool
  for +n: Nat
  for +q: Bk.Quan
  for +raw: Bool
  for +b: Nv.Out
  for +w: Nat
  for +m: Nat
  for pends: Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Field.ok(m, ds)))
  for tree: Pc.Ok(Path.ok(path, me))
  for least: Pc.Le(192n, w)
  for body: Pc.Claims(Nv.Lam.rest(Nv.Pend.some(ds)), me, path, n, Pc.Out.needs(b), Pc.Out.of(False{}, b), w)
  Pc.Claim(ds, me, path, 1n+n, Pc.Out.needs(Nv.Lam.out(me, ds, q, b)), Pc.Out.of(raw, Nv.Lam.out(me, ds, q, b)), Nat.add(512n, w), z)

# whether a term may take m arguments when its part takes n; on: this part is on the path too
def Prj.pays(path: Bool, on: Bool, n: Nat, m: Nat) -> Bool:
  match path on:
    case False{} False{}:
      True{}
    case True{} True{}:
      Nat.is_le(m, n)
    case True{} False{}:
      Nat.is_le(m, 1n)
    case False{} True{}:
      False{}

# LAW: a function that takes a pair
law prj:
  for +z: Pc.Size
  for +ds: List<&2, Nv.Pend>
  for +me: Pc.Me()
  for +path: Bool
  for +on: Bool
  for +n: Nat
  for +m: Nat
  for +raw: Bool
  for +b: Nv.Out
  for +w: Nat
  for +f: Nat
  for pends: Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Fields.ok(1n+f, ds)))
  for tree: Pc.Ok(Path.ok(path, me))
  for pays: Pc.Ok(Prj.pays(path, on, n, m))
  for least: Pc.Le(192n, w)
  for body: Pc.Claims(Nv.Prj.rest(Nv.Pend.some(ds)), me, on, n, Pc.Out.needs(b), Pc.Out.of(False{}, b), w)
  Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Prj.out(me, ds, b)), Pc.Out.of(raw, Nv.Prj.out(me, ds, b)), Nat.add(256n, w), z)

# LAW: the function that no label reaches
law efq:
  for +z: Pc.Size
  for +ds: List<&2, Nv.Pend>
  for +me: Pc.Me()
  for +path: Bool
  for +raw: Bool
  for pends: Pc.Ok(Pc.Pends.ok(ds))
  for tree: Pc.Ok(Path.ok(path, me))
  Pc.Claim(ds, me, path, 0n, Pc.Out.needs(Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{})), Pc.Out.of(raw, Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{})), 192n, z)

# the same for a match, whose case h takes i arguments and whose default takes j
def Mat.pays(path: Bool, h: Bool, i: Nat, d: Bool, j: Nat, m: Nat) -> Bool:
  match path h d:
    case False{} False{} False{}:
      True{}
    case True{} True{} False{}:
      Nat.is_le(m, 1n+i)
    case True{} False{} True{}:
      Nat.is_le(m, j)
    case True{} False{} False{}:
      Nat.is_le(m, 1n)
    case _ _ _:
      False{}

# LAW: a match that takes a label, which pays more when it is that of an array
law mat:
  for +z: Pc.Size
  for +ds: List<&2, Nv.Pend>
  for +me: Pc.Me()
  for +fs: Maybe<&2, Nat>
  for +k: List<&2, Word(8n)>
  for +path: Bool
  for +oh: Bool
  for +i: Nat
  for +od: Bool
  for +j: Nat
  for +m: Nat
  for +raw: Bool
  for +h: Nv.Out
  for +d: Nv.Out
  for +v: Nat
  for +w: Nat
  for pends: Pc.Ok(Pc.Pends.ok(ds))
  for tree: Pc.Ok(Path.ok(path, me))
  for pays: Pc.Ok(Mat.pays(path, oh, i, od, j, m))
  for least: K.P2(Pc.Le(192n, v), Pc.Le(192n, w))
  for hit: Pc.Claims(Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(ds), fs), Nv.Pend.some(ds)), me, oh, i, Pc.Out.needs(h), Pc.Out.of(False{}, h), v)
  for miss: Pc.Claims(Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(ds), fs), Nv.Pend.some(ds)), me, od, j, Pc.Out.needs(d), Pc.Out.of(False{}, d), w)
  Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mat.mode(Nv.Pend.some(ds), fs), k, h, d)), Nat.add(576n, Nat.add(v, Nat.add(By.Tree.cost(Sl.Tree.named(k)), w))), z)

# LAW: the match behind the fields of a constructor, whose label the code knows
law unit:
  for +z: Pc.Size
  for +ds: List<&2, Nv.Pend>
  for +me: Pc.Me()
  for +fs: Maybe<&2, Nat>
  for +k: List<&2, Word(8n)>
  for +path: Bool
  for +on: Bool
  for +i: Nat
  for +m: Nat
  for +raw: Bool
  for +h: Nv.Out
  for +d: Nv.Out
  for +w: Nat
  for pends: Pc.Ok(Pc.Fields.ok(0n, ds))
  for tree: Pc.Ok(Path.ok(path, me))
  for pays: Pc.Ok(Mat.pays(path, on, i, False{}, 0n, m))
  for hit: Pc.Claims(Nv.Mat.hit(Nv.Mode.unit{}, ds), me, on, i, Pc.Out.needs(h), Pc.Out.of(False{}, h), w)
  Pc.Claim(ds, me, path, m, Pc.Out.needs(Nv.Mat.out(me, ds, Nv.Mode.unit{}, k, h, d)), Pc.Out.of(raw, Nv.Mat.out(me, ds, Nv.Mode.unit{}, k, h, d)), Nat.add(576n, w), z)

# Applications
# ------------

# the variable v has the index i, or no binder
def Var.is(v: Maybe<&2, Nat>, i: Nat) -> Bool:
  match v:
    case Some{j}:
      Nat.is_eq(j, i)
    case None{}:
      True{}

# LAW: a case tree that gets a variable (v: it has a binder). t: its value is raw
law arg:
  for +z: Pc.Size
  for +ds: List<&2, Nv.Pend>
  for +me: Pc.Me()
  for +path: Bool
  for +n: Nat
  for +v: Maybe<&2, Nat>
  for +i: Nat
  for +t: Bool
  for +dead: Bool
  for +raw: Bool
  for +f: Nv.Out
  for +x: Nv.Out
  for +w: Nat
  for pends: Pc.Ok(Pc.Pends.ok(ds))
  for tree: Pc.Ok(Path.ok(path, me))
  for var: Pc.Ok(Var.is(v, i))
  for fun: Pc.Claims(Nv.Call.args(Nv.Call.arg{v, t}, ds), me, path, n, Pc.Out.needs(f), Pc.Out.of(False{}, f), w)
  Pc.Claim(ds, me, path, n, Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, f, x)), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, f, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z)

# App q f x when both parts run first, with no argument that waits
def Run.out(+dead: Bool, f: Nv.Out, x: Nv.Out) -> Nv.Out:
  match f x:
    case Nv.Out{sf, cf, _, af, p} Nv.Out{sx, cx, rx, _, _}:
      Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx))

# the claim for the list of the arguments of f, in a function of any size
def Lists(+f: Nv.Out, +w: Nat) -> Type:
  Sigma<&1, &1, Pc.Listed(Pc.Out.spine(f), Pc.Out.needs(f), Pc.Out.args(f), w, Pc.Size.small{}), _ => Sigma<&1, &1, Pc.Listed(Pc.Out.spine(f), Pc.Out.needs(f), Pc.Out.args(f), w, Pc.Size.mid{}), _ => Pc.Listed(Pc.Out.spine(f), Pc.Out.needs(f), Pc.Out.args(f), w, Pc.Size.large{})>>

# LAW: a call that runs its two parts first
law run:
  for +z: Pc.Size
  for +dead: Bool
  for +raw: Bool
  for +f: Nv.Out
  for +x: Nv.Out
  for +v: Nat
  for +w: Nat
  for fun: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(f), Pc.Out.of(False{}, f), v)
  for list: Lists(f, v)
  for val: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(x), Pc.Out.of(dead, x), w)
  Pc.Low(raw, Pc.Out.needs(Run.out(dead, f, x)), Pc.Out.of(raw, Run.out(dead, f, x)), Nat.add(576n, Nat.add(v, w)), z)

# LAW: the list of the arguments of a call
law run_list:
  for +z: Pc.Size
  for +dead: Bool
  for +f: Nv.Out
  for +x: Nv.Out
  for +v: Nat
  for +w: Nat
  for list: Lists(f, v)
  for val: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(x), Pc.Out.of(dead, x), w)
  Pc.Listed(Pc.Out.spine(Run.out(dead, f, x)), Pc.Out.needs(Run.out(dead, f, x)), Pc.Out.args(Run.out(dead, f, x)), Nat.add(576n, Nat.add(v, w)), z)

# Terms that take no argument
# ---------------------------

# LAW: such a term behind the arguments that wait for it
law lift:
  for +z: Pc.Size
  for +ds: List<&2, Nv.Pend>
  for +me: Pc.Me()
  for +raw: Bool
  for +o: Nv.Out
  for +w: Nat
  for pends: Pc.Ok(Pc.Pends.ok(ds))
  for own: Pc.Low(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, z)
  for low: Pc.Low(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, z)
  Pc.Claim(ds, me, False{}, 0n, Pc.Out.needs(Nv.Out.leaf(ds, me, o)), Pc.Out.of(raw, Nv.Out.leaf(ds, me, o)), w, z)

# LAW: a term that takes no argument on the path
law none:
  for +z: Pc.Size
  for +ds: List<&2, Nv.Pend>
  for +me: Pc.Me()
  for +s: List<&2, Bool>
  for +c: Cd.Code
  for +w: Nat
  for tree: Pc.Ok(Nv.Me.tree(me))
  for own: Pc.Claim(ds, me, False{}, 0n, s, c, w, z)
  Pc.Claim(ds, me, True{}, 0n, s, c, w, z)

# LAW: a variable. t: whether it is raw, when it has a binder
law var:
  for +z: Pc.Size
  for +i: Nat
  for +t: Maybe<&2, Bool>
  for +raw: Bool
  Pc.Low(raw, Pc.Out.needs(Nv.Var.out(i, t)), Pc.Out.of(raw, Nv.Var.out(i, t)), Nat.add(448n, Nat.mul(256n, i)), z)

# LAW: the name of a def
law ref:
  for +z: Pc.Size
  for +k: List<&2, Word(8n)>
  for +g: Maybe<&2, Nv.Sig>
  for +raw: Bool
  Pc.Low(raw, Pc.Out.needs(Nv.Ref.out(k, g)), Pc.Out.of(raw, Nv.Ref.out(k, g)), 448n, z)

law ref_list:
  for +z: Pc.Size
  for +k: List<&2, Word(8n)>
  for +g: Maybe<&2, Nv.Sig>
  Pc.Listed(Pc.Out.spine(Nv.Ref.out(k, g)), Pc.Out.needs(Nv.Ref.out(k, g)), Pc.Out.args(Nv.Ref.out(k, g)), 448n, z)

# LAW: a constant: a label, a proof or a type
law const:
  for +z: Pc.Size
  for +a: Cd.Atom
  for +raw: Bool
  for no: Pc.Ok(Atom.is_old(a, 0n))
  Pc.Low(raw, Pc.Out.needs(Nv.Out.value(Nil{}, Cd.Code.ret{a})), Pc.Out.of(raw, Nv.Out.value(Nil{}, Cd.Code.ret{a})), 192n, z)

# LAW: a term with its type
law ann:
  for +z: Pc.Size
  for +raw: Bool
  for +x: Nv.Out
  for +w: Nat
  for val: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(x), Pc.Out.of(False{}, x), w)
  Pc.Low(raw, Pc.Out.needs(Nv.Ann.out(x)), Pc.Out.of(raw, Nv.Ann.out(x)), Nat.add(512n, w), z)

# LAW: a term with a variable for another one
law let:
  for +z: Pc.Size
  for +q: Bk.Quan
  for +raw: Bool
  for +x: Nv.Out
  for +f: Nv.Out
  for +v: Nat
  for +w: Nat
  for val: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(x), Pc.Out.of(Cd.Quan.is_dead(q), x), v)
  for body: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(f), Pc.Out.of(False{}, f), w)
  Pc.Low(raw, Pc.Out.needs(Nv.Let.out(q, x, f)), Pc.Out.of(raw, Nv.Let.out(q, x, f)), Nat.add(576n, Nat.add(v, w)), z)

# LAW: a pair. When the raw codes of both parts are constants, it is one constant
law tup:
  for +z: Pc.Size
  for +q: Bk.Quan
  for +raw: Bool
  for +x: Nv.Out
  for +y: Nv.Out
  for +v: Nat
  for +w: Nat
  for one: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(x), Pc.Out.of(Bool.or(raw, Cd.Quan.is_dead(q)), x), v)
  for two: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(y), Pc.Out.of(raw, y), w)
  for raw_one: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(x), Pc.Out.of(True{}, x), v)
  for raw_two: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(y), Pc.Out.of(True{}, y), w)
  Pc.Low(raw, Pc.Out.needs(Nv.Tup.out(q, x, y)), Pc.Out.of(raw, Nv.Tup.out(q, x, y)), Nat.add(576n, Nat.add(v, w)), z)

# LAW: a rewrite: its proof, and its body
law rwt:
  for +z: Pc.Size
  for +raw: Bool
  for +x: Nv.Out
  for +y: Nv.Out
  for +v: Nat
  for +w: Nat
  for one: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(x), Pc.Out.of(False{}, x), v)
  for two: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(y), Pc.Out.of(False{}, y), w)
  Pc.Low(raw, Pc.Out.needs(Nv.Rwt.out(x, y)), Pc.Out.of(raw, Nv.Rwt.out(x, y)), Nat.add(576n, Nat.add(v, w)), z)

# LAW: the smaller of two quantities
law min:
  for +z: Pc.Size
  for +raw: Bool
  for +x: Nv.Out
  for +y: Nv.Out
  for +v: Nat
  for +w: Nat
  for one: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(x), Pc.Out.of(False{}, x), v)
  for two: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(y), Pc.Out.of(False{}, y), w)
  Pc.Low(raw, Pc.Out.needs(Nv.Min.out(x, y)), Pc.Out.of(raw, Nv.Min.out(x, y)), Nat.add(320n, Nat.add(v, w)), z)
