# Link: what the code of a function finds around it
# =================================================
#
# World(gs, ...): each function of the list gs is in the module and in its table at its
# number, with the code of Emit; it is valid, and the program uses its labels. This is all
# that the simulation needs to know of the module. fs: the program; ds: the bounds of calls.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/func.bend as F
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./uses.bend as Us
import ./labs.bend as La
import ./codes.bend as Cd
import ./bodies.bend as Bo
import ./slots.bend as Sl
import ../../../Native/proofs/same.bend as Sam
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/lin.bend as L

# Labels
# ------

def Exps.labs(es: List<&2, Nt.Exp>, +n: Nu.Nums) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(La.Labs(e, n), Exps.labs(rest, n))

# of a test of x and y
def Test.labs(+o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +n: Nu.Nums) -> Data:
  K.P2(La.Labs(x, n), K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), K.P2(L.When(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n))))

# the program uses each label that the code of c names
def Ins.labs(c: Nt.Ins, +n: Nu.Nums) -> Data:
  match c:
    case Nt.Ins.let{e, c2}:
      K.P2(La.Labs(e, n), Ins.labs(c2, n))
    case Nt.Ins.if{+o, x, y, h, m}:
      K.P2(Test.labs(o, x, y, n), K.P2(Ins.labs(h, n), Ins.labs(m, n)))
    case Nt.Ins.cell{t, es, c2}:
      K.P2(La.Cell.labs(n, t), K.P2(Exps.labs(es, n), Ins.labs(c2, n)))
    case Nt.Ins.call{_, es, c2}:
      K.P2(Exps.labs(es, n), Ins.labs(c2, n))
    case Nt.Ins.fix{+o, x, y, a, _, es, c2}:
      K.P2(Test.labs(o, x, y, n), K.P2(La.Labs(a, n), K.P2(Exps.labs(es, n), Ins.labs(c2, n))))
    case Nt.Ins.store{a, _, e, c2}:
      K.P2(La.Labs(a, n), K.P2(La.Labs(e, n), Ins.labs(c2, n)))
    case Nt.Ins.set{_, e, c2}:
      K.P2(La.Labs(e, n), Ins.labs(c2, n))
    case Nt.Ins.put{a, x, e, c2}:
      K.P2(La.Labs(a, n), K.P2(La.Labs(x, n), K.P2(La.Labs(e, n), Ins.labs(c2, n))))
    case Nt.Ins.grow{e, c2}:
      K.P2(La.Labs(e, n), Ins.labs(c2, n))
    case Nt.Ins.jump{_, es}:
      Exps.labs(es, n)
    case Nt.Ins.goto{e, es}:
      K.P2(Exps.labs(es, n), La.Labs(e, n))
    case Nt.Ins.ret{e}:
      La.Labs(e, n)
    case Nt.Ins.trap{}:
      Unit
    case Nt.Ins.flat_grow{e, c2}:
      K.P2(La.Labs(e, n), Ins.labs(c2, n))
    case Nt.Ins.flat_set{a, e, c2}:
      K.P2(La.Labs(a, n), K.P2(La.Labs(e, n), Ins.labs(c2, n)))
    case Nt.Ins.flat_get{e, c2}:
      K.P2(La.Labs(e, n), Ins.labs(c2, n))

def p2.labs(-es: List<&2, Nt.Exp>, -n: Nu.Nums, -d: Nt.Ins) -> Data:
  K.P2(Exps.labs(es, n), Ins.labs(d, n))


def p2.Labs(-e: Nt.Exp, -n: Nu.Nums, -d: Nt.Ins) -> Data:
  K.P2(La.Labs(e, n), Ins.labs(d, n))


# Functions
# ---------

def Body.ls(b: Em.Body) -> Maybe<&2, U32>:
  match b:
    case Em.Body{_, ls, _}:
      ls

def types.ls(f: Nt.Fn, k0: Nat, c: Nt.Ins) -> List<&2, Sx.Wasm.Valtype>:
  F.Locals.types(Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))


# the code of the function d in the module
def Code(d: Nt.Fun, +n: Nu.Nums) -> List<&2, C.As>:
  Lo.Low.code(Bo.Body.xs(Em.Fun.put(d)), n)

def Words(k: Nat) -> List<&2, Sx.Wasm.Valtype>:
  List.replicate(Sx.Wasm.Valtype, k, C.i64())

# the function i is in the table 0
def Entry(-o: Ms.Out, -i: U32) -> Data:
  {Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, Ms.Out.tables(o), 0), Ex.Wasm.addr(S.I(i))) == Some{Sx.Wasm.Value.func{i}} : Maybe<&2, Sx.Wasm.Value>}

# the functions of k words have the type of those of m words only when k is m
def Arity(-fx: Ex.Wasm.Fixed, -k: Nat, -m: Nat) -> Data:
  {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), Em.Type.words(k), Em.Type.words(m)) == Nat.is_eq(k, m) : Bool}

# for the d numbers after m too
def Upto(d: Nat, -fx: Ex.Wasm.Fixed, +k: Nat, +m: Nat) -> Data:
  match d:
    case 0n:
      Arity(fx, k, m)
    case 1n+e:
      K.P2(Arity(fx, k, m), Upto(e, fx, k, 1n+m))

def upto(d: Nat, i: Nat, -fx: Ex.Wasm.Fixed, +k: Nat, +m: Nat, h: Upto(d, fx, k, m), l: K.Yes(Nat.is_le(i, d))) -> Arity(fx, k, Nat.add(i, m)):
  match d i:
    case 0n 0n:
      h
    case 1n+_ 0n:
      (a, _) = h
      a
    case 0n 1n++j:
      K.ff(Arity(fx, k, Nat.add(1n+j, m)), l)
    case 1n+e 1n++j:
      (_, b) = h
      %K.add.succ(j, m) : Arity(fx, k, _)
      upto(e, j, fx, k, 1n+m, b, l)

# for each number of words up to the largest of fs
def Kinds(fs: List<&2, Nt.Fun>, -fx: Ex.Wasm.Fixed, +k: Nat) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{_, m, _}, rest}:
      K.P2(Upto(m, fx, k, 0n), Kinds(rest, fx, k))

def kinds(fs: List<&2, Nt.Fun>, -fx: Ex.Wasm.Fixed, +k: Nat, +m: Nat, h: Kinds(fs, fx, k), e: K.Yes(Nt.Fun.any_takes(fs, m))) -> Arity(fx, k, m):
  match fs:
    case Nil{}:
      K.ff(Arity(fx, k, m), e)
    case Con{Nt.Fun{_, +j, _}, +rest}:
      (a, b) = h
      By.bool.of(Nat.is_le(m, j), b2 => @h2: K.Yes(Bool.or(b2, Nt.Fun.any_takes(rest, m))) -> Arity(fx, k, m), eb => h2 => (%K.add.zero(m) : Arity(fx, k, _); upto(j, m, fx, k, 0n, a, eb)), eb => h2 => kinds(rest, fx, k, m, b, h2))(e)

def Here(d: Nt.Fun, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) -> Data:
  match d:
    case Nt.Fun{+f, +k, +c}:
      +i = U32.from_nat(Sl.Num(n, f))
      +b = {d : Nt.Fun}
      # its number is in each word that names it
      K.P2(Ca.Is(fx, i, Em.Type.words(k), Words(k), F.Locals.types(Body.ls(Em.Fun.put(b))), C.As.code(Code(b, n), Nil{})), K.P2(K.P2(Entry(o, i), {Re.Lw(n, Nt.Wd.fun{f}) == i : U32}),
        K.P2(Kinds(fs, fx, k), K.P2(K.Yes(Nt.Ins.is_valid(c, k, fs, ds, Nt.Fn.depth(f, ds))),
          K.P2(K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+k))), Ins.labs(c, n))))))

def World(gs: List<&2, Nt.Fun>, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{d, rest}:
      K.P2(Here(d, fx, o, n, fs, ds), World(rest, fx, o, n, fs, ds))

# Costs
# -----

# more than the code of any function of gs costs, when a call costs at most z
def Sum(gs: List<&2, Nt.Fun>, +n: Nu.Nums, +z: Nat) -> Nat:
  match gs:
    case Nil{}:
      0n
    case Con{d, rest}:
      Nat.add(Co.Cost(Code(d, n), z), Sum(rest, n, z))

# what a call costs in a run with the fuel k
def Most(k: Nat, +fs: List<&2, Nt.Fun>, +n: Nu.Nums) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+j:
      Sum(fs, n, Most(j, fs, n))

# Finding a function
# ------------------

# only the tables of the store matter
def here.same(d: Nt.Fun, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -q: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, e: {Ms.Out.tables(q) == Ms.Out.tables(o) : List<&2, Ex.Wasm.Tab>}, h: Here(d, fx, o, n, fs, ds)) -> Here(d, fx, q, n, fs, ds):
  match d:
    case Nt.Fun{+f, _, _}:
      (h1, h2) = h
      (h3, h4) = h2
      (h5, h6) = h3
      +i = U32.from_nat(Sl.Num(n, f))
      (h1, (((%Equal.sym(List<&2, Ex.Wasm.Tab>, Ms.Out.tables(q), Ms.Out.tables(o), e) : {Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, _, 0), Ex.Wasm.addr(S.I(i))) == Some{Sx.Wasm.Value.func{i}} : Maybe<&2, Sx.Wasm.Value>}; h5 : Entry(q, i)), h6), h4))

def world.same(gs: List<&2, Nt.Fun>, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +q: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +e: {Ms.Out.tables(q) == Ms.Out.tables(o) : List<&2, Ex.Wasm.Tab>}, h: World(gs, fx, o, n, fs, ds)) -> World(gs, fx, q, n, fs, ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      (a, b) = h
      (here.same(d, fx, o, q, n, fs, ds, e, a), world.same(rest, fx, o, q, n, fs, ds, e, b))

def Fun.name(d: Nt.Fun) -> Nt.Fn:
  Sl.Fun.name(d)

# the function f of the program
def find(gs: List<&2, Nt.Fun>, +f: Nt.Fn, +d: Nt.Fun, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, h: World(gs, fx, o, n, fs, ds), +e: {Nt.Fun.find(gs, f) == Some{d} : Maybe<&2, Nt.Fun>}) ->
  K.P2({Fun.name(d) == f : Nt.Fn}, Here(d, fx, o, n, fs, ds)):
  match gs:
    case Nil{}:
      K.none.some(Nt.Fun, K.P2({Fun.name(d) == f : Nt.Fn}, Here(d, fx, o, n, fs, ds)), d, e)
    case Con{+g, +rest}:
      (h1, h2) = h
      By.bool.of(Nt.Fun.is_at(g, f), b => @e3: {Nt.Fun.find.if(b, g, u => Nt.Fun.find(rest, f)) == Some{d} : Maybe<&2, Nt.Fun>} -> K.P2({Fun.name(d) == f : Nt.Fn}, Here(d, fx, o, n, fs, ds)), +eb => e3 => (%K.some.inj(Nt.Fun, g, d, e3) : K.P2({Fun.name(_) == f : Nt.Fn}, Here(_, fx, o, n, fs, ds)); ({\{Nt.Fun: f2 => _ => _ => h3 => Sam.fn.eq(f2, f, h3); \{}} : @g2: Nt.Fun -> @h3: K.Yes(Nt.Fun.is_at(g2, f)) -> {Fun.name(g2) == f : Nt.Fn}}(g, eb), h1)), eb => e3 => find(rest, f, d, fx, o, n, fs, ds, h2, e3))(e)

# it costs no more than all of them
def cost(gs: List<&2, Nt.Fun>, +f: Nt.Fn, +d: Nt.Fun, +n: Nu.Nums, +z: Nat, +e: {Nt.Fun.find(gs, f) == Some{d} : Maybe<&2, Nt.Fun>}) -> K.Yes(Nat.is_le(Co.Cost(Code(d, n), z), Sum(gs, n, z))):
  match gs:
    case Nil{}:
      K.none.some(Nt.Fun, K.Yes(Nat.is_le(Co.Cost(Code(d, n), z), Sum(gs, n, z))), d, e)
    case Con{+g, +rest}:
      By.bool(Nt.Fun.is_at(g, f), b => @e3: {Nt.Fun.find.if(b, g, u => Nt.Fun.find(rest, f)) == Some{d} : Maybe<&2, Nt.Fun>} -> K.Yes(Nat.is_le(Co.Cost(Code(d, n), z), Nat.add(Co.Cost(Code(g, n), z), Sum(rest, n, z)))), e3 => (%K.some.inj(Nt.Fun, g, d, e3) : K.Yes(Nat.is_le(Co.Cost(Code(_, n), z), Nat.add(Co.Cost(Code(g, n), z), Sum(rest, n, z)))); K.le.add(Co.Cost(Code(g, n), z), Sum(rest, n, z))), e3 => K.le.trans(Co.Cost(Code(d, n), z), Sum(rest, n, z), Nat.add(Co.Cost(Code(g, n), z), Sum(rest, n, z)), cost(rest, f, d, n, z, e3), L.le.up(Co.Cost(Code(g, n), z), Sum(rest, n, z))))(e)
