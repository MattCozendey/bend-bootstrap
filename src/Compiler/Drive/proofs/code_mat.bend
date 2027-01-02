# Drive, codes: a split that looks for a constructor
# ==================================================
#
# When the first component must be a label, the program looks for a constructor at once
# (Dr.St.norm). Where the value is none, K is stuck some steps later.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/vals.bend as Vl
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./test_ent.bend as En
import ./test_norm.bend as No
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_rfl.bend as Rf

# The code after the split
# ------------------------

# the code that makes two environments and then looks for the label j of the level i
def looks(a1: Cd.Atom, b1: Cd.Atom, a2: Cd.Atom, b2: Cd.Atom, i: Nat, j: List<&2, Word(8n)>, h: Cd.Code, m: Cd.Code) -> Cd.Code:
  Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}}

def Finds(-l: Nat, -G: Cd.Code -> Type) -> Type:
  @+a1: Cd.Atom -> @+b1: Cd.Atom -> @+a2: Cd.Atom -> @+b2: Cd.Atom -> @+i: Nat -> @+j: List<&2, Word(8n)> -> @+h: Cd.Code -> @+m: Cd.Code -> @+e: R.True(Nat.is_eq(i, l)) -> G(looks(a1, b1, a2, b2, i, j, h, m))

def looks.con(c: Cd.Code, +a1: Cd.Atom, +b1: Cd.Atom, -l: Nat, -G: Cd.Code -> Type, e: R.True(Dr.Code.is_mat(Cd.Code.con{a1, b1, c}, l)), f: Finds(l, G)) -> G(Cd.Code.con{a1, b1, c}):
  match c:
    case Cd.Code.con{+a2, +b2, +d}:
      match d:
        case Cd.Code.mat{+a, +j, +h, +m}:
          match a:
            case Cd.Atom.loc{+i}:
              f(a1, b1, a2, b2, i, j, h, m, e)
            case Cd.Atom.lab{_}:
              K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a, j, h, m}}}), e)
            case Cd.Atom.rfl{}:
              K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a, j, h, m}}}), e)
            case Cd.Atom.opq{}:
              K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a, j, h, m}}}), e)
            case Cd.Atom.nil{}:
              K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a, j, h, m}}}), e)
            case Cd.Atom.glo{_}:
              K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a, j, h, m}}}), e)
            case Cd.Atom.bad{}:
              K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a, j, h, m}}}), e)
        case Cd.Code.ret{_}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.lit{_}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.eval{_}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.app{_, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.apply{_, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.call{_, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.jump{_}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.push{_, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.tup{_, _, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.con{_, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.clo{_, _, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.exp{_, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.pap{_, _, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.open{_, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.split{_, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.unpair{_, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.data{_, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.rfl{_, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.min{_, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.cut{_, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.more{_, _, _}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
        case Cd.Code.stuck{}:
          K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d}}), e)
    case Cd.Code.ret{_}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.lit{_}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.eval{_}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.app{_, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.apply{_, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.call{_, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.jump{_}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.push{_, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.tup{_, _, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.clo{_, _, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.exp{_, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.pap{_, _, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.open{_, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.split{_, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.unpair{_, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.data{_, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.mat{_, _, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.case{_, _, _, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.rfl{_, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.min{_, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.cut{_, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.more{_, _, _}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)
    case Cd.Code.stuck{}:
      K.ff(G(Cd.Code.con{a1, b1, c}), e)

def looks.use(c: Cd.Code, -l: Nat, -G: Cd.Code -> Type, e: R.True(Dr.Code.is_mat(c, l)), f: Finds(l, G)) -> G(c):
  match c:
    case Cd.Code.con{+a1, +b1, +d}:
      looks.con(d, a1, b1, l, G, e, f)
    case Cd.Code.ret{_}:
      K.ff(G(c), e)
    case Cd.Code.lit{_}:
      K.ff(G(c), e)
    case Cd.Code.eval{_}:
      K.ff(G(c), e)
    case Cd.Code.app{_, _, _}:
      K.ff(G(c), e)
    case Cd.Code.apply{_, _, _}:
      K.ff(G(c), e)
    case Cd.Code.call{_, _}:
      K.ff(G(c), e)
    case Cd.Code.jump{_}:
      K.ff(G(c), e)
    case Cd.Code.push{_, _, _}:
      K.ff(G(c), e)
    case Cd.Code.tup{_, _, _, _}:
      K.ff(G(c), e)
    case Cd.Code.clo{_, _, _, _}:
      K.ff(G(c), e)
    case Cd.Code.exp{_, _, _}:
      K.ff(G(c), e)
    case Cd.Code.pap{_, _, _, _}:
      K.ff(G(c), e)
    case Cd.Code.open{_, _}:
      K.ff(G(c), e)
    case Cd.Code.split{_, _, _}:
      K.ff(G(c), e)
    case Cd.Code.unpair{_, _}:
      K.ff(G(c), e)
    case Cd.Code.data{_, _}:
      K.ff(G(c), e)
    case Cd.Code.mat{_, _, _, _}:
      K.ff(G(c), e)
    case Cd.Code.case{_, _, _, _, _}:
      K.ff(G(c), e)
    case Cd.Code.rfl{_, _}:
      K.ff(G(c), e)
    case Cd.Code.min{_, _}:
      K.ff(G(c), e)
    case Cd.Code.cut{_, _}:
      K.ff(G(c), e)
    case Cd.Code.more{_, _, _}:
      K.ff(G(c), e)
    case Cd.Code.stuck{}:
      K.ff(G(c), e)

# Values
# ------

def is_lab(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.lab{_}:
      True{}
    case _:
      False{}

def nat.eq(a: Nat, b: Nat, h: R.True(Nat.is_eq(a, b))) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, nat.eq(p, q, h))

# an environment has as many values as symbols
def syms.len(e: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -xs: Cd.Val, h: R.Is(D.Syms.den(kd, r, e), xs)) -> {Vl.len(xs) == List.length(&2, Dr.Sym, e) : Nat}:
  match e:
    case Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => {Vl.len(z) == 0n : Nat}, xs, h, {==})
    case Con{+s, +rest}:
      Sy.con.use(D.Sym.den(kd, r, s), D.Syms.den(kd, r, rest), z => {Vl.len(z) == 1n+List.length(&2, Dr.Sym, rest) : Nat}, xs, h,
        y => ys => a => b => Equal.cong(Nat, Nat, n => 1n+n, Vl.len(ys), List.length(&2, Dr.Sym, rest), syms.len(rest, kd, r, ys, b)))

# The run of K
# ------------

# K looks for a label at y, which is none
def mat.run(+x: R.Cx, +n: Nat, +a1: Cd.Atom, +b1: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +i: Nat, +j: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +y: Cd.Val, +z: Cd.Val, +l: {Vl.len(xs) == i : Nat},
  +nl: {is_lab(y) == False{} : Bool}, +k: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{looks(a1, b1, a2, b2, i, j, h, m), Cd.Val.snoc(Cd.Val.snoc(xs, y), z), gs}} : Cd.Step}, f1: R.Fine(x, 1n+n), +f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  +X = Cd.Val.snoc(Cd.Val.snoc(xs, y), z)
  Se.with2.use(Cd.Atom.val(R.Cx.defs(x), X, a1), Cd.Atom.val(R.Cx.defs(x), X, b1), u => w => Cd.Step.next{Cd.State{Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}, Cd.Val.snoc(X, Cd.Val.con{u, w}), gs}}, R.Cx.at(x, 1n+n), R.Stuck(x),
    Ru.at.next(x, n, Cd.State{looks(a1, b1, a2, b2, i, j, h, m), X, gs}, k), f1,
    u => w => _ => _ => k1 => Se.with2.use(Cd.Atom.val(R.Cx.defs(x), Cd.Val.snoc(X, Cd.Val.con{u, w}), a2), Cd.Atom.val(R.Cx.defs(x), Cd.Val.snoc(X, Cd.Val.con{u, w}), b2),
      u2 => w2 => Cd.Step.next{Cd.State{Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs}}, R.Cx.at(x, 2n+n), R.Stuck(x),
      Ru.at.next(x, 1n+n, Cd.State{Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}, Cd.Val.snoc(X, Cd.Val.con{u, w}), gs}, k1), f2,
      u2 => w2 => _ => _ => k2 => (3n+n, Equal.trans(Cd.Step, R.Cx.at(x, 3n+n),
        Cd.Step.with(Cd.Val.at(Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), i), v => Cd.Step.mat(v, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs)), Cd.Step.stuck{},
        Ru.at.next(x, 2n+n, Cd.State{Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs}, k2),
        (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.at(Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), i), Some{y},
            Vl.at.old(Cd.Val.snoc(X, Cd.Val.con{u, w}), i, Cd.Val.con{u2, w2}, y, Vl.at.old(X, i, Cd.Val.con{u, w}, y, Vl.at.old(Cd.Val.snoc(xs, y), i, z, y, Vl.at.new2(xs, y, i, l))))) :
          {Cd.Step.with(_, v => Cd.Step.mat(v, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs)) == Cd.Step.stuck{} : Cd.Step};
          {\{Cd.Val.lab: +w1261 => n2 => K.ft({Cd.Step.mat(Cd.Val.lab{w1261}, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs) == Cd.Step.stuck{} : Cd.Step}, n2); \{Cd.Val.rfl: n2 => {==}; \{Cd.Val.opq: n2 => {==}; \{Cd.Val.tup: _ => _ => _ => n2 => {==}; \{Cd.Val.fun: _ => _ => _ => n2 => {==}; \{Cd.Val.exp: _ => _ => n2 => {==}; \{Cd.Val.pap: _ => _ => _ => n2 => {==}; \{Cd.Val.nil: n2 => {==}; \{Cd.Val.con: _ => _ => n2 => {==}; \{}}}}}}}}}} : @v2: Cd.Val -> @n2: {is_lab(v2) == False{} : Bool} -> {Cd.Step.mat(v2, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs) == Cd.Step.stuck{} : Cd.Step}}(y, nl))))))

def split.stuck(+c2: Cd.Code, +e: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +n: Nat, +v: Cd.Val, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), w: R.True(Dr.Code.is_mat(c2, List.length(&2, Dr.Sym, e))),
  nv: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, k: {R.Cx.at(x, n) == Cd.Step.split(False{}, v, c2, xs, gs) : Cd.Step}, f1: R.Fine(x, 1n+n), +f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  looks.use(c2, List.length(&2, Dr.Sym, e), c => @k: {R.Cx.at(x, n) == Cd.Step.split(False{}, v, c, xs, gs) : Cd.Step} -> R.Stuck(x), w,
    +a1 => +b1 => +a2 => +b2 => +i => +j => +h => +m => +q => k => {\{Cd.Val.tup: \{Bk.Quan.Q0: _ => _ => nv2 => k4 => (n, k4); \{Bk.Quan.Q1: +y => +z => nv2 => k4 => mat.run(x, n, a1, b1, a2, b2, i, j, h, m, xs, gs, y, z, Equal.trans(Nat, Vl.len(xs), List.length(&2, Dr.Sym, e), i, syms.len(e, R.Cx.defs(x), r, xs, b), Equal.sym(Nat, i, List.length(&2, Dr.Sym, e), nat.eq(i, List.length(&2, Dr.Sym, e), q))), {\{Cd.Val.lab: k2 => h2 => Ki.some.none(R.Ctor, {True{} == False{} : Bool}, R.Ctor{k2, z}, h2); \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => {==}; \{Cd.Val.con: _ => _ => h2 => {==}; \{}}}}}}}}}} : @y2: Cd.Val -> @h2: {R.K.view(Cd.Val.tup{Bk.Quan.Q1{}, y2, z}) == None{} : Maybe<&2, R.Ctor>} -> {is_lab(y2) == False{} : Bool}}(y, nv2), k4, f1, f2); \{Bk.Quan.Q2: +y => +z => nv2 => k4 => mat.run(x, n, a1, b1, a2, b2, i, j, h, m, xs, gs, y, z, Equal.trans(Nat, Vl.len(xs), List.length(&2, Dr.Sym, e), i, syms.len(e, R.Cx.defs(x), r, xs, b), Equal.sym(Nat, i, List.length(&2, Dr.Sym, e), nat.eq(i, List.length(&2, Dr.Sym, e), q))), {\{Cd.Val.lab: k3 => h3 => Ki.some.none(R.Ctor, {True{} == False{} : Bool}, R.Ctor{k3, z}, h3); \{Cd.Val.rfl: h3 => {==}; \{Cd.Val.opq: h3 => {==}; \{Cd.Val.tup: _ => _ => _ => h3 => {==}; \{Cd.Val.fun: _ => _ => _ => h3 => {==}; \{Cd.Val.exp: _ => _ => h3 => {==}; \{Cd.Val.pap: _ => _ => _ => h3 => {==}; \{Cd.Val.nil: h3 => {==}; \{Cd.Val.con: _ => _ => h3 => {==}; \{}}}}}}}}}} : @y3: Cd.Val -> @h3: {R.K.view(Cd.Val.tup{Bk.Quan.Q2{}, y3, z}) == None{} : Maybe<&2, R.Ctor>} -> {is_lab(y3) == False{} : Bool}}(y, nv2), k4, f1, f2); \{}}}}; \{Cd.Val.lab: _ => nv2 => k4 => (n, k4); \{Cd.Val.rfl: nv2 => k4 => (n, k4); \{Cd.Val.opq: nv2 => k4 => (n, k4); \{Cd.Val.fun: _ => _ => _ => nv2 => k4 => (n, k4); \{Cd.Val.exp: _ => _ => nv2 => k4 => (n, k4); \{Cd.Val.pap: _ => _ => _ => nv2 => k4 => (n, k4); \{Cd.Val.nil: nv2 => k4 => (n, k4); \{Cd.Val.con: _ => _ => nv2 => k4 => (n, k4); \{}}}}}}}}}} : @v2: Cd.Val -> @nv2: {R.K.view(v2) == None{} : Maybe<&2, R.Ctor>} -> @k4: {R.Cx.at(x, n) == Cd.Step.split(False{}, v2, looks(a1, b1, a2, b2, i, j, h, m), xs, gs) : Cd.Step} -> R.Stuck(x)}(v, nv, k))(k)

# Functions and thunks
# --------------------

# a function is no constructor
def closure.view(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, R.Cx.env(x), env, r, v), c: {R.Node.is_closure(nd) == True{} : Bool}) -> {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}:
  match nd:
    case Dr.Node.fun{+d, +f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, ys => p => {==})
    case Dr.Node.pap{+j, +d, +a}:
      Vk.map.use(D.Sym.den(R.Cx.defs(x), r, a), z => Cd.Val.pap{j, d, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, ys => p => {==})
    case Dr.Node.exp{+f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, ys => p => {==})
    case Dr.Node.any{}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.tup{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.row{_}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.ctor{_, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.norm{_}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.view{_, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.two{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.part{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.rest{_, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.tail{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.open{_}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.prim{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.pick{_, a, _, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)

# clo: whether the entry has a function or a thunk
def norm.if(clo: Bool, +e0: Dr.Ent, +i: Nat, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v),
  +ke: R.EntOk(e0, x, i, env, r, v), +c: {R.Node.is_closure(Dr.Ent.node(e0)) == clo : Bool}, f: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>} -> R.Stuck(x)) -> R.Act.is(Dr.St.norm(e0, Dr.St{u, fs, t, o}, i), x, env):
  match clo:
    case False{}:
      No.norm.ok(e0, i, u, fs, t, o, x, env, r, n, h, St.tab.of(u, fs, t, o, x, env, r, n, h), v, g, ke, c, f)
    case True{}:
      Ac.use.ok(e0, Dr.St{u, fs, t, o}, i, a => Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))}, x, env, r, n, h, (v, g), a => q => Lo.place.use(e0, a, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))}, x, env), ke, q, w => p => d => tt => ((%Lo.ran.norm(a, env, w, p, tt) : R.Ran.is(_, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))); No.norm.ran(Fl.Val.norm(w), env, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), v, V.val.norm(R.Cx.env(x), w, v, d), _ => f(closure.view(Dr.Ent.node(e0), x, env, r, v, En.ent.known(e0, x, i, env, r, v, ke), c)), y => ny => Ki.sig.use(R.Ctor, c2 => {R.K.view(v) == Some{c2} : Maybe<&2, R.Ctor>}, R.Right(Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), x, Fl.Val.snoc(env, y)), Rf.norm.view(y, R.Cx.env(x), v, ny), c2 => e => Ki.none.some(R.Ctor, R.Right(Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), x, Fl.Val.snoc(env, y)), c2, Equal.trans(Maybe<&2, R.Ctor>, None{}, R.K.view(v), Some{c2}, Equal.sym(Maybe<&2, R.Ctor>, R.K.view(v), None{}, closure.view(Dr.Ent.node(e0), x, env, r, v, En.ent.known(e0, x, i, env, r, v, ke), c)), e))))), Ru.ever.none(x))))
