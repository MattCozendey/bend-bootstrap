# Calls: values that are no function
# ==================================
#
# K is stuck when it calls such a value. What a name's entry says of its value tells
# whether it can be a function.

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./val_spec.bend as V
import ./val_num.bend as Vn
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./code_data.bend as Da
import ./code_rfl.bend as Rf

def is_fun(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.fun{_, _, _}:
      True{}
    case Cd.Val.pap{_, _, _}:
      True{}
    case _:
      False{}

def No(-v: Cd.Val) -> Data:
  {is_fun(v) == False{} : Bool}

# K is stuck
def no.stuck(u: Cd.Val, -kd: List<&2, Cd.Def>, -d: Bool, -v: Cd.Val, -gs: List<&2, Cd.Frame>, h: No(u)) -> {Cd.Step.app(kd, d, u, v, gs) == Cd.Step.stuck{} : Cd.Step}:
  match u:
    case Cd.Val.fun{+e, +c, +us}:
      K.ft({Cd.Step.app(kd, d, Cd.Val.fun{e, c, us}, v, gs) == Cd.Step.stuck{} : Cd.Step}, h)
    case Cd.Val.pap{+k, +e, +us}:
      K.ft({Cd.Step.app(kd, d, Cd.Val.pap{k, e, us}, v, gs) == Cd.Step.stuck{} : Cd.Step}, h)
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# Values of a kind
# ----------------

def data.no(v: Cd.Val, h: R.True(Cd.Val.is_data(v))) -> No(v):
  match v:
    case Cd.Val.fun{+e, +c, +us}:
      K.ff(No(Cd.Val.fun{e, c, us}), h)
    case Cd.Val.pap{+k, +e, +us}:
      K.ff(No(Cd.Val.pap{k, e, us}), h)
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def view.no(v: Cd.Val, -c: R.Ctor, h: {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}) -> No(v):
  match v:
    case Cd.Val.fun{+e, +f, +us}:
      Ki.none.some(R.Ctor, No(Cd.Val.fun{e, f, us}), c, h)
    case Cd.Val.pap{+k, +e, +us}:
      Ki.none.some(R.Ctor, No(Cd.Val.pap{k, e, us}), c, h)
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def ctor.no(v: Cd.Val, h: R.True(R.K.is_ctor(v))) -> No(v):
  match v:
    case Cd.Val.fun{+e, +c, +us}:
      K.ff(No(Cd.Val.fun{e, c, us}), h)
    case Cd.Val.pap{+k, +e, +us}:
      K.ff(No(Cd.Val.pap{k, e, us}), h)
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def fields.no(-n: Nat, v: Cd.Val, -xs: Cd.Val, h: R.Is(Cd.Val.fields(1n+n, v), xs)) -> No(v):
  match v:
    case Cd.Val.fun{+e, +c, +us}:
      Sy.no.use(No(Cd.Val.fun{e, c, us}), xs, h)
    case Cd.Val.pap{+k, +e, +us}:
      Sy.no.use(No(Cd.Val.pap{k, e, us}), xs, h)
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def row.no(xs: Cd.Val) -> No(D.K.row(xs)):
  match xs:
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def num.no(+z: Nt.Number) -> No(D.K.num(z)):
  data.no(D.K.num(z), V.num.data(z))

# a constant that is no function
def Imm.is_fun(w: Fl.Val) -> Bool:
  match w:
    case Fl.Val.fun{_, _}:
      True{}
    case _:
      False{}

def thunk.no(u: Nat, -v: Cd.Val, h: R.Is(D.Thunk.den(u), v)) -> No(v):
  match u:
    case 0n:
      Sy.no.use(No(v), v, h)
    case 1n:
      Sy.no.use(No(v), v, h)
    case 2n:
      Sy.no.use(No(v), v, h)
    case 3n:
      Sy.no.use(No(v), v, h)
    case 4n:
      Sy.no.use(No(v), v, h)
    case 5n:
      Sy.no.use(No(v), v, h)
    case 6n:
      Sy.no.use(No(v), v, h)
    case 7n:
      Sy.is.use(Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, z => No(z), v, h, {==})
    case 8n+_:
      Sy.no.use(No(v), v, h)

def imm.no(w: Fl.Val, -kd: List<&2, Cd.Def>, -v: Cd.Val, h: R.Is(D.Imm.den(kd, w), v), e: {Imm.is_fun(w) == False{} : Bool}) -> No(v):
  match w:
    case Fl.Val.lab{+j}:
      Sy.is.use(Cd.Val.lab{j}, z => No(z), v, h, {==})
    case Fl.Val.rfl{}:
      Sy.is.use(Cd.Val.rfl{}, z => No(z), v, h, {==})
    case Fl.Val.opq{}:
      Sy.is.use(Cd.Val.opq{}, z => No(z), v, h, {==})
    case Fl.Val.nil{}:
      Sy.is.use(Cd.Val.nil{}, z => No(z), v, h, {==})
    case Fl.Val.ctor{+j, Fl.Val.nil{}}:
      Sy.is.use(D.K.ctor(j, Cd.Val.nil{}), z => No(z), v, h, {==})
    case Fl.Val.nat{+n}:
      Sy.is.use(D.K.nat(n), z => No(z), v, h, num.no(Nt.Number.nat{n}))
    case Fl.Val.u32{+u}:
      Sy.is.use(D.K.u32(u), z => No(z), v, h, num.no(Nt.Number.u32{u}))
    case Fl.Val.word{+n, +u}:
      Sy.is.use(D.K.word(n, u), z => No(z), v, h, num.no(Nt.Number.word{n, u}))
    case Fl.Val.exp{Nt.Fn.rt{u}, Fl.Val.nil{}}:
      thunk.no(u, v, h)
    case Fl.Val.fun{_, _}:
      K.ft(No(v), e)
    case Fl.Val.tup{_, _, _}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.odd{_}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.con{_, _}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.def{_, _, _}, _}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.lab{_}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.rfl{}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.opq{}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.tup{_, _, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.ctor{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.nat{_}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.u32{_}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.word{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.odd{_}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.fun{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.exp{_, _}}:
      Sy.no.use(No(v), v, h)
    case Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.con{_, _}}:
      Sy.no.use(No(v), v, h)

# Names
# -----

# a node of a value that can be a function
def Node.is_loose(nd: Dr.Node) -> Bool:
  match nd:
    case Dr.Node.any{}:
      True{}
    case Dr.Node.part{_, _, _}:
      True{}
    case Dr.Node.rest{_, _}:
      True{}
    case Dr.Node.fun{_, _, _}:
      True{}
    case Dr.Node.pap{_, _, _}:
      True{}
    case _:
      False{}

def node.no(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, c: {Node.is_loose(nd) == False{} : Bool}, h: R.Known(nd, R.Cx.env(x), env, r, v)) -> No(v):
  match nd:
    case Dr.Node.any{}:
      K.ft(No(v), c)
    case Dr.Node.part{_, _, _}:
      K.ft(No(v), c)
    case Dr.Node.rest{_, _}:
      K.ft(No(v), c)
    case Dr.Node.fun{_, _, _}:
      K.ft(No(v), c)
    case Dr.Node.pap{_, _, _}:
      K.ft(No(v), c)
    case Dr.Node.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => No(z), v, h, y => z => i => j => t => {==})
    case Dr.Node.row{Con{+a, +as}}:
      Da.row.use(D.Syms.den(R.Cx.defs(x), r, Con{a, as}), z => No(z), v, h, ys => i => row.no(ys))
    case Dr.Node.row{Nil{}}:
      Sy.no.use(No(v), v, h)
    case Dr.Node.ctor{+k, +as}:
      Vk.ctor.use(k, D.Syms.den(R.Cx.defs(x), r, as), z => No(z), v, h, ys => i => t => {==})
    case Dr.Node.norm{Fl.Atom.loc{+j}}:
      Ki.sig.use(Fl.Val, y => R.P2({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{y} : Maybe<&2, Fl.Val>}, R.Norm(y, R.Cx.env(x), v)), No(v), h,
        y => p => Ki.p2.use({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{y} : Maybe<&2, Fl.Val>}, R.Norm(y, R.Cx.env(x), v), No(v), p,
          _ => q => Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, No(v), Rf.norm.view(y, R.Cx.env(x), v, q), c => e => view.no(v, c, e))))
    case Dr.Node.norm{Fl.Atom.imm{_}}:
      Empty.absurd(No(v), h)
    case Dr.Node.view{+k, +as}:
      Ki.sig.use(Cd.Val, xs => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, as), xs), R.View(v, k, List.length(&2, Dr.Sym, as), xs)), No(v), h,
        xs => p => Ki.p2.use(R.Is(D.Syms.den(R.Cx.defs(x), r, as), xs), R.View(v, k, List.length(&2, Dr.Sym, as), xs), No(v), p,
          _ => q => Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, No(v), Rf.view.of(v, k, List.length(&2, Dr.Sym, as), xs, q), c => e => view.no(v, c, e))))
    case Dr.Node.two{+l, +a, +b}:
      (+q, p) = h
      (+y, p2) = p
      (+z, p3) = p2
      (e, _) = p3
      %Equal.sym(Cd.Val, v, Cd.Val.tup{q, y, z}, e) : No(_)
      {==}
    case Dr.Node.exp{+f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, z => No(z), v, h, ys => p => {==})
    case Dr.Node.tail{+s, +n, Con{+a, +as}}:
      (_, q) = h
      (+xs, q2) = q
      (_, f) = q2
      fields.no(List.length(&2, Dr.Sym, as), v, xs, f)
    case Dr.Node.tail{+s, +n, Nil{}}:
      Empty.absurd(No(v), h)
    case Dr.Node.open{_}:
      Empty.absurd(No(v), h)
    case Dr.Node.prim{+p, +a, +b}:
      (_, q) = h
      (_, q2) = q
      (+z, q3) = q2
      (_, q4) = q3
      (_, q5) = q4
      (_, e) = q5
      %Equal.sym(Cd.Val, v, D.K.num(z), e) : No(_)
      num.no(z)
    case Dr.Node.pick{+o, +a, +b, +s, +t}:
      (_, q) = h
      (_, q2) = q
      (_, q3) = q2
      (_, q4) = q3
      (_, q5) = q4
      (_, q6) = q5
      (_, q7) = q6
      (k, _) = q7
      ctor.no(v, k)

# a sort of a value that can be a function
def Sort.is_loose(so: Dr.Sort) -> Bool:
  match so:
    case Dr.Sort.any{}:
      True{}
    case Dr.Sort.free{}:
      True{}
    case _:
      False{}

def sort.no(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, +v: Cd.Val, c: {Sort.is_loose(so) == False{} : Bool}, h: R.Sorted(so, at, x, i, env, v)) -> No(v):
  match so:
    case Dr.Sort.any{}:
      K.ft(No(v), c)
    case Dr.Sort.free{}:
      K.ft(No(v), c)
    case Dr.Sort.data{}:
      data.no(v, h)
    case Dr.Sort.num{_}:
      (+z, p) = h
      (e, _) = p
      %Equal.sym(Cd.Val, v, D.K.num(z), e) : No(_)
      num.no(z)
