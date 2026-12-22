# Calls: the list of the arguments
# ================================
#
# What Dr.Args.take says of the list p of the arguments, which stands for xs, when the
# def takes the arguments ds at once.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/nodes.bend as N
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./code_sym.bend as Sy
import ./call_few.bend as F

# Lists of arguments
# ------------------

# the values vs as arguments, dead or not (ds)
def zip(ds: List<&2, Bool>, vs: Cd.Val) -> Cd.Val:
  match ds vs:
    case Con{d, rest} Cd.Val.con{x, ys}:
      N.ar(d, x, zip(rest, ys))
    case _ _:
      Cd.Val.nil{}

# there is a value in vs for each of ds
def Same(ds: List<&2, Bool>, vs: Cd.Val) -> Data:
  match ds vs:
    case Nil{} Cd.Val.nil{}:
      Unit
    case Con{_, rest} Cd.Val.con{_, ys}:
      Same(rest, ys)
    case _ _:
      Empty

# a list that ends with nil
def proper(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      True{}
    case Cd.Val.con{_, b}:
      proper(b)
    case _:
      False{}

# the list ys, then the argument v
def Snoc(-ys: Cd.Val, +d: Bool, -v: Cd.Val, -xs: Cd.Val) -> Data:
  {xs == Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})) : Cd.Val}

# ds has more than the 1 + m arguments xs: d0, those of pr, then e
def More(-ds: List<&2, Bool>, -m: Nat, -xs: Cd.Val, -d0: Bool, -pr: List<&2, Bool>, -e: Bool, -es: List<&2, Bool>) -> Data:
  R.P3({ds == Con{d0, F.app(pr, Con{e, es})} : List<&2, Bool>}, {F.len(pr) == m : Nat}, F.Fits(Con{d0, pr}, xs))

def Took(f: Dr.Take, -ds: List<&2, Bool>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -xs: Cd.Val) -> Data:
  match f:
    case Dr.Take.all{ss}:
      Sigma<&2, &2, Cd.Val, vs => R.P3(R.Is(D.Syms.den(kd, r, ss), vs), {xs == zip(ds, vs) : Cd.Val}, Same(ds, vs))>
    case Dr.Take.some{m, p, d, x}:
      Sigma<&2, &2, Cd.Val, ys => Sigma<&2, &2, Cd.Val, v => R.P5(R.Is(D.Sym.den(kd, r, p), ys), R.Is(D.Sym.den(kd, r, x), v), Snoc(ys, d, v, xs), R.True(proper(ys)),
        Sigma<&2, &2, Bool, d0 => Sigma<&2, &2, List<&2, Bool>, pr => Sigma<&2, &2, Bool, e => Sigma<&2, &2, List<&2, Bool>, es => More(ds, m, xs, d0, pr, e, es)>>>>)>>
    case Dr.Take.end{}:
      R.P2({xs == Cd.Val.nil{} : Cd.Val}, Sigma<&2, &2, Bool, e => Sigma<&2, &2, List<&2, Bool>, es => {ds == Con{e, es} : List<&2, Bool>}>>)
    case Dr.Take.no{}:
      Unit

# One argument more
# -----------------

def con.ok(f: Dr.Take, +d: Bool, +x: Dr.Sym, +ds: List<&2, Bool>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +v: Cd.Val, +zs: Cd.Val, +dx: R.Is(D.Sym.den(kd, r, x), v), h: Took(f, ds, kd, r, zs)) ->
  Took(Dr.Take.con(d, x, f), Con{d, ds}, kd, r, N.ar(d, v, zs)):
  match f:
    case Dr.Take.all{+ss}:
      (+vs, p) = h
      (a, q) = p
      (e, s) = q
      (Cd.Val.con{v, vs}, (Sy.con.mk(D.Sym.den(kd, r, x), D.Syms.den(kd, r, ss), v, vs, dx, a), (Equal.cong(Cd.Val, Cd.Val, z => N.ar(d, v, z), zs, zip(ds, vs), e), s)))
    case Dr.Take.some{+m, +p2, +e0, +y}:
      (+ys, p) = h
      (+w, q) = p
      (a, q2) = q
      (b, q3) = q2
      (c, q34) = q3
      (o, q4) = q34
      (+d0, q5) = q4
      (+pr, q6) = q5
      (+e, q7) = q6
      (+es, q8) = q7
      (g, q9) = q8
      (l, k) = q9
      (N.ar(d, v, ys), (w, (Sy.con.mk(Some{N.fl(d)}, D.Sym.den(kd, r, Dr.Sym.con{x, p2}), N.fl(d), Cd.Val.con{v, ys}, {==}, Sy.con.mk(D.Sym.den(kd, r, x), D.Sym.den(kd, r, p2), v, ys, dx, a)), (b,
        (Equal.cong(Cd.Val, Cd.Val, z => N.ar(d, v, z), zs, Cd.Val.append(ys, N.ar(e0, w, Cd.Val.nil{})), c),
          (o, (d, (Con{d0, pr}, (e, (es, (Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{d, z}, ds, Con{d0, F.app(pr, Con{e, es})}, g), (Equal.cong(Nat, Nat, z => 1n+z, F.len(pr), m, l), (v, (zs, ({==}, k)))))))))))))))
    case Dr.Take.end{}:
      (+e, p) = h
      (+b, q) = p
      (+es, g) = q
      (Cd.Val.nil{}, (v, ({==}, (dx, (Equal.cong(Cd.Val, Cd.Val, z => N.ar(d, v, z), zs, Cd.Val.nil{}, e),
        ({==}, (d, (Nil{}, (b, (es, (Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{d, z}, ds, Con{b, es}, g), ({==}, (v, (zs, ({==}, e)))))))))))))))
    case Dr.Take.no{}:
      Unit{}

def if.ok(ok: Bool, +q: List<&2, Word(8n)>, +d: Bool, +x: Dr.Sym, +p2: Dr.Sym, +ds: List<&2, Bool>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +v: Cd.Val, +zs: Cd.Val, +dx: R.Is(D.Sym.den(kd, r, x), v),
  e: {Sd.Name.is_eq(q, Cd.Name.quan(d)) == ok : Bool}, h: Took(Dr.Args.take(ds, p2), ds, kd, r, zs)) ->
  Took(Dr.Take.if(ok, d, x, u => Dr.Args.take(ds, p2)), Con{d, ds}, kd, r, Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, zs}}):
  match ok:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, q, Cd.Name.quan(d), Np.name.eq(q, Cd.Name.quan(d), e)) : Took(Dr.Take.con(d, x, Dr.Args.take(ds, p2)), Con{d, ds}, kd, r, Cd.Val.con{Cd.Val.lab{_}, Cd.Val.con{v, zs}})
      con.ok(Dr.Args.take(ds, p2), d, x, ds, kd, r, v, zs, dx, h)
    case False{}:
      Unit{}

# All arguments
# -------------

# LEMMA: what the cut of the arguments says is so
def take.ok(ds: List<&2, Bool>, p: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, h: R.Is(D.Sym.den(kd, r, p), xs)) -> Took(Dr.Args.take(ds, p), ds, kd, r, xs):
  match ds p:
    case Nil{} Dr.Sym.imm{Fl.Val.nil{}}:
      Sy.is.use(Cd.Val.nil{}, z => Took(Dr.Take.all{Nil{}}, Nil{}, kd, r, z), xs, h, (Cd.Val.nil{}, ({==}, ({==}, Unit{}))))
    case Con{+d, +rest} Dr.Sym.imm{Fl.Val.nil{}}:
      Sy.is.use(Cd.Val.nil{}, z => Took(Dr.Take.end{}, Con{d, rest}, kd, r, z), xs, h, ({==}, (d, (rest, {==}))))
    case Con{+d, +rest} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{+q}}, Dr.Sym.con{+x, +p2}}:
      Sy.con.use(Some{Cd.Val.lab{q}}, D.Sym.den(kd, r, Dr.Sym.con{x, p2}), z => Took(Dr.Take.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), d, x, u => Dr.Args.take(rest, p2)), Con{d, rest}, kd, r, z), xs, h,
        y => zs => a => b => Sy.is.use(Cd.Val.lab{q}, w => Took(Dr.Take.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), d, x, u => Dr.Args.take(rest, p2)), Con{d, rest}, kd, r, Cd.Val.con{w, zs}), y, a,
          Sy.con.use(D.Sym.den(kd, r, x), D.Sym.den(kd, r, p2), w => Took(Dr.Take.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), d, x, u => Dr.Args.take(rest, p2)), Con{d, rest}, kd, r, Cd.Val.con{Cd.Val.lab{q}, w}), zs, b,
            v => us => c => g => if.ok(Sd.Name.is_eq(q, Cd.Name.quan(d)), q, d, x, p2, rest, kd, r, v, us, c, {==}, take.ok(rest, p2, kd, r, us, g)))))
    case Nil{} Dr.Sym.nam{_}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.lab{_}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.rfl{}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.opq{}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.nat{_}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.u32{_}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.odd{_}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Nil{} Dr.Sym.imm{Fl.Val.con{_, _}}:
      Unit{}
    case Con{_, _} Dr.Sym.nam{_}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.lab{_}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.rfl{}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.opq{}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.nat{_}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.u32{_}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.odd{_}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Con{_, _} Dr.Sym.imm{Fl.Val.con{_, _}}:
      Unit{}
    case Nil{} Dr.Sym.con{_, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.nam{_}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.con{_, _}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.rfl{}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.opq{}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.tup{_, _, _}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.ctor{_, _}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.nat{_}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.u32{_}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.word{_, _}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.odd{_}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.fun{_, _}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.exp{_, _}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.nil{}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.con{_, _}}, _}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{_}}, Dr.Sym.nam{_}}:
      Unit{}
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{_}}, Dr.Sym.imm{_}}:
      Unit{}

# The flag that comes next
# ------------------------

def get.app(pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>) -> {List.get(&2, Bool, F.app(pr, Con{e, es}), F.len(pr)) == Some{e} : Maybe<&2, Bool>}:
  match pr:
    case Nil{}:
      {==}
    case Con{_, rest}:
      get.app(rest, e, es)

# the flag that Drive takes from ds is e
def next.flag(-ds: List<&2, Bool>, -m: Nat, +d0: Bool, +pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, g: {ds == Con{d0, F.app(pr, Con{e, es})} : List<&2, Bool>}, l: {F.len(pr) == m : Nat}) ->
  {Maybe.default(&2, Bool, List.get(&2, Bool, ds, 1n+m), False{}) == e : Bool}:
  %Equal.sym(List<&2, Bool>, ds, Con{d0, F.app(pr, Con{e, es})}, g) : {Maybe.default(&2, Bool, List.get(&2, Bool, _, 1n+m), False{}) == e : Bool}
  %l : {Maybe.default(&2, Bool, List.get(&2, Bool, F.app(pr, Con{e, es}), _), False{}) == e : Bool}
  %Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, F.app(pr, Con{e, es}), F.len(pr)), Some{e}, get.app(pr, e, es)) : {Maybe.default(&2, Bool, _, False{}) == e : Bool}
  {==}
