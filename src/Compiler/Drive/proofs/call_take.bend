# Calls: the list of the arguments
# ================================
#
# What Dr.Args.take says of the list p of the arguments, which stands for xs, when the
# def takes the arguments ds at once.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/nodes.bend as N
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./code_sym.bend as Sy
import ./call_few.bend as F
import ../../../Shared/proofs/split.bend as By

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

def Took(f: Dr.Take, -ds: List<&2, Bool>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -xs: Cd.Val) -> Data:
  match f:
    case Dr.Take.all{ss}:
      Sigma<&2, &2, Cd.Val, vs => R.P3(R.Is(D.Syms.den(kd, r, ss), vs), {xs == zip(ds, vs) : Cd.Val}, Same(ds, vs))>
    case Dr.Take.some{m, p, d, x}:
      Sigma<&2, &2, Cd.Val, ys => Sigma<&2, &2, Cd.Val, v => R.P5(R.Is(D.Sym.den(kd, r, p), ys), R.Is(D.Sym.den(kd, r, x), v), Snoc(ys, d, v, xs), R.True(proper(ys)),
        Sigma<&2, &2, Bool, d0 => Sigma<&2, &2, List<&2, Bool>, pr => Sigma<&2, &2, Bool, e => Sigma<&2, &2, List<&2, Bool>, es => R.P3({ds == Con{d0, F.app(pr, Con{e, es})} : List<&2, Bool>}, {F.len(pr) == m : Nat}, F.Fits(Con{d0, pr}, xs))>>>>)>>
    case Dr.Take.end{}:
      R.P2({xs == Cd.Val.nil{} : Cd.Val}, Sigma<&2, &2, Bool, e => Sigma<&2, &2, List<&2, Bool>, es => {ds == Con{e, es} : List<&2, Bool>}>>)
    case Dr.Take.no{}:
      Unit

# All arguments
# -------------

# LEMMA: what the cut of the arguments says is so
def take.ok(ds: List<&2, Bool>, p: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, h: R.Is(D.Sym.den(kd, r, p), xs)) -> Took(Dr.Args.take(ds, p), ds, kd, r, xs):
  match ds p:
    case Nil{} Dr.Sym.imm{Fl.Val.nil{}}:
      Sy.is.use(Cd.Val.nil{}, z => Took(Dr.Take.all{ds}, ds, kd, r, z), xs, h, (Cd.Val.nil{}, ({==}, ({==}, Unit{}))))
    case Con{+d, +rest} Dr.Sym.imm{Fl.Val.nil{}}:
      Sy.is.use(Cd.Val.nil{}, z => Took(Dr.Take.end{}, ds, kd, r, z), xs, h, ({==}, (d, (rest, {==}))))
    case Con{+d, +rest} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{+q}}, Dr.Sym.con{+x, +p2}}:
      Sy.con.use(Some{Cd.Val.lab{q}}, D.Sym.den(kd, r, Dr.Sym.con{x, p2}), z => Took(Dr.Take.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), d, x, u => Dr.Args.take(rest, p2)), ds, kd, r, z), xs, h,
        y => zs => a => b => Sy.is.use(Cd.Val.lab{q}, w => Took(Dr.Take.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), d, x, u => Dr.Args.take(rest, p2)), ds, kd, r, Cd.Val.con{w, zs}), y, a,
          Sy.con.use(D.Sym.den(kd, r, x), D.Sym.den(kd, r, p2), w => Took(Dr.Take.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), d, x, u => Dr.Args.take(rest, p2)), ds, kd, r, Cd.Val.con{Cd.Val.lab{q}, w}), zs, b,
            +v => +us => +c => g => By.bool.of(Sd.Name.is_eq(q, Cd.Name.quan(d)), ok => Took(Dr.Take.if(ok, d, x, u2 => Dr.Args.take(rest, p2)), Con{d, rest}, kd, r, Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, us}}), e => (%Equal.sym(List<&2, Word(8n)>, q, Cd.Name.quan(d), Np.name.eq(q, Cd.Name.quan(d), e)) : Took(Dr.Take.con(d, x, Dr.Args.take(rest, p2)), Con{d, rest}, kd, r, Cd.Val.con{Cd.Val.lab{_}, Cd.Val.con{v, us}}); {\{Dr.Take.all: +ss => \{Tuple: +vs => \{Tuple: a2 => \{Tuple: e2 => s => (Cd.Val.con{v, vs}, (Sy.con.mk(D.Sym.den(kd, r, x), D.Syms.den(kd, r, ss), v, vs, c, a2), (Equal.cong(Cd.Val, Cd.Val, z2 => N.ar(d, v, z2), us, zip(rest, vs), e2), s))); \{}}; \{}}; \{}}; \{Dr.Take.some: +m => +p22 => +e0 => _ => \{Tuple: +ys => \{Tuple: +w2 => \{Tuple: a2 => \{Tuple: b2 => \{Tuple: c2 => \{Tuple: o => \{Tuple: +d0 => \{Tuple: +pr => \{Tuple: +e2 => \{Tuple: +es => \{Tuple: g2 => \{Tuple: l => k => (N.ar(d, v, ys), (w2, (Sy.con.mk(Some{N.fl(d)}, D.Sym.den(kd, r, Dr.Sym.con{x, p22}), N.fl(d), Cd.Val.con{v, ys}, {==}, Sy.con.mk(D.Sym.den(kd, r, x), D.Sym.den(kd, r, p22), v, ys, c, a2)), (b2, (Equal.cong(Cd.Val, Cd.Val, z2 => N.ar(d, v, z2), us, Cd.Val.append(ys, N.ar(e0, w2, Cd.Val.nil{})), c2), (o, (d, (Con{d0, pr}, (e2, (es, (Equal.cong(List<&2, Bool>, List<&2, Bool>, z2 => Con{d, z2}, rest, Con{d0, F.app(pr, Con{e2, es})}, g2), (Equal.cong(Nat, Nat, z2 => 1n+z2, F.len(pr), m, l), (v, (us, ({==}, k))))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Dr.Take.end: \{Tuple: +e2 => \{Tuple: +b2 => \{Tuple: +es => g2 => (Cd.Val.nil{}, (v, ({==}, (c, (Equal.cong(Cd.Val, Cd.Val, z2 => N.ar(d, v, z2), us, Cd.Val.nil{}, e2), ({==}, (d, (Nil{}, (b2, (es, (Equal.cong(List<&2, Bool>, List<&2, Bool>, z2 => Con{d, z2}, rest, Con{b2, es}, g2), ({==}, (v, (us, ({==}, e2))))))))))))))); \{}}; \{}}; \{}}; \{Dr.Take.no: h2 => Unit{}; \{}}}}} : @f2: Dr.Take -> @h2: Took(f2, rest, kd, r, us) -> Took(Dr.Take.con(d, x, f2), Con{d, rest}, kd, r, N.ar(d, v, us))}(Dr.Args.take(rest, p2), take.ok(rest, p2, kd, r, us, g))), e => Unit{}))))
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
