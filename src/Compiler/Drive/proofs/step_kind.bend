# Drive: which value of K a value of Flow can be
# ==============================================
#
# A function stands for a function, a thunk for a thunk, and so on. So where Flow has no rule
# for a value, K has none for its value.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_names.bend as N
import ./tab_syms.bend as S

type Form is Data:
  Form.lab{}
  Form.rfl{}
  Form.opq{}
  Form.pair{}
  Form.fun{}
  Form.exp{}
  Form.nil{}
  Form.con{}

def form(v: Cd.Val) -> Form:
  match v:
    case Cd.Val.lab{_}:
      Form.lab{}
    case Cd.Val.rfl{}:
      Form.rfl{}
    case Cd.Val.opq{}:
      Form.opq{}
    case Cd.Val.tup{_, _, _}:
      Form.pair{}
    case Cd.Val.fun{_, _, _}:
      Form.fun{}
    case Cd.Val.pap{_, _, _}:
      Form.fun{}
    case Cd.Val.exp{_, _}:
      Form.exp{}
    case Cd.Val.nil{}:
      Form.nil{}
    case Cd.Val.con{_, _}:
      Form.con{}

# a constructor and a number are pairs. No value of K is what Code.norm gives for a pair that
# is none
def flow.form(v: Fl.Val) -> Form:
  match v:
    case Fl.Val.lab{_}:
      Form.lab{}
    case Fl.Val.rfl{}:
      Form.rfl{}
    case Fl.Val.opq{}:
      Form.opq{}
    case Fl.Val.fun{_, _}:
      Form.fun{}
    case Fl.Val.exp{_, _}:
      Form.exp{}
    case Fl.Val.nil{}:
      Form.nil{}
    case Fl.Val.con{_, _}:
      Form.con{}
    case _:
      Form.pair{}

def Of(-u: Cd.Val, -k: Form) -> Data:
  {form(u) == k : Form}

def nat.kind(n: Nat) -> Of(D.K.nat(n), Form.pair{}):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.kind(n: Nat, w: Word(n)) -> Of(D.K.word(n, w), Form.pair{}):
  match n w:
    case 0n _:
      {==}
    case 1n+_ WCon{_, _}:
      {==}

def u32.kind(x: U32) -> Of(D.K.u32(x), Form.pair{}):
  match x:
    case U32{_}:
      {==}

def fun.body(b: Dr.Body, +kd: List<&2, Cd.Def>, +r: D.Rho(), -d: Bool, -u: Cd.Val, h: R.Is(D.Fun.den.body(b, kd, r, d), u)) -> Of(u, Form.fun{}):
  match b:
    case Dr.Body.fun{f, vs}:
      S.map.use(D.Syms.den(kd, r, vs), z => Cd.Val.fun{d, f, z}, z => Of(z, Form.fun{}), u, h, xs => i => {==})
    case Dr.Body.pap{k, e, p}:
      S.map.use(D.Sym.den(kd, r, p), z => Cd.Val.pap{k, e, z}, z => Of(z, Form.fun{}), u, h, xs => i => {==})
    case Dr.Body.args{k, p}:
      K.no(Of(u, Form.fun{}), u, h)
    case Dr.Body.frs{fs}:
      K.no(Of(u, Form.fun{}), u, h)
    case Dr.Body.go{c, e, fs, n}:
      K.no(Of(u, Form.fun{}), u, h)

def exp.body(b: Dr.Body, +kd: List<&2, Cd.Def>, +r: D.Rho(), -u: Cd.Val, h: R.Is(D.Exp.den.body(b, kd, r), u)) -> Of(u, Form.exp{}):
  match b:
    case Dr.Body.go{f, vs, Nil{}, _}:
      S.map.use(D.Syms.den(kd, r, vs), z => Cd.Val.exp{f, z}, z => Of(z, Form.exp{}), u, h, xs => i => {==})
    case Dr.Body.go{f, vs, Con{_, _}, _}:
      K.no(Of(u, Form.exp{}), u, h)
    case Dr.Body.fun{f, vs}:
      K.no(Of(u, Form.exp{}), u, h)
    case Dr.Body.pap{k, e, p}:
      K.no(Of(u, Form.exp{}), u, h)
    case Dr.Body.args{k, p}:
      K.no(Of(u, Form.exp{}), u, h)
    case Dr.Body.frs{fs}:
      K.no(Of(u, Form.exp{}), u, h)

def fun.kind(t: Maybe<&2, Dr.Tpl>, m: Maybe<&2, Cd.Val>, +kd: List<&2, Cd.Def>, +l: D.Fit, +vs: Fl.Val, -u: Cd.Val, h: R.Is(D.Fun.den(t, kd, l, vs, m), u)) -> Of(u, Form.fun{}):
  match t m:
    case Some{Dr.Tpl{Fl.Way.fun{+d}, +b, +t2, _}} Some{+ys}:
      Vk.when.use(Bool.and(D.Vals.fit(l, ys), Bool.and(D.Body.takes(b, d), D.Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs}))), z => D.Holds.den(D.Fun.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), d), ys), Of(u, Form.fun{}), u, h,
        c => e => Vk.holds.use(D.Fun.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), d), ys, Of(u, Form.fun{}), u, e, i => j => fun.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), d, u, i)))
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} None{}:
      K.no(Of(u, Form.fun{}), u, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} _:
      K.no(Of(u, Form.fun{}), u, h)
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} _:
      K.no(Of(u, Form.fun{}), u, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} _:
      K.no(Of(u, Form.fun{}), u, h)
    case None{} _:
      K.no(Of(u, Form.fun{}), u, h)

def exp.kind(t: Maybe<&2, Dr.Tpl>, m: Maybe<&2, Cd.Val>, +kd: List<&2, Cd.Def>, +l: D.Fit, +vs: Fl.Val, -u: Cd.Val, h: R.Is(D.Exp.den(t, kd, l, vs, m), u)) -> Of(u, Form.exp{}):
  match t m:
    case Some{Dr.Tpl{Fl.Way.exp{}, +b, +t2, _}} Some{+ys}:
      Vk.when.use(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, t2, vs)), z => D.Holds.den(D.Exp.den.body(b, kd, D.Tab.eval(kd, t2, D.Rho.of(ys))), ys), Of(u, Form.exp{}), u, h,
        c => e => Vk.holds.use(D.Exp.den.body(b, kd, D.Tab.eval(kd, t2, D.Rho.of(ys))), ys, Of(u, Form.exp{}), u, e, i => j => exp.body(b, kd, D.Tab.eval(kd, t2, D.Rho.of(ys)), u, i)))
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} None{}:
      K.no(Of(u, Form.exp{}), u, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} _:
      K.no(Of(u, Form.exp{}), u, h)
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} _:
      K.no(Of(u, Form.exp{}), u, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} _:
      K.no(Of(u, Form.exp{}), u, h)
    case None{} _:
      K.no(Of(u, Form.exp{}), u, h)

# the value u of K that v stands for is of the same kind
def kind(v: Fl.Val, +E: D.Env, +u: Cd.Val, d: R.Is(D.Val.den(E, v), u)) -> Of(u, flow.form(v)):
  match v:
    case Fl.Val.lab{k}:
      Vk.is.use(Cd.Val.lab{k}, z => Of(z, Form.lab{}), u, d, {==})
    case Fl.Val.rfl{}:
      Vk.is.use(Cd.Val.rfl{}, z => Of(z, Form.rfl{}), u, d, {==})
    case Fl.Val.opq{}:
      Vk.is.use(Cd.Val.opq{}, z => Of(z, Form.opq{}), u, d, {==})
    case Fl.Val.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => Of(z, Form.pair{}), u, d, y => z => i => j => t => {==})
    case Fl.Val.ctor{+k, +vs}:
      Vk.ctor.use(k, D.Val.den(E, vs), z => Of(z, Form.pair{}), u, d, zs => i => t => {==})
    case Fl.Val.nat{+n}:
      Vk.is.use(D.K.nat(n), z => Of(z, Form.pair{}), u, d, nat.kind(n))
    case Fl.Val.u32{+x}:
      Vk.is.use(D.K.u32(x), z => Of(z, Form.pair{}), u, d, u32.kind(x))
    case Fl.Val.word{+n, +w}:
      Vk.is.use(D.K.word(n, w), z => Of(z, Form.pair{}), u, d, word.kind(n, w))
    case Fl.Val.odd{_}:
      K.no(Of(u, Form.pair{}), u, d)
    case Fl.Val.fun{+f, +vs}:
      fun.kind(D.Spec.at(E, f), D.Val.den(E, vs), D.Env.defs(E), D.Fn.gets(E, f), vs, u, d)
    case Fl.Val.exp{+f, +vs}:
      exp.kind(D.Spec.at(E, f), D.Val.den(E, vs), D.Env.defs(E), D.Fn.gets(E, f), vs, u, d)
    case Fl.Val.nil{}:
      Vk.is.use(Cd.Val.nil{}, z => Of(z, Form.nil{}), u, d, {==})
    case Fl.Val.con{+a, +b}:
      N.cons.use(D.Val.den(E, a), D.Val.den(E, b), z => Of(z, Form.con{}), u, d, y => z => i => j => {==})

# Where K has no rule
# -------------------

def is_fun(k: Form) -> Bool:
  match k:
    case Form.fun{}:
      True{}
    case _:
      False{}

def is_exp(k: Form) -> Bool:
  match k:
    case Form.exp{}:
      True{}
    case _:
      False{}

# a call of a value that is no function
def no.app(u: Cd.Val, -k: Form, -kd: List<&2, Cd.Def>, -d: Bool, -v: Cd.Val, -kf: List<&2, Cd.Frame>, h: Of(u, k), e: {is_fun(k) == False{} : Bool}) -> {Cd.Step.app(kd, d, u, v, kf) == Cd.Step.stuck{} : Cd.Step}:
  match u:
    case Cd.Val.fun{+d2, +f, +xs}:
      K.ft({Cd.Step.app(kd, d, Cd.Val.fun{d2, f, xs}, v, kf) == Cd.Step.stuck{} : Cd.Step}, (%Equal.sym(Form, Form.fun{}, k, h) : {is_fun(_) == False{} : Bool}; e))
    case Cd.Val.pap{+j, +d2, +xs}:
      K.ft({Cd.Step.app(kd, d, Cd.Val.pap{j, d2, xs}, v, kf) == Cd.Step.stuck{} : Cd.Step}, (%Equal.sym(Form, Form.fun{}, k, h) : {is_fun(_) == False{} : Bool}; e))
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# a value that is no thunk and no pair is its own value
def no.eval(u: Cd.Val, -k: Form, -kf: List<&2, Cd.Frame>, h: Of(u, k), e: {is_exp(k) == False{} : Bool}, p: {R.K.is_pair(u) == False{} : Bool}) -> {Cd.Step.eval(u, kf) == Cd.Step.ret(u, kf) : Cd.Step}:
  match u:
    case Cd.Val.exp{+f, +xs}:
      K.ft({Cd.Step.eval(Cd.Val.exp{f, xs}, kf) == Cd.Step.ret(Cd.Val.exp{f, xs}, kf) : Cd.Step}, (%Equal.sym(Form, Form.exp{}, k, h) : {is_exp(_) == False{} : Bool}; e))
    case Cd.Val.tup{+q, +a, +b}:
      K.ft({Cd.Step.eval(Cd.Val.tup{q, a, b}, kf) == Cd.Step.ret(Cd.Val.tup{q, a, b}, kf) : Cd.Step}, p)
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
