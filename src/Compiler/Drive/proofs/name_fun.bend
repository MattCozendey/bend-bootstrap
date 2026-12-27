# Drive: a def with its first arguments, as a value
# =================================================
#
# A def with some of its arguments is a function that the def's own blocks have
# (Dr.Def.part), when the optimizer knows that they are its first ones (Dr.Args.prefix).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_nat.bend as W
import ./tab_syms.bend as Sm
import ./tab_made.bend as Md
import ./val_kit.bend as K
import ./val_num.bend as Vn
import ./val_fields.bend as Vf
import ./val_norm.bend as Vm
import ./call_take.bend as Ta
import ./call_goes.bend as Go

# Lists of so many values
# -----------------------

# ys is a list of u values
def Long(u: Nat, ys: Cd.Val) -> Data:
  match u ys:
    case 0n Cd.Val.nil{}:
      Unit
    case 1n+p Cd.Val.con{_, b}:
      Long(p, b)
    case _ _:
      Empty

def nil.long(ys: Cd.Val, lo: Long(0n, ys), -G: Cd.Val -> Type, f: G(Cd.Val.nil{})) -> G(ys):
  match ys:
    case Cd.Val.nil{}:
      f
    case Cd.Val.lab{_}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.rfl{}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.opq{}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.exp{_, _}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.con{_, _}:
      Empty.absurd(G(ys), lo)

def con.long(-p: Nat, ys: Cd.Val, lo: Long(1n+p, ys), -G: Cd.Val -> Type, f: @+y: Cd.Val -> @+b: Cd.Val -> @+l: Long(p, b) -> G(Cd.Val.con{y, b})) -> G(ys):
  match ys:
    case Cd.Val.con{+a, +b}:
      f(a, b, lo)
    case Cd.Val.lab{_}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.rfl{}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.opq{}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.exp{_, _}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(G(ys), lo)
    case Cd.Val.nil{}:
      Empty.absurd(G(ys), lo)

def long.k(u: Nat, +ys: Cd.Val, lo: Long(u, ys)) -> {Vf.Val.length(ys) == u : Nat}:
  match u:
    case 0n:
      nil.long(ys, lo, z => {Vf.Val.length(z) == 0n : Nat}, {==})
    case 1n+(+p):
      con.long(p, ys, lo, z => {Vf.Val.length(z) == 1n+p : Nat}, y => b => l => Equal.cong(Nat, Nat, n => 1n+n, Vf.Val.length(b), p, long.k(p, b, l)))

def long.rho(u: Nat, +ys: Cd.Val, lo: Long(u, ys)) -> {D.Rho.length(D.Rho.of(ys)) == u : Nat}:
  match u:
    case 0n:
      nil.long(ys, lo, z => {D.Rho.length(D.Rho.of(z)) == 0n : Nat}, {==})
    case 1n+(+p):
      con.long(p, ys, lo, z => {D.Rho.length(D.Rho.of(z)) == 1n+p : Nat}, y => b => l => Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.of(b)), p, long.rho(p, b, l)))

# The arguments
# -------------

def zip.con(+d: Bool, +rest: List<&2, Bool>, +p: Nat, +y: Cd.Val, +b: Cd.Val, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +i: Nat, h: R.P2({D.Rho.at(gs, i) == Some{y} : Maybe<&2, Cd.Val>}, {Go.past(gs, 1n+i) == D.Rho.of(b) : D.Rho()}),
  f: @+e: {Go.past(gs, 1n+i) == D.Rho.of(b) : D.Rho()} -> R.Is(D.Sym.den(kd, gs, Dr.Args.zip(rest, Dr.Sym.nams(p, 1n+i))), Ta.zip(rest, b))) -> R.Is(D.Sym.den(kd, gs, Dr.Args.zip(Con{d, rest}, Dr.Sym.nams(1n+p, i))), Ta.zip(Con{d, rest}, Cd.Val.con{y, b})):
  match h:
    case (a, c):
      K.con.mk(Some{Cd.Val.lab{Cd.Name.quan(d)}}, D.Sym.den(kd, gs, Dr.Sym.con{Dr.Sym.nam{i}, Dr.Args.zip(rest, Dr.Sym.nams(p, 1n+i))}), Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{y, Ta.zip(rest, b)}, {==},
        K.con.mk(D.Rho.at(gs, i), D.Sym.den(kd, gs, Dr.Args.zip(rest, Dr.Sym.nams(p, 1n+i))), y, Ta.zip(rest, b), a, f(c)))

# the block makes the list of the arguments from its values, from the name i on
def zip.den(ds: List<&2, Bool>, u: Nat, +ys: Cd.Val, lo: Long(u, ys), +kd: List<&2, Cd.Def>, +gs: D.Rho(), +i: Nat, +e: {Go.past(gs, i) == D.Rho.of(ys) : D.Rho()}) -> R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(u, i))), Ta.zip(ds, ys)):
  match ds u:
    case Nil{} _:
      {==}
    case Con{+d, +rest} 0n:
      nil.long(ys, lo, z => R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, rest}, z)), {==})
    case Con{+d, +rest} 1n+(+p):
      con.long(p, ys, lo, z => @e: {Go.past(gs, i) == D.Rho.of(z) : D.Rho()} -> R.Is(D.Sym.den(kd, gs, Dr.Args.zip(Con{d, rest}, Dr.Sym.nams(1n+p, i))), Ta.zip(Con{d, rest}, z)),
        +y => +b => l => +e2 => zip.con(d, rest, p, y, b, kd, gs, i, Go.past.at(gs, i, Some{y}, D.Rho.of(b), e2), e3 => zip.den(rest, p, b, l, kd, gs, 1n+i, e3)))(e)

# a cell for the value of the words a, then the list z
def cell.le(z: Cd.Val, +a: Nat) -> W.Le(Nat.add(a, W.own(z)), Sp.List.words(z, a, W.own(z))):
  match z:
    case Cd.Val.nil{}:
      W.le.eq(Nat.add(a, 0n), a, W.add.zero(a))
    case Cd.Val.lab{+a0}:
      W.le.more(2n, Nat.add(a, W.own(Cd.Val.lab{a0})))
    case Cd.Val.rfl{}:
      W.le.more(2n, Nat.add(a, W.own(Cd.Val.rfl{})))
    case Cd.Val.opq{}:
      W.le.more(2n, Nat.add(a, W.own(Cd.Val.opq{})))
    case Cd.Val.tup{+a0, +a1, +a2}:
      W.le.more(2n, Nat.add(a, W.own(Cd.Val.tup{a0, a1, a2})))
    case Cd.Val.fun{+a0, +a1, +a2}:
      W.le.more(2n, Nat.add(a, W.own(Cd.Val.fun{a0, a1, a2})))
    case Cd.Val.exp{+a0, +a1}:
      W.le.more(2n, Nat.add(a, W.own(Cd.Val.exp{a0, a1})))
    case Cd.Val.pap{+a0, +a1, +a2}:
      W.le.more(2n, Nat.add(a, W.own(Cd.Val.pap{a0, a1, a2})))
    case Cd.Val.con{+a0, +a1}:
      W.le.more(2n, Nat.add(a, W.own(Cd.Val.con{a0, a1})))

# the list of the arguments has the words of the values, and more
def zip.size(ds: List<&2, Bool>, u: Nat, +ys: Cd.Val, lo: Long(u, ys), -d: Bool, +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}) -> W.Le(D.Held.size(ys), W.own(Ta.zip(ds, ys))):
  match ds u:
    case Nil{} _:
      K.none.some(Bool, W.Le(D.Held.size(ys), W.own(Ta.zip(Nil{}, ys))), d, g)
    case Con{+e, +rest} 0n:
      nil.long(ys, lo, z => W.Le(D.Held.size(z), W.own(Ta.zip(Con{e, rest}, z))), {==})
    case Con{+e, +rest} 1n+(+p):
      con.long(p, ys, lo, z => W.Le(D.Held.size(z), W.own(Ta.zip(Con{e, rest}, z))),
        +y => +b => l => +z = Ta.zip(rest, b)
          W.le.trans(1n+Nat.add(W.own(y), D.Held.size(b)), 1n+Sp.List.words(z, W.own(y), W.own(z)), 2n+Sp.List.words(z, W.own(y), W.own(z)),
            W.le.trans(Nat.add(W.own(y), D.Held.size(b)), Nat.add(W.own(y), W.own(z)), Sp.List.words(z, W.own(y), W.own(z)), W.le.add(W.own(y), W.own(y), D.Held.size(b), W.own(z), W.le.refl(W.own(y)), zip.size(rest, p, b, l, d, g)), cell.le(z, W.own(y))),
            W.le.more(1n, 1n+Sp.List.words(z, W.own(y), W.own(z)))))

# The function
# ------------

def ents.hole(u: Nat) -> R.True(D.Ents.hole(Go.ents(1n+u))):
  match u:
    case 0n:
      {==}
    case 1n+(+p):
      ents.hole(p)

def seq.hole(+u: Nat) -> R.True(D.Ents.hole(D.Ix.list(Go.seq(1n+u), 1n+u))):
  %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Go.seq(1n+u), 1n+u), Go.ents(1n+u), Go.seq.list(1n+u)) : R.True(D.Ents.hole(_))
  ents.hole(u)

# the table of a function of u values
def table(+u: Nat) -> Dr.Tab:
  Dr.Tab{Go.seq(1n+u), 1n+u, 1n+u}

def table.fits(+u: Nat, +vs: Fl.Val, l: {Fl.Val.length(vs) == u : Nat}) -> R.True(D.Tab.fits(True{}, table(u), Fl.Val.con{Fl.Val.nil{}, vs})):
  +env = {Fl.Val.con{Fl.Val.nil{}, vs} : Fl.Val}
  K.and.i(Bool.or(Bool.not(True{}), D.Ents.hole(D.Ix.list(Go.seq(1n+u), 1n+u))), Bool.and(D.Ents.are_right(Go.seq(1n+u), 1n+u, 1n+u), Bool.and(Nat.is_eq(1n+u, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(Go.seq(1n+u), 1n+u), env))), seq.hole(u),
    K.and.i(D.Ents.are_right(Go.seq(1n+u), 1n+u, 1n+u), Bool.and(Nat.is_eq(1n+u, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(Go.seq(1n+u), 1n+u), env)), Go.seq.right(1n+u),
      K.and.i(Nat.is_eq(1n+u, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(Go.seq(1n+u), 1n+u), env), (%Equal.sym(Nat, Fl.Val.length(vs), u, l) : R.True(Nat.is_eq(u, _)); Vn.nat.same(u)), Go.seq.fit(1n+u, env))))

def body(+k: List<&2, Word(8n)>, +d: Bool, +u: Nat, +ds: List<&2, Bool>) -> Dr.Body:
  Dr.Body.pap{k, d, Dr.Args.zip(ds, Dr.Sym.nams(u, 1n))}

# the names of the block: the value that it gets, and the arguments
def names.are(+kd: List<&2, Cd.Def>, +u: Nat, +ys: Cd.Val, lo: Long(u, ys)) -> {D.Tab.eval(kd, table(u), Con{None{}, D.Rho.of(ys)}) == Con{None{}, D.Rho.of(ys)} : D.Rho()}:
  Go.seq.all(1n+u, kd, Con{None{}, D.Rho.of(ys)}, Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.of(ys)), u, long.rho(u, ys, lo)))

def own.next(+n: Nat) -> W.Le(n, 1n+Nat.add(n, 0n)):
  W.le.s(n, Nat.add(n, 0n), W.le.eq(n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, W.add.zero(n))))

def one.own(z: Cd.Val) -> W.Le(W.own(z), W.one(z)):
  match z:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{+a0}:
      own.next(W.own(Cd.Val.lab{a0}))
    case Cd.Val.rfl{}:
      own.next(W.own(Cd.Val.rfl{}))
    case Cd.Val.opq{}:
      own.next(W.own(Cd.Val.opq{}))
    case Cd.Val.tup{+a0, +a1, +a2}:
      own.next(W.own(Cd.Val.tup{a0, a1, a2}))
    case Cd.Val.fun{+a0, +a1, +a2}:
      own.next(W.own(Cd.Val.fun{a0, a1, a2}))
    case Cd.Val.exp{+a0, +a1}:
      own.next(W.own(Cd.Val.exp{a0, a1}))
    case Cd.Val.pap{+a0, +a1, +a2}:
      own.next(W.own(Cd.Val.pap{a0, a1, a2}))
    case Cd.Val.con{+a0, +a1}:
      own.next(W.own(Cd.Val.con{a0, a1}))

def size.one(+ds: List<&2, Bool>, u: Nat, +ys: Cd.Val, +lo: Long(u, ys), -d: Bool, +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}) -> W.Le(D.Held.size(ys), W.one(Ta.zip(ds, ys))):
  match u:
    case 0n:
      nil.long(ys, lo, z => W.Le(D.Held.size(z), W.one(Ta.zip(ds, z))), W.le.zero(W.one(Ta.zip(ds, Cd.Val.nil{}))))
    case 1n+(+p):
      W.le.trans(D.Held.size(ys), W.own(Ta.zip(ds, ys)), W.one(Ta.zip(ds, ys)), zip.size(ds, 1n+p, ys, lo, d, g), one.own(Ta.zip(ds, ys)))

# the function that the block of the first u arguments is on the values ys
def part.den(+u: Nat, +ds: List<&2, Bool>, +ys: Cd.Val, +k: List<&2, Word(8n)>, +d: Bool, +kd: List<&2, Cd.Def>, +vs: Fl.Val, +lo: Long(u, ys), +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}, t: R.True(Ks.Val.are_terms(ys)), l: {Fl.Val.length(vs) == u : Nat}) ->
  R.Is(D.Fun.den(Some{Dr.Def.part(k, d, u, ds)}, kd, D.Fit.terms{}, vs, Some{ys}), Cd.Val.pap{k, d, Ta.zip(ds, ys)}):
  +gs = {Con{None{}, D.Rho.of(ys)} : D.Rho()}
  +v = {Cd.Val.pap{k, d, Ta.zip(ds, ys)} : Cd.Val}
  %Equal.sym(Dr.Tab, Dr.Tab.args(1n+u), table(u), Go.args.tab(1n+u)) : R.Is(D.Fun.den(Some{Dr.Tpl{Fl.Way.fun{d}, body(k, d, u, ds), _, False{}}}, kd, D.Fit.terms{}, vs, Some{ys}), v)
  Md.when.mk(Bool.and(D.Vals.fit(D.Fit.terms{}, ys), Bool.and(D.Body.takes(body(k, d, u, ds), d), D.Tab.fits(True{}, table(u), Fl.Val.con{Fl.Val.nil{}, vs}))), z => D.Holds.den(D.Fun.den.body(body(k, d, u, ds), kd, D.Tab.eval(kd, table(u), gs), d), ys), v,
    K.and.i(D.Vals.fit(D.Fit.terms{}, ys), Bool.and(D.Body.takes(body(k, d, u, ds), d), D.Tab.fits(True{}, table(u), Fl.Val.con{Fl.Val.nil{}, vs})), t,
      K.and.i(D.Body.takes(body(k, d, u, ds), d), D.Tab.fits(True{}, table(u), Fl.Val.con{Fl.Val.nil{}, vs}), Md.bool.same(d), table.fits(u, vs, l))),
    (%Equal.sym(D.Rho(), D.Tab.eval(kd, table(u), gs), gs, names.are(kd, u, ys, lo)) : R.Is(D.Holds.den(D.Fun.den.body(body(k, d, u, ds), kd, _, d), ys), v);
      Md.holds.mk(D.Fun.den.body(body(k, d, u, ds), kd, gs, d), ys, v, Sm.map.mk(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(u, 1n))), z => Cd.Val.pap{k, d, z}, Ta.zip(ds, ys), zip.den(ds, u, ys, lo, kd, gs, 1n, Go.past.zero(D.Rho.of(ys)))),
        W.le.trans(Sp.Cell.words(D.Held.size(ys)), Sp.Cell.words(W.one(Ta.zip(ds, ys))), W.own(v), W.cell.mono(D.Held.size(ys), W.one(Ta.zip(ds, ys)), size.one(ds, u, ys, lo, d, g)), W.pap.cell(k, d, Ta.zip(ds, ys))))))

# LEMMA: the def k of the arguments ds, with the values vs of the first u ones
def value.den(E: D.Env, +k: List<&2, Word(8n)>, +u: Nat, +ds: List<&2, Bool>, +ys: Cd.Val, +d: Bool, +vs: Fl.Val, eds: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == ds : List<&2, Bool>}, +lo: Long(u, ys), +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>},
  t: R.True(Ks.Val.are_terms(ys)), +dv: R.Is(D.Val.den(E, vs), ys)) -> R.Is(D.Val.den(E, Fl.Val.fun{Nt.Fn.value(k, u), vs}), Cd.Val.pap{k, d, Ta.zip(ds, ys)}):
  match E:
    case D.Env{+bk, +ts}:
      +E0 = {D.Env{bk, ts} : D.Env}
      +f = {Nt.Fn.def{Nt.Side.value{}, k, u} : Nt.Fn}
      +v = {Cd.Val.pap{k, d, Ta.zip(ds, ys)} : Cd.Val}
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E0, vs), Some{ys}, dv) : R.Is(D.Fun.den(D.Spec.at(E0, f), D.Env.defs(E0), D.Fn.gets(E0, f), vs, _), v)
      %Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(bk, k)), ds, eds) : R.Is(D.Fun.den(D.Tpl.or(D.Value.tpl(_, k, u), z => D.Spec.find(ts, f)), D.Env.defs(E0), D.Fn.gets(E0, f), vs, Some{ys}), v)
      %Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, ds, u), Some{d}, g) : R.Is(D.Fun.den(D.Tpl.or(D.Value.tpl.of(_, k, u, ds), z => D.Spec.find(ts, f)), D.Env.defs(E0), D.Fn.gets(E0, f), vs, Some{ys}), v)
      part.den(u, ds, ys, k, d, D.Env.defs(E0), vs, lo, g, t, Equal.trans(Nat, Fl.Val.length(vs), Vf.Val.length(ys), u, Equal.sym(Nat, Vf.Val.length(ys), Fl.Val.length(vs), Vm.length.same(vs, E0, ys, dv)), long.k(u, ys, lo)))

# What Dr.Args.prefix finds
# -------------------------

# the symbols xs are the values of the list P of arguments, which are the first ones of ds.
# d: the next one is dead
def Prefix(-ds: List<&2, Bool>, -xs: List<&2, Dr.Sym>, -d: Bool, -P: Cd.Val, -kd: List<&2, Cd.Def>, -r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, ys => R.P4(R.Is(D.Syms.den(kd, r, xs), ys), {P == Ta.zip(ds, ys) : Cd.Val}, {List.get(&2, Bool, ds, List.length(&2, Dr.Sym, xs)) == Some{d} : Maybe<&2, Bool>}, Long(List.length(&2, Dr.Sym, xs), ys))>

def bool.eq(a: Bool, b: Bool, h: R.True(Nt.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def prefix.end(ok: Bool, +e: Bool, +rest: List<&2, Bool>, +xs: List<&2, Dr.Sym>, +d: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), eq: {Nt.Bool.is_eq(e, d) == ok : Bool}, h: {Dr.Args.prefix.end(ok) == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>}) -> Prefix(Con{e, rest}, xs, d, Cd.Val.nil{}, kd, r):
  match ok:
    case True{}:
      %K.some.inj(List<&2, Dr.Sym>, Nil{}, xs, h) : Prefix(Con{e, rest}, _, d, Cd.Val.nil{}, kd, r)
      (Cd.Val.nil{}, ({==}, ({==}, (Equal.cong(Bool, Maybe<&2, Bool>, z => Some{z}, e, d, bool.eq(e, d, eq)), Unit{}))))
    case False{}:
      K.none.some(List<&2, Dr.Sym>, Prefix(Con{e, rest}, xs, d, Cd.Val.nil{}, kd, r), xs, h)

# the argument y more
def Arg(e: Bool, y: Cd.Val, P: Cd.Val) -> Cd.Val:
  Cd.Val.con{Cd.Val.lab{Cd.Name.quan(e)}, Cd.Val.con{y, P}}

def prefix.more(+e: Bool, +rest: List<&2, Bool>, +x: Dr.Sym, +xs: List<&2, Dr.Sym>, +d: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +y: Cd.Val, +P: Cd.Val, hx: R.Is(D.Sym.den(kd, r, x), y), h: Prefix(rest, xs, d, P, kd, r)) -> Prefix(Con{e, rest}, Con{x, xs}, d, Arg(e, y, P), kd, r):
  match h:
    case (+ys, (a, (b, (g, l)))):
      (Cd.Val.con{y, ys}, (K.con.mk(D.Sym.den(kd, r, x), D.Syms.den(kd, r, xs), y, ys, hx, a), (Equal.cong(Cd.Val, Cd.Val, z => Arg(e, y, z), P, Ta.zip(rest, ys), b), (g, l))))

# m: the symbols of the other arguments
def prefix.con(m: Maybe<&2, List<&2, Dr.Sym>>, +e: Bool, +rest: List<&2, Bool>, +x: Dr.Sym, +xs: List<&2, Dr.Sym>, +d: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +y: Cd.Val, +P: Cd.Val, hx: R.Is(D.Sym.den(kd, r, x), y), h: {Dr.Args.prefix.con(x, m) == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>},
  ih: @+zs: List<&2, Dr.Sym> -> @+q: {m == Some{zs} : Maybe<&2, List<&2, Dr.Sym>>} -> Prefix(rest, zs, d, P, kd, r)) -> Prefix(Con{e, rest}, xs, d, Arg(e, y, P), kd, r):
  match m:
    case Some{+zs}:
      %K.some.inj(List<&2, Dr.Sym>, Con{x, zs}, xs, h) : Prefix(Con{e, rest}, _, d, Arg(e, y, P), kd, r)
      prefix.more(e, rest, x, zs, d, kd, r, y, P, hx, ih(zs, {==}))
    case None{}:
      K.none.some(List<&2, Dr.Sym>, Prefix(Con{e, rest}, xs, d, Arg(e, y, P), kd, r), xs, h)

def prefix.if(ok: Bool, +q: List<&2, Word(8n)>, +e: Bool, +rest: List<&2, Bool>, +x: Dr.Sym, +p2: Dr.Sym, +xs: List<&2, Dr.Sym>, +d: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +y: Cd.Val, +P: Cd.Val, hx: R.Is(D.Sym.den(kd, r, x), y), eq: {Sd.Name.is_eq(q, Cd.Name.quan(e)) == ok : Bool},
  h: {Dr.Args.prefix.if(ok, x, z => Dr.Args.prefix(rest, d, p2)) == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>}, ih: @+zs: List<&2, Dr.Sym> -> @+q: {Dr.Args.prefix(rest, d, p2) == Some{zs} : Maybe<&2, List<&2, Dr.Sym>>} -> Prefix(rest, zs, d, P, kd, r)) ->
  Prefix(Con{e, rest}, xs, d, Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{y, P}}, kd, r):
  match ok:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, q, Cd.Name.quan(e), K.name.eq(q, Cd.Name.quan(e), eq)) : Prefix(Con{e, rest}, xs, d, Cd.Val.con{Cd.Val.lab{_}, Cd.Val.con{y, P}}, kd, r)
      prefix.con(Dr.Args.prefix(rest, d, p2), e, rest, x, xs, d, kd, r, y, P, hx, h, ih)
    case False{}:
      K.none.some(List<&2, Dr.Sym>, Prefix(Con{e, rest}, xs, d, Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{y, P}}, kd, r), xs, h)

# LEMMA: the list p of arguments, whose values are P, starts the arguments ds
def prefix.ok(ds: List<&2, Bool>, p: Dr.Sym, +d: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: List<&2, Dr.Sym>, +P: Cd.Val, h: {Dr.Args.prefix(ds, d, p) == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>}, k: R.Is(D.Sym.den(kd, r, p), P)) -> Prefix(ds, xs, d, P, kd, r):
  match ds p:
    case Con{+e, +rest} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{+q}}, Dr.Sym.con{+x, +p2}}:
      K.con.use(Some{Cd.Val.lab{q}}, D.Sym.den(kd, r, Dr.Sym.con{x, p2}), z => Prefix(Con{e, rest}, xs, d, z, kd, r), P, k,
        +l => +w => a => b => (%K.some.inj(Cd.Val, Cd.Val.lab{q}, l, a) : Prefix(Con{e, rest}, xs, d, Cd.Val.con{_, w}, kd, r);
          K.con.use(D.Sym.den(kd, r, x), D.Sym.den(kd, r, p2), z => Prefix(Con{e, rest}, xs, d, Cd.Val.con{Cd.Val.lab{q}, z}, kd, r), w, b,
            +y => +P2 => hx => +hp => prefix.if(Sd.Name.is_eq(q, Cd.Name.quan(e)), q, e, rest, x, p2, xs, d, kd, r, y, P2, hx, {==}, h, zs => g => prefix.ok(rest, p2, d, kd, r, zs, P2, g, hp)))))
    case Con{+e, +rest} Dr.Sym.imm{Fl.Val.nil{}}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, P, k) : Prefix(Con{e, rest}, xs, d, _, kd, r)
      prefix.end(Nt.Bool.is_eq(e, d), e, rest, xs, d, kd, r, {==}, h)
    case Nil{} _:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.lab{_}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.rfl{}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.opq{}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.tup{_, _, _}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.ctor{_, _}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.nat{_}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.u32{_}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.word{_, _}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.odd{_}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.fun{_, _}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.exp{_, _}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.con{_, _}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.nam{_}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.nam{_}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.con{_, _}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.rfl{}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.opq{}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.tup{_, _, _}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.ctor{_, _}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.nat{_}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.u32{_}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.word{_, _}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.odd{_}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.fun{_, _}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.exp{_, _}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.nil{}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.con{_, _}}, _}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{_}}, Dr.Sym.imm{_}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{_}}, Dr.Sym.nam{_}}:
      K.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)
