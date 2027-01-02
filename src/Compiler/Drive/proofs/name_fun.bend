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
import ./val_fields.bend as Vf
import ./val_norm.bend as Vm
import ./call_take.bend as Ta
import ./call_goes.bend as Go
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/bools.bend as Bo
import ./code_sym.bend as Scode_s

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
      con.long(p, ys, lo, z => {Vf.Val.length(z) == 1n+p : Nat}, y => b => l => (%long.k(p, b, l) : {1n+Vf.Val.length(b) == 1n+_ : Nat}; {==}))

def long.rho(u: Nat, +ys: Cd.Val, lo: Long(u, ys)) -> {D.Rho.length(D.Rho.of(ys)) == u : Nat}:
  match u:
    case 0n:
      nil.long(ys, lo, z => {D.Rho.length(D.Rho.of(z)) == 0n : Nat}, {==})
    case 1n+(+p):
      con.long(p, ys, lo, z => {D.Rho.length(D.Rho.of(z)) == 1n+p : Nat}, y => b => l => (%long.rho(p, b, l) : {1n+D.Rho.length(D.Rho.of(b)) == 1n+_ : Nat}; {==}))

# the block makes the list of the arguments from its values, from the name i on
def zip.den(ds: List<&2, Bool>, u: Nat, +ys: Cd.Val, lo: Long(u, ys), +kd: List<&2, Cd.Def>, +gs: D.Rho(), +i: Nat, +e: {Go.past(gs, i) == D.Rho.of(ys) : D.Rho()}) -> R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(u, i))), Ta.zip(ds, ys)):
  match ds u:
    case Nil{} _:
      {==}
    case Con{+d, +rest} 0n:
      nil.long(ys, lo, z => R.Is(Some{Cd.Val.nil{}}, Ta.zip(ds, z)), {==})
    case Con{+d, +rest} 1n+(+p):
      con.long(p, ys, lo, z => @e: {Go.past(gs, i) == D.Rho.of(z) : D.Rho()} -> R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(1n+p, i))), Ta.zip(ds, z)),
        +y => +b => l => e2 => {\{Tuple: a => c => Scode_s.con.mk(Some{Cd.Val.lab{Cd.Name.quan(d)}}, D.Sym.den(kd, gs, Dr.Sym.con{Dr.Sym.nam{i}, Dr.Args.zip(rest, Dr.Sym.nams(p, 1n+i))}), Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{y, Ta.zip(rest, b)}, {==}, Scode_s.con.mk(D.Rho.at(gs, i), D.Sym.den(kd, gs, Dr.Args.zip(rest, Dr.Sym.nams(p, 1n+i))), y, Ta.zip(rest, b), a, zip.den(rest, p, b, l, kd, gs, 1n+i, c))); \{}} : @h2: K1.P2({D.Rho.at(gs, i) == Some{y} : Maybe<&2, Cd.Val>}, {Go.past(gs, 1n+i) == D.Rho.of(b) : D.Rho()}) -> R.Is(D.Sym.den(kd, gs, Dr.Args.zip(Con{d, rest}, Dr.Sym.nams(1n+p, i))), Ta.zip(Con{d, rest}, Cd.Val.con{y, b}))}(Go.past.at(gs, i, Some{y}, D.Rho.of(b), e2)))(e)

# a cell for the value of the words a, then the list z
def cell.le(z: Cd.Val, +a: Nat) -> W.Le(Nat.add(a, W.own(z)), Sp.List.words(z, a, W.own(z))):
  match z:
    case Cd.Val.nil{}:
      L.le.zero(a)
    case Cd.Val.lab{+a0}:
      L.le.up(2n, Nat.add(a, W.own(z)))
    case Cd.Val.rfl{}:
      L.le.up(2n, Nat.add(a, W.own(z)))
    case Cd.Val.opq{}:
      L.le.up(2n, Nat.add(a, W.own(z)))
    case Cd.Val.tup{+a0, +a1, +a2}:
      L.le.up(2n, Nat.add(a, W.own(z)))
    case Cd.Val.fun{+a0, +a1, +a2}:
      L.le.up(2n, Nat.add(a, W.own(z)))
    case Cd.Val.exp{+a0, +a1}:
      L.le.up(2n, Nat.add(a, W.own(z)))
    case Cd.Val.pap{+a0, +a1, +a2}:
      L.le.up(2n, Nat.add(a, W.own(z)))
    case Cd.Val.con{+a0, +a1}:
      L.le.up(2n, Nat.add(a, W.own(z)))

# the list of the arguments has the words of the values, and more
def zip.size(ds: List<&2, Bool>, u: Nat, +ys: Cd.Val, lo: Long(u, ys), -d: Bool, +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}) -> W.Le(D.Held.size(ys), W.own(Ta.zip(ds, ys))):
  match ds u:
    case Nil{} _:
      K1.none.some(Bool, W.Le(D.Held.size(ys), W.own(Ta.zip(ds, ys))), d, g)
    case Con{+e, +rest} 0n:
      nil.long(ys, lo, z => W.Le(D.Held.size(z), W.own(Ta.zip(ds, z))), {==})
    case Con{+e, +rest} 1n+(+p):
      con.long(p, ys, lo, z => W.Le(D.Held.size(z), W.own(Ta.zip(ds, z))),
        +y => +b => l => +z = Ta.zip(rest, b)
          K1.le.trans(1n+Nat.add(W.own(y), D.Held.size(b)), 1n+Sp.List.words(z, W.own(y), W.own(z)), 2n+Sp.List.words(z, W.own(y), W.own(z)), K1.le.trans(Nat.add(W.own(y), D.Held.size(b)), Nat.add(W.own(y), W.own(z)), Sp.List.words(z, W.own(y), W.own(z)), L.le.sum(W.own(y), W.own(y), D.Held.size(b), W.own(z), K1.le.refl(W.own(y)), zip.size(rest, p, b, l, d, g)), cell.le(z, W.own(y))), L.le.up(1n, 1n+Sp.List.words(z, W.own(y), W.own(z)))))

# The function
# ------------

def ents.hole(u: Nat) -> K1.Yes(D.Ents.hole(Go.ents(1n+u))):
  match u:
    case 0n:
      {==}
    case 1n+(+p):
      ents.hole(p)

# the table of a function of u values
def table(+u: Nat) -> Dr.Tab:
  Dr.Tab{Go.seq(1n+u), 1n+u, 1n+u}

def table.fits(+u: Nat, +vs: Fl.Val, l: {Fl.Val.length(vs) == u : Nat}) -> K1.Yes(D.Tab.fits(True{}, table(u), Fl.Val.con{Fl.Val.nil{}, vs})):
  -t3 = D.Ents.are_right(Go.seq(1n+u), 1n+u, 1n+u)
  -t1 = D.Ix.list(Go.seq(1n+u), 1n+u)
  +env = {Fl.Val.con{Fl.Val.nil{}, vs} : Fl.Val}
  -t2 = Nat.is_eq(1n+u, Fl.Val.length(env))
  K1.and.i(Bool.or(Bool.not(True{}), D.Ents.hole(t1)), Bool.and(t3, Bool.and(t2, D.Ents.fit(t1, env))), (%Equal.sym(List<&2, Dr.Ent>, t1, Go.ents(1n+u), Go.seq.list(1n+u)) : K1.Yes(D.Ents.hole(_)); ents.hole(u)), K1.and.i(t3, Bool.and(t2, D.Ents.fit(t1, env)), Go.seq.right(1n+u), K1.and.i(t2, D.Ents.fit(t1, env), (%Equal.sym(Nat, Fl.Val.length(vs), u, l) : K1.Yes(Nat.is_eq(u, _)); K1.eq.refl(u)), Go.seq.fit(1n+u, env))))

def own.next(+n: Nat) -> W.Le(n, 1n+Nat.add(n, 0n)):
  K1.le.succ(n, Nat.add(n, 0n), L.eq.le(n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n))))

def one.own(z: Cd.Val) -> W.Le(W.own(z), W.one(z)):
  match z:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{+a0}:
      own.next(W.own(z))
    case Cd.Val.rfl{}:
      own.next(W.own(z))
    case Cd.Val.opq{}:
      own.next(W.own(z))
    case Cd.Val.tup{+a0, +a1, +a2}:
      own.next(W.own(z))
    case Cd.Val.fun{+a0, +a1, +a2}:
      own.next(W.own(z))
    case Cd.Val.exp{+a0, +a1}:
      own.next(W.own(z))
    case Cd.Val.pap{+a0, +a1, +a2}:
      own.next(W.own(z))
    case Cd.Val.con{+a0, +a1}:
      own.next(W.own(z))

# LEMMA: the def k of the arguments ds, with the values vs of the first u ones
def value.den(E: D.Env, +k: List<&2, Word(8n)>, +u: Nat, +ds: List<&2, Bool>, +ys: Cd.Val, +d: Bool, +vs: Fl.Val, eds: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == ds : List<&2, Bool>}, +lo: Long(u, ys), +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>},
  t: K1.Yes(Ks.Val.are_terms(ys)), +dv: R.Is(D.Val.den(E, vs), ys)) -> R.Is(D.Val.den(E, Fl.Val.fun{Nt.Fn.value(k, u), vs}), Cd.Val.pap{k, d, Ta.zip(ds, ys)}):
  match E:
    case D.Env{+bk, +ts}:
      -t4 = {Dr.Body.pap{k, d, Dr.Args.zip(ds, Dr.Sym.nams(u, 1n))} : Dr.Body}
      +t3 = Ta.zip(ds, ys)
      -t2 = D.Tab.fits(True{}, table(u), Fl.Val.con{Fl.Val.nil{}, vs})
      +E0 = {E : D.Env}
      +t1 = D.Env.defs(E0)
      +f = {Nt.Fn.def{Nt.Side.value{}, k, u} : Nt.Fn}
      +v = {Cd.Val.pap{k, d, t3} : Cd.Val}
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E0, vs), Some{ys}, dv) : R.Is(D.Fun.den(D.Spec.at(E0, f), t1, D.Fn.gets(E0, f), vs, _), v)
      %Equal.sym(List<&2, Bool>, D.args.of(bk, k), ds, eds) : R.Is(D.Fun.den(D.Tpl.or(D.Value.tpl(_, k, u), z => D.Spec.find(ts, f)), t1, D.Fn.gets(E0, f), vs, Some{ys}), v)
      %Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, ds, u), Some{d}, g) : R.Is(D.Fun.den(D.Tpl.or(D.Value.tpl.of(_, k, u, ds), z => D.Spec.find(ts, f)), t1, D.Fn.gets(E0, f), vs, Some{ys}), v)
      +gs = {Con{None{}, D.Rho.of(ys)} : D.Rho()}
      +v2 = {Cd.Val.pap{k, d, t3} : Cd.Val}
      %Equal.sym(Dr.Tab, Dr.Tab.args(1n+u), table(u), Go.args.tab(1n+u)) : R.Is(D.Fun.den(Some{Dr.Tpl{Fl.Way.fun{d}, t4, _, False{}}}, t1, D.Fit.terms{}, vs, Some{ys}), v2)
      Md.when.mk(Bool.and(D.Vals.fit(D.Fit.terms{}, ys), Bool.and(D.Body.takes(t4, d), t2)), z3 => D.Holds.den(D.Fun.den.body(t4, t1, D.Tab.eval(t1, table(u), gs), d), ys), v2, K1.and.i(D.Vals.fit(D.Fit.terms{}, ys), Bool.and(D.Body.takes(t4, d), t2), t, K1.and.i(D.Body.takes(t4, d), t2, Bo.eq.same(d), table.fits(u, vs, (%Vm.length.same(vs, E0, ys, dv) : {_ == u : Nat}; long.k(u, ys, lo))))), (%Equal.sym(D.Rho(), D.Tab.eval(t1, table(u), gs), gs, Go.seq.all(1n+u, t1, Con{None{}, D.Rho.of(ys)}, (%long.rho(u, ys, lo) : {1n+D.Rho.length(D.Rho.of(ys)) == 1n+_ : Nat}; {==}))) : R.Is(D.Holds.den(D.Fun.den.body(t4, t1, _, d), ys), v2); Md.holds.mk(D.Fun.den.body(t4, t1, gs, d), ys, v2, Sm.map.mk(D.Sym.den(t1, gs, Dr.Args.zip(ds, Dr.Sym.nams(u, 1n))), z3 => Cd.Val.pap{k, d, z3}, t3, zip.den(ds, u, ys, lo, t1, gs, 1n, Go.past.zero(D.Rho.of(ys)))), K1.le.trans(Sp.Cell.words(D.Held.size(ys)), Sp.Cell.words(W.one(t3)), W.own(v2), W.cell.mono(D.Held.size(ys), W.one(t3), By.nat(u, u2 => @+lo2: Long(u2, ys) -> @+g2: {List.get(&2, Bool, ds, u2) == Some{d} : Maybe<&2, Bool>} -> W.Le(D.Held.size(ys), W.one(t3)), +lo2 => +g2 => nil.long(ys, lo2, z2 => W.Le(D.Held.size(z2), W.one(Ta.zip(ds, z2))), K1.le.of_zero(W.one(Ta.zip(ds, Cd.Val.nil{})))), p => lo2 => g2 => K1.le.trans(D.Held.size(ys), W.own(t3), W.one(t3), zip.size(ds, 1n+p, ys, lo2, d, g2), one.own(t3)))(lo)(g)), W.pap.cell(k, d, t3)))))

# What Dr.Args.prefix finds
# -------------------------

# the symbols xs are the values of the list P of arguments, which are the first ones of ds.
# d: the next one is dead
def Prefix(-ds: List<&2, Bool>, -xs: List<&2, Dr.Sym>, -d: Bool, -P: Cd.Val, -kd: List<&2, Cd.Def>, -r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, ys => K1.P4(R.Is(D.Syms.den(kd, r, xs), ys), {P == Ta.zip(ds, ys) : Cd.Val}, {List.get(&2, Bool, ds, List.length(&2, Dr.Sym, xs)) == Some{d} : Maybe<&2, Bool>}, Long(List.length(&2, Dr.Sym, xs), ys))>

def some.Prefix(-ds: List<&2, Bool>, -xs: List<&2, Dr.Sym>, -d: Bool, -P: Cd.Val, -kd: List<&2, Cd.Def>, -r: D.Rho(), h: {None{} == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>}) ->  Prefix(ds, xs, d, P, kd, r):
  K1.none.some(List<&2, Dr.Sym>, Prefix(ds, xs, d, P, kd, r), xs, h)


# the argument y more
def Arg(e: Bool, y: Cd.Val, P: Cd.Val) -> Cd.Val:
  Cd.Val.con{Cd.Val.lab{Cd.Name.quan(e)}, Cd.Val.con{y, P}}

# LEMMA: the list p of arguments, whose values are P, starts the arguments ds
def prefix.ok(ds: List<&2, Bool>, p: Dr.Sym, +d: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: List<&2, Dr.Sym>, +P: Cd.Val, h: {Dr.Args.prefix(ds, d, p) == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>}, k: R.Is(D.Sym.den(kd, r, p), P)) -> Prefix(ds, xs, d, P, kd, r):
  match ds p:
    case Con{+e, +rest} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{+q}}, Dr.Sym.con{+x, +p2}}:
      K.con.use(Some{Cd.Val.lab{q}}, D.Sym.den(kd, r, Dr.Sym.con{x, p2}), z => Prefix(ds, xs, d, z, kd, r), P, k,
        l => +w => a => b => (%K1.some.inj(Cd.Val, Cd.Val.lab{q}, l, a) : Prefix(ds, xs, d, Cd.Val.con{_, w}, kd, r);
          K.con.use(D.Sym.den(kd, r, x), D.Sym.den(kd, r, p2), z => Prefix(ds, xs, d, Cd.Val.con{Cd.Val.lab{q}, z}, kd, r), w, b,
            +y => +P2 => hx => hp => (-t2 = Prefix(Con{e, rest}, xs, d, Arg(e, y, P2), kd, r); (-t1 = Prefix(Con{e, rest}, xs, d, Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{y, P2}}, kd, r); {\{True: eq2 => h4 => (%Equal.sym(List<&2, Word(8n)>, q, Cd.Name.quan(e), K.name.eq(q, Cd.Name.quan(e), eq2)) : Prefix(Con{e, rest}, xs, d, Cd.Val.con{Cd.Val.lab{_}, Cd.Val.con{y, P2}}, kd, r); By.maybe(List<&2, Dr.Sym>, Dr.Args.prefix(rest, d, p2), m => @h22: {Dr.Args.prefix.con(x, m) == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>} -> @ih2: (@+zs2: List<&2, Dr.Sym> -> @+q2: {m == Some{zs2} : Maybe<&2, List<&2, Dr.Sym>>} -> Prefix(rest, zs2, d, P2, kd, r)) -> t2, h22 => ih2 => K1.none.some(List<&2, Dr.Sym>, t2, xs, h22), +zs2 => h22 => ih2 => (%K1.some.inj(List<&2, Dr.Sym>, Con{x, zs2}, xs, h22) : Prefix(Con{e, rest}, _, d, Arg(e, y, P2), kd, r); {\{Tuple: +ys => \{Tuple: a3 => \{Tuple: b3 => \{Tuple: g2 => l2 => (Cd.Val.con{y, ys}, (Scode_s.con.mk(D.Sym.den(kd, r, x), D.Syms.den(kd, r, zs2), y, ys, hx, a3), (Equal.cong(Cd.Val, Cd.Val, z22 => Arg(e, y, z22), P2, Ta.zip(rest, ys), b3), (g2, l2)))); \{}}; \{}}; \{}}; \{}} : @h32: Prefix(rest, zs2, d, P2, kd, r) -> Prefix(Con{e, rest}, Con{x, zs2}, d, Arg(e, y, P2), kd, r)}(ih2(zs2, {==}))))(h4)(zs => g => prefix.ok(rest, p2, d, kd, r, zs, P2, g, hp))); \{False: eq2 => h4 => K1.none.some(List<&2, Dr.Sym>, t1, xs, h4); \{}}} : @ok2: Bool -> @eq2: {Sd.Name.is_eq(q, Cd.Name.quan(e)) == ok2 : Bool} -> @h4: {Dr.Args.prefix.if(ok2, x, z3 => Dr.Args.prefix(rest, d, p2)) == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>} -> t1}(Sd.Name.is_eq(q, Cd.Name.quan(e)), {==}, h))))))
    case Con{+e, +rest} Dr.Sym.imm{Fl.Val.nil{}}:
      -t3 = Prefix(Con{e, rest}, xs, d, Cd.Val.nil{}, kd, r)
      %K1.some.inj(Cd.Val, Cd.Val.nil{}, P, k) : Prefix(ds, xs, d, _, kd, r)
      By.bool.of(Sd.Bool.is_eq(e, d), ok => @h2: {Dr.Args.prefix.end(ok) == Some{xs} : Maybe<&2, List<&2, Dr.Sym>>} -> t3, eq => h2 => (%K1.some.inj(List<&2, Dr.Sym>, Nil{}, xs, h2) : Prefix(Con{e, rest}, _, d, Cd.Val.nil{}, kd, r); (Cd.Val.nil{}, ({==}, ({==}, (Equal.cong(Bool, Maybe<&2, Bool>, z2 => Some{z2}, e, d, {\{True: \{True: h3 => {==}; \{False: h3 => K1.ff(K1.No(True{}), h3); \{}}}; \{False: \{False: h3 => {==}; \{True: h3 => K1.ff(K1.Yes(False{}), h3); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @h3: K1.Yes(Sd.Bool.is_eq(a2, b2)) -> {a2 == b2 : Bool}}(e, d, eq)), Unit{}))))), eq => h2 => K1.none.some(List<&2, Dr.Sym>, t3, xs, h2))(h)
    case Nil{} _:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.lab{_}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.rfl{}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.opq{}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.tup{_, _, _}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.ctor{_, _}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.nat{_}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.u32{_}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.word{_, _}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.odd{_}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.fun{_, _}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.exp{_, _}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.imm{Fl.Val.con{_, _}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.nam{_}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.nam{_}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.con{_, _}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.rfl{}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.opq{}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.tup{_, _, _}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.ctor{_, _}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.nat{_}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.u32{_}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.word{_, _}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.odd{_}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.fun{_, _}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.exp{_, _}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.nil{}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.con{_, _}}, _}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{_}}, Dr.Sym.imm{_}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
    case Con{_, _} Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{_}}, Dr.Sym.nam{_}}:
      some.Prefix(ds, xs, d, P, kd, r, h)
