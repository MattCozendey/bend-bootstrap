# Drive: a round of a loop
# ========================
#
# A call of the def by itself with numbers of the kinds that the loop knows goes to the block
# that knows them. Here is that the values at the atoms are of these kinds.

import Base
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/lin.bend as L
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./tab_names.bend as Tn
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_act.bend as Ac
import ./code_tail.bend as Tl
import ./val_num.bend as Vn
import ./call_few.bend as F
import ./call_take.bend as Ta
import ./call_words.bend as Wo
import ./call_goes.bend as Go
import ./name_num.bend as Nu
import ./loop_place.bend as Lp
import ./name_eq.bend as Q
import ../../../Shared/proofs/split.bend as By

# One value
# ---------

# the value at the atom a is a number of the kind u
def At(-a: Fl.Atom, -env: Fl.Val, -u: Nt.Num) -> Data:
  R.True(D.Sort.has(Dr.Sort.num{u}, Fl.Atom.val(env, a)))

def at.num(+a: Fl.Atom, +env: Fl.Val, +u: Nt.Num, +z: Nt.Number, e: {Fl.Atom.val(env, a) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}, o: Vn.Of(z, u)) -> At(a, env, u):
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{Fl.Number.val(z)}, e) : R.True(D.Sort.has(Dr.Sort.num{u}, _))
  %Equal.sym(Bool, Fl.Val.is_num(u, Fl.Number.val(z)), Nt.Num.is_eq(Nt.Num.of(z), u), Vn.num.is_num(u, z)) : R.True(_)
  o

def imm.at(+z: Nt.Number, +a: Fl.Atom, +env: Fl.Val, +u: Nt.Num, o: Vn.Of(z, u), e: {Dr.Got.ok{[Fl.Atom.imm{Fl.Number.val(z)}]} == Dr.Got.ok{[a]} : Dr.Got}) -> At(a, env, u):
  at.num(a, env, u, z, (%Nu.one.inj(Fl.Atom.imm{Fl.Number.val(z)}, a, e) : {Fl.Atom.val(env, _) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}; {==}), o)

# l: what the optimizer sees of the symbol s, which is y in K; a: its atom
def look.at(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, +env: Fl.Val, -r: D.Rho(), -y: Cd.Val, h: T.Look.is(l, s, x, env, r, y), +u: Nt.Num, b: R.True(Dr.Sort.is_num(Dr.Look.sort(l), u)), +a: Fl.Atom, e: {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}) -> At(a, env, u):
  match l:
    case Dr.Look.con{_, _}:
      K.ff(At(a, env, u), b)
    case Dr.Look.nam{_, Dr.Ent{Some{+c}, _, Dr.Sort.num{+t}, _}}:
      match h:
        case (_, (_, (_, (_, (_, ((+z, (_, (o, (st, _)))), _)))))):
          at.num(a, env, u, z, (%Nu.one.inj(c, a, e) : {Fl.Atom.val(env, _) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}; st), (%Vn.num.eq(t, u, b) : Vn.Of(z, _); o))
    case Dr.Look.nam{+i, Dr.Ent{None{}, _, Dr.Sort.num{_}, _}}:
      Nu.got.no(At(a, env, u), Dr.Got.miss{i}, [a], {==}, e)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.any{}, _}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.free{}, _}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.data{}, _}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.nat{+n}}:
      imm.at(Nt.Number.nat{n}, a, env, u, b, e)
    case Dr.Look.imm{Fl.Val.u32{+n}}:
      imm.at(Nt.Number.u32{n}, a, env, u, b, e)
    case Dr.Look.imm{Fl.Val.word{+n, +w}}:
      imm.at(Nt.Number.word{n, w}, a, env, u, b, e)
    case Dr.Look.imm{Fl.Val.lab{_}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.rfl{}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.opq{}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.ctor{_, _}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.odd{_}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.fun{_, _}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.exp{_, _}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.nil{}}:
      K.ff(At(a, env, u), b)
    case Dr.Look.imm{Fl.Val.con{_, _}}:
      K.ff(At(a, env, u), b)

# All values
# ----------

# the values us are of the kinds ks, one by one
def On(ks: Dr.Kinds(), us: Fl.Val) -> Data:
  match ks us:
    case Nil{} Fl.Val.nil{}:
      Unit
    case Con{k, rest} Fl.Val.con{u, vs}:
      R.P2(R.True(D.Sort.has(Dr.Kind.sort(k), Some{u})), On(rest, vs))
    case _ _:
      Empty

def from.next(ks: Dr.Kinds(), +u: Fl.Val, +vs: Fl.Val, +n: Nat, h: Lp.Kinds.from(ks, vs, n)) -> Lp.Kinds.from(ks, Fl.Val.con{u, vs}, 1n+n):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      (a, b) = h
      (a, from.next(rest, u, vs, 1n+n, b))

def on.from(ks: Dr.Kinds(), us: Fl.Val, h: On(ks, us)) -> Lp.Kinds.from(ks, us, 0n):
  match ks us:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Fl.Val.con{+u, +vs}:
      (a, b) = h
      (a, from.next(rest, u, vs, 0n, on.from(rest, vs, b)))
    case Con{_, _} Fl.Val.lab{a}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.lab{a}, 0n), h)
    case Con{_, _} Fl.Val.rfl{}:
      Empty.absurd(Lp.Kinds.from(ks, us, 0n), h)
    case Con{_, _} Fl.Val.opq{}:
      Empty.absurd(Lp.Kinds.from(ks, us, 0n), h)
    case Con{_, _} Fl.Val.tup{a, b, c}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.tup{a, b, c}, 0n), h)
    case Con{_, _} Fl.Val.ctor{a, b}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.ctor{a, b}, 0n), h)
    case Con{_, _} Fl.Val.nat{a}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.nat{a}, 0n), h)
    case Con{_, _} Fl.Val.u32{a}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.u32{a}, 0n), h)
    case Con{_, _} Fl.Val.word{a, b}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.word{a, b}, 0n), h)
    case Con{_, _} Fl.Val.odd{a}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.odd{a}, 0n), h)
    case Con{_, _} Fl.Val.fun{a, b}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.fun{a, b}, 0n), h)
    case Con{_, _} Fl.Val.exp{a, b}:
      Empty.absurd(Lp.Kinds.from(ks, Fl.Val.exp{a, b}, 0n), h)
    case Con{_, _} Fl.Val.nil{}:
      Empty.absurd(Lp.Kinds.from(ks, us, 0n), h)

def on.length(ks: Dr.Kinds(), us: Fl.Val, h: On(ks, us)) -> {List.length(&2, Maybe<&2, Nt.Num>, ks) == Fl.Val.length(us) : Nat}:
  match ks us:
    case Nil{} Fl.Val.nil{}:
      {==}
    case Con{_, rest} Fl.Val.con{_, vs}:
      (_, b) = h
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Maybe<&2, Nt.Num>, rest), Fl.Val.length(vs), on.length(rest, vs, b))
    case Nil{} Fl.Val.lab{_}:
      Empty.absurd({0n == Fl.Val.length(us) : Nat}, h)
    case Nil{} Fl.Val.rfl{}:
      Empty.absurd({0n == Fl.Val.length(us) : Nat}, h)
    case Nil{} Fl.Val.opq{}:
      Empty.absurd({0n == Fl.Val.length(us) : Nat}, h)
    case Nil{} Fl.Val.tup{a, b, c}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.tup{a, b, c}) : Nat}, h)
    case Nil{} Fl.Val.ctor{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.ctor{a, b}) : Nat}, h)
    case Nil{} Fl.Val.nat{_}:
      Empty.absurd({0n == Fl.Val.length(us) : Nat}, h)
    case Nil{} Fl.Val.u32{_}:
      Empty.absurd({0n == Fl.Val.length(us) : Nat}, h)
    case Nil{} Fl.Val.word{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.word{a, b}) : Nat}, h)
    case Nil{} Fl.Val.odd{_}:
      Empty.absurd({0n == Fl.Val.length(us) : Nat}, h)
    case Nil{} Fl.Val.fun{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.fun{a, b}) : Nat}, h)
    case Nil{} Fl.Val.exp{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.exp{a, b}) : Nat}, h)
    case Nil{} Fl.Val.con{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.con{a, b}) : Nat}, h)
    case Con{_, rest} Fl.Val.lab{_}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(us) : Nat}, h)
    case Con{_, rest} Fl.Val.rfl{}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(us) : Nat}, h)
    case Con{_, rest} Fl.Val.opq{}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(us) : Nat}, h)
    case Con{_, rest} Fl.Val.tup{a, b, c}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.tup{a, b, c}) : Nat}, h)
    case Con{_, rest} Fl.Val.ctor{a, b}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.ctor{a, b}) : Nat}, h)
    case Con{_, rest} Fl.Val.nat{_}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(us) : Nat}, h)
    case Con{_, rest} Fl.Val.u32{_}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(us) : Nat}, h)
    case Con{_, rest} Fl.Val.word{a, b}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.word{a, b}) : Nat}, h)
    case Con{_, rest} Fl.Val.odd{_}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(us) : Nat}, h)
    case Con{_, rest} Fl.Val.fun{a, b}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.fun{a, b}) : Nat}, h)
    case Con{_, rest} Fl.Val.exp{a, b}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.exp{a, b}) : Nat}, h)
    case Con{k, rest} Fl.Val.nil{}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(us) : Nat}, h)

# the first one is of the kind k, and the others are of the kinds ks
def Parts(k: Maybe<&2, Nt.Num>, -ks: Dr.Kinds(), +s: Dr.Sym, -rest: List<&2, Dr.Sym>, +t: Dr.Tab) -> Data:
  match k:
    case Some{u}:
      R.P2(R.True(Dr.Sort.is_num(Dr.Look.sort(Dr.Tab.look(t, s)), u)), R.True(Dr.Syms.are(ks, rest, t)))
    case None{}:
      R.True(Dr.Syms.are(ks, rest, t))

# LEMMA: the symbols ss of the state at hand are of the kinds ks, so their atoms have such values
def kinds.on(ks: Dr.Kinds(), ss: List<&2, Dr.Sym>, +as: List<&2, Fl.Atom>, +us: Fl.Val, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +xs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs), b: R.True(Dr.Syms.are(ks, ss, t)),
  +e: {Dr.Tab.atoms(t, ss) == Dr.Got.ok{as} : Dr.Got}, +v: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}) -> On(ks, us):
  match ks ss:
    case Nil{} Nil{}:
      %Ki.some.inj(Fl.Val, Fl.Val.nil{}, us, (%Equal.sym(List<&2, Fl.Atom>, Nil{}, as, Nu.got.inj(Nil{}, as, e)) : {Fl.Atom.vals(env, _) == Some{us} : Maybe<&2, Fl.Val>}; v)) : On(Nil{}, _)
      Unit{}
    case Nil{} Con{_, _}:
      K.ff(On(ks, us), b)
    case Con{+k, +ks2} Con{+s, +rest}:
      +b0 = {b : R.True(Dr.Syms.are(ks, ss, t))}
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, rest), z => On(ks, us), xs, d,
        y => ys => d1 => d2 => {\{Tuple: +p => \{Tuple: +bs2 => \{Tuple: ea => \{Tuple: la => m => Tl.vals.use(Fl.Atom.val(env, p), Fl.Atom.vals(env, bs2), w => On(Con{k, ks2}, w), us, (%ea : {Fl.Atom.vals(env, _) == Some{us} : Maybe<&2, Fl.Val>}; v), u => ws2 => a => c => {\{Some: +n => \{Tuple: b1 => b22 => next2 => ((%a : R.True(D.Sort.has(Dr.Sort.num{n}, _)); look.at(Dr.Tab.look(t, s), s, x, env, r, y, Tn.look(s, t, x, env, r, h, y, d1), n, b1, p, la)), next2(b22)); \{}}; \{None: b3 => next2 => ({==}, next2(b3)); \{}}} : @k3: Maybe<&2, Nt.Num> -> @b3: Parts(k3, ks2, s, rest, t) -> @next2: (@b3: R.True(Dr.Syms.are(ks2, rest, t)) -> On(ks2, ws2)) -> On(Con{k3, ks2}, Fl.Val.con{u, ws2})}(k, By.maybe(Nt.Num, k, k2 => @+b23: R.True(Dr.Syms.are(Con{k2, ks2}, Con{s, rest}, t)) -> Parts(k2, ks2, s, rest, t), +b23 => b23, +u2 => +b23 => (Q.all.l(Dr.Sort.is_num(Dr.Look.sort(Dr.Tab.look(t, s)), u2), z2 => Dr.Syms.are(ks2, rest, t), b23), Q.all.r(Dr.Sort.is_num(Dr.Look.sort(Dr.Tab.look(t, s)), u2), z2 => Dr.Syms.are(ks2, rest, t), b23)))(b0), (b2 => kinds.on(ks2, rest, bs2, ws2, t, x, env, r, h, ys, d2, b2, m, c)))); \{}}; \{}}; \{}}; \{}} : @sp2: Nu.Split(Dr.Tab.look(t, s), Dr.Tab.atoms(t, rest), as) -> On(Con{k, ks2}, us)}(Nu.atoms.split(s, rest, t, as, e)))
    case Con{None{}, _} Nil{}:
      K.ff(On(ks, us), b)
    case Con{Some{_}, _} Nil{}:
      K.ff(On(ks, us), b)

# LEMMA: a call that is a round of a loop goes to the block of the loop
def round.ok(+ks: Dr.Kinds(), +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +vs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs)), +ss: List<&2, Dr.Sym>, +dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +s: Ta.Same(ds, vs), +b: R.True(Dr.Syms.are(ks, ss, t))) ->
  R.Act.is(Dr.St.tail(Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}), x, env):
  St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}), x, env), h,
    +tb => _ => went => _ => _ => _ => {\{Dr.Got.ok: +as => +e2 => \{Tuple: i => w => (%Equal.sym(Dr.Act, Dr.St.tail.got(Dr.Got.ok{as}, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}), Dr.St.end(Dr.Frs.pushes(Dr.Abs.fuel(), t, Dr.St.is_slow(Dr.St{Dr.Run.args{k, p}, fs, t, o}), fs), Dr.Mode.goes(o), Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Fin.end(Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}, as)), Fu.tail.is(as, Dr.Run.args{k, p}, fs, t, o, Dr.Mode.goes(o), Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)})) : R.Act.is(_, x, env); %Equal.sym(Dr.End, Dr.Fin.end(Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}, as), Dr.End.goto{Dr.Loop.tpl(k, ds, ks), as}, {==}) : R.Act.is(Dr.St.end(Dr.Frs.pushes(Dr.Abs.fuel(), t, Dr.St.is_slow(Dr.St{Dr.Run.args{k, p}, fs, t, o}), fs), Dr.Mode.goes(o), Dr.St{Dr.Run.args{k, p}, fs, t, o}, _), x, env); Tl.push.ok(Dr.Abs.fuel(), Dr.Run.args{k, p}, fs, t, o, Dr.Mode.goes(o), fs, Dr.End.goto{Dr.Loop.tpl(k, ds, ks), as}, x, env, r, n, h, gs, a, go => {\{Tuple: +us => \{Tuple: +v => +du => (us, (v, (n, ((%go : R.Went(_, x, n); went), Lp.body.place(k, ds, Dr.Tab.kinds(ks, Dr.Tab{Dr.Ix.tip{}, 0n, 0n}), False{}, x, n, us, vs, gs, du, s, w, Lp.kinds.names(ks, ds, R.Cx.env(x), us, vs, du, s, on.from(ks, us, kinds.on(ks, ss, as, us, t, x, env, r, tb, vs, dv, b, e2, v)), Equal.trans(Nat, List.length(&2, Maybe<&2, Nt.Num>, ks), Fl.Val.length(us), F.len(ds), on.length(ks, us, kinds.on(ks, ss, as, us, t, x, env, r, tb, vs, dv, b, e2, v)), Go.flow.length(ds, us, R.Cx.env(x), vs, du, s))), k0, Wo.held.by(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs), 4n, R.Gives(Sy.one(Ta.zip(ds, vs)), gs), m, L.le([Wo.all(Sy.one(Ta.zip(ds, vs))), Wo.one(Ta.zip(ds, vs)), Sp.Frames.words(gs)], [L.F{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.P{L.V{0n}, L.V{2n}}, L.C{2n}}, L.P{L.P{L.V{1n}, L.V{2n}}, L.C{4n}}, (Wo.all.one(Ta.zip(ds, vs)), {==})))))))); \{}}; \{}} : @i2: Sigma<&2, &2, Fl.Val, us2 => R.Atoms.are(R.Cx.env(x), env, as, us2, vs)> -> R.End.is(Dr.End.goto{Dr.Loop.tpl(k, ds, ks), as}, x, env, gs)}(i))); \{}}; \{Dr.Got.miss: +i => +e2 => c2 => Ac.task.act(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n, h, i, c2); \{Dr.Got.no: +e2 => c2 => Unit{}; \{}}}} : @g2: Dr.Got -> @+e2: {Dr.Tab.atoms(t, ss) == g2 : Dr.Got} -> @c2: T.Got.is(g2, x, env, r, vs) -> R.Act.is(Dr.St.tail.got(g2, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}), x, env)}(Dr.Tab.atoms(t, ss), {==}, T.atoms.ok(t, x, env, r, tb, ss, vs, dv)))

# the block for calls of the def k by another def
def copy.use(js: Maybe<&2, Dr.Kinds()>, +own: Bool, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -G: Maybe<&2, Dr.Tpl> -> Type, no: G(None{}), yes: @+ks: Dr.Kinds() -> @b: R.True(Dr.Syms.are(ks, ss, t)) -> G(Some{Dr.Loop.tpl(k, ds, ks)})) -> G(Dr.Loop.copy(js, own, k, ds, ss, t)):
  match js:
    case Some{+ks}:
      By.bool.of(Dr.Bool.all(Bool.not(own), u => Dr.Syms.are(ks, ss, t)), ok => G(Dr.Loop.if(ok, u => Dr.Loop.tpl(k, ds, ks))), e => yes(ks)(Q.all.r(Bool.not(own), u => Dr.Syms.are(ks, ss, t), e)), e => no)
    case None{}:
      no

# LEMMA: what the optimizer says of a call that is a round of a loop, or that gets a copy: the
# block is one of the def k, whichever def calls it
def loop.use(cx: Dr.Ctx, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -G: Maybe<&2, Dr.Tpl> -> Type, no: G(None{}), yes: @+ks: Dr.Kinds() -> @b: R.True(Dr.Syms.are(ks, ss, t)) -> G(Some{Dr.Loop.tpl(k, ds, ks)})) -> G(Dr.Ctx.loop(cx, k, ds, ss, t)):
  match cx:
    case Dr.Ctx{_, +d, Dr.Infos{_, l}}:
      match l:
        case Dr.Loop.at{+ks2}:
          {\{True: e2 => yes(ks2)(Q.all.r(Nm.Name.same(Cd.Def.name(d), k), u2 => Dr.Syms.are(ks2, ss, t), e2)); \{False: e2 => copy.use(Fc.Copy.kinds(k), Nm.Name.same(Cd.Def.name(d), k), k, ds, ss, t, G, no, yes); \{}}} : @ok2: Bool -> @e2: {Dr.Bool.all(Nm.Name.same(Cd.Def.name(d), k), u3 => Dr.Syms.are(ks2, ss, t)) == ok2 : Bool} -> G(Dr.Loop.or(Dr.Loop.if(ok2, u3 => Dr.Loop.tpl(k, ds, ks2)), u3 => Dr.Loop.copy(Fc.Copy.kinds(k), Nm.Name.same(Cd.Def.name(d), k), k, ds, ss, t)))}(Dr.Bool.all(Nm.Name.same(Cd.Def.name(d), k), u => Dr.Syms.are(ks2, ss, t)), {==})
        case Dr.Loop.may{}:
          copy.use(Fc.Copy.kinds(k), Nm.Name.same(Cd.Def.name(d), k), k, ds, ss, t, G, no, yes)
        case Dr.Loop.no{}:
          copy.use(Fc.Copy.kinds(k), Nm.Name.same(Cd.Def.name(d), k), k, ds, ss, t, G, no, yes)
