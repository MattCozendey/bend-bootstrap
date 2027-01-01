# Drive: a round of a loop
# ========================
#
# A call of the def by itself with numbers of the kinds that the loop knows goes to the block
# that knows them. Here is that the values at the atoms are of these kinds.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/tree.bend as Tr
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/lin.bend as Li
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Wa
import ./call_state.bend as Cs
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
    case Dr.Look.nam{+i, Dr.Ent{Some{+c}, +nd, Dr.Sort.num{+t}, +up}}:
      match h:
        case (_, (_, (_, (_, (_, ((+z, (_, (o, (st, _)))), _)))))):
          at.num(a, env, u, z, (%Nu.one.inj(c, a, e) : {Fl.Atom.val(env, _) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}; st), (%Vn.num.eq(t, u, b) : Vn.Of(z, _); o))
    case Dr.Look.nam{+i, Dr.Ent{None{}, +nd, Dr.Sort.num{+t}, +up}}:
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
    case Con{k, rest}:
      (a, b) = h
      (a, from.next(rest, u, vs, 1n+n, b))

def on.from(ks: Dr.Kinds(), us: Fl.Val, h: On(ks, us)) -> Lp.Kinds.from(ks, us, 0n):
  match ks us:
    case Nil{} _:
      Unit{}
    case Con{k, +rest} Fl.Val.con{+u, +vs}:
      (a, b) = h
      (a, from.next(rest, u, vs, 0n, on.from(rest, vs, b)))
    case Con{k, rest} Fl.Val.lab{a}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.lab{a}, 0n), h)
    case Con{k, rest} Fl.Val.rfl{}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.rfl{}, 0n), h)
    case Con{k, rest} Fl.Val.opq{}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.opq{}, 0n), h)
    case Con{k, rest} Fl.Val.tup{a, b, c}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.tup{a, b, c}, 0n), h)
    case Con{k, rest} Fl.Val.ctor{a, b}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.ctor{a, b}, 0n), h)
    case Con{k, rest} Fl.Val.nat{a}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.nat{a}, 0n), h)
    case Con{k, rest} Fl.Val.u32{a}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.u32{a}, 0n), h)
    case Con{k, rest} Fl.Val.word{a, b}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.word{a, b}, 0n), h)
    case Con{k, rest} Fl.Val.odd{a}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.odd{a}, 0n), h)
    case Con{k, rest} Fl.Val.fun{a, b}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.fun{a, b}, 0n), h)
    case Con{k, rest} Fl.Val.exp{a, b}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.exp{a, b}, 0n), h)
    case Con{k, rest} Fl.Val.nil{}:
      Empty.absurd(Lp.Kinds.from(Con{k, rest}, Fl.Val.nil{}, 0n), h)

def on.length(ks: Dr.Kinds(), us: Fl.Val, h: On(ks, us)) -> {List.length(&2, Maybe<&2, Nt.Num>, ks) == Fl.Val.length(us) : Nat}:
  match ks us:
    case Nil{} Fl.Val.nil{}:
      {==}
    case Con{k, rest} Fl.Val.con{u, vs}:
      (_, b) = h
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Maybe<&2, Nt.Num>, rest), Fl.Val.length(vs), on.length(rest, vs, b))
    case Nil{} Fl.Val.lab{a}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.lab{a}) : Nat}, h)
    case Nil{} Fl.Val.rfl{}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.rfl{}) : Nat}, h)
    case Nil{} Fl.Val.opq{}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.opq{}) : Nat}, h)
    case Nil{} Fl.Val.tup{a, b, c}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.tup{a, b, c}) : Nat}, h)
    case Nil{} Fl.Val.ctor{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.ctor{a, b}) : Nat}, h)
    case Nil{} Fl.Val.nat{a}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.nat{a}) : Nat}, h)
    case Nil{} Fl.Val.u32{a}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.u32{a}) : Nat}, h)
    case Nil{} Fl.Val.word{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.word{a, b}) : Nat}, h)
    case Nil{} Fl.Val.odd{a}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.odd{a}) : Nat}, h)
    case Nil{} Fl.Val.fun{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.fun{a, b}) : Nat}, h)
    case Nil{} Fl.Val.exp{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.exp{a, b}) : Nat}, h)
    case Nil{} Fl.Val.con{a, b}:
      Empty.absurd({0n == Fl.Val.length(Fl.Val.con{a, b}) : Nat}, h)
    case Con{k, rest} Fl.Val.lab{a}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.lab{a}) : Nat}, h)
    case Con{k, rest} Fl.Val.rfl{}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.rfl{}) : Nat}, h)
    case Con{k, rest} Fl.Val.opq{}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.opq{}) : Nat}, h)
    case Con{k, rest} Fl.Val.tup{a, b, c}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.tup{a, b, c}) : Nat}, h)
    case Con{k, rest} Fl.Val.ctor{a, b}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.ctor{a, b}) : Nat}, h)
    case Con{k, rest} Fl.Val.nat{a}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.nat{a}) : Nat}, h)
    case Con{k, rest} Fl.Val.u32{a}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.u32{a}) : Nat}, h)
    case Con{k, rest} Fl.Val.word{a, b}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.word{a, b}) : Nat}, h)
    case Con{k, rest} Fl.Val.odd{a}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.odd{a}) : Nat}, h)
    case Con{k, rest} Fl.Val.fun{a, b}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.fun{a, b}) : Nat}, h)
    case Con{k, rest} Fl.Val.exp{a, b}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.exp{a, b}) : Nat}, h)
    case Con{k, rest} Fl.Val.nil{}:
      Empty.absurd({1n+List.length(&2, Maybe<&2, Nt.Num>, rest) == Fl.Val.length(Fl.Val.nil{}) : Nat}, h)

# the first one is of the kind k, and the others are of the kinds ks
def Parts(k: Maybe<&2, Nt.Num>, -ks: Dr.Kinds(), +s: Dr.Sym, -rest: List<&2, Dr.Sym>, +t: Dr.Tab) -> Data:
  match k:
    case Some{u}:
      R.P2(R.True(Dr.Sort.is_num(Dr.Look.sort(Dr.Tab.look(t, s)), u)), R.True(Dr.Syms.are(ks, rest, t)))
    case None{}:
      R.True(Dr.Syms.are(ks, rest, t))

def parts.of(k: Maybe<&2, Nt.Num>, +ks: Dr.Kinds(), +s: Dr.Sym, +rest: List<&2, Dr.Sym>, +t: Dr.Tab, +b: R.True(Dr.Syms.are(Con{k, ks}, Con{s, rest}, t))) -> Parts(k, ks, s, rest, t):
  match k:
    case Some{+u}:
      (Q.all.l(Dr.Sort.is_num(Dr.Look.sort(Dr.Tab.look(t, s)), u), z => Dr.Syms.are(ks, rest, t), b), Q.all.r(Dr.Sort.is_num(Dr.Look.sort(Dr.Tab.look(t, s)), u), z => Dr.Syms.are(ks, rest, t), b))
    case None{}:
      b

def on.con(k: Maybe<&2, Nt.Num>, +ks: Dr.Kinds(), +s: Dr.Sym, +rest: List<&2, Dr.Sym>, +t: Dr.Tab, -x: R.Cx, +env: Fl.Val, -r: D.Rho(), -y: Cd.Val, h: T.Look.is(Dr.Tab.look(t, s), s, x, env, r, y), +p: Fl.Atom, la: {Dr.Look.atom(Dr.Tab.look(t, s)) == Dr.Got.ok{[p]} : Dr.Got}, +u: Fl.Val, +ws: Fl.Val,
  a: {Fl.Atom.val(env, p) == Some{u} : Maybe<&2, Fl.Val>}, b: Parts(k, ks, s, rest, t), next: @b: R.True(Dr.Syms.are(ks, rest, t)) -> On(ks, ws)) -> On(Con{k, ks}, Fl.Val.con{u, ws}):
  match k:
    case Some{+n}:
      (b1, b2) = b
      ((%a : R.True(D.Sort.has(Dr.Sort.num{n}, _)); look.at(Dr.Tab.look(t, s), s, x, env, r, y, h, n, b1, p, la)), next(b2))
    case None{}:
      ({==}, next(b))

def on.split(+k: Maybe<&2, Nt.Num>, +ks: Dr.Kinds(), +s: Dr.Sym, +rest: List<&2, Dr.Sym>, +as: List<&2, Fl.Atom>, +us: Fl.Val, +t: Dr.Tab, -x: R.Cx, +env: Fl.Val, -r: D.Rho(), -y: Cd.Val, h: T.Look.is(Dr.Tab.look(t, s), s, x, env, r, y), +b: R.True(Dr.Syms.are(Con{k, ks}, Con{s, rest}, t)),
  sp: Nu.Split(Dr.Tab.look(t, s), Dr.Tab.atoms(t, rest), as), v: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>},
  next: @+bs: List<&2, Fl.Atom> -> @+ws: Fl.Val -> @e: {Dr.Tab.atoms(t, rest) == Dr.Got.ok{bs} : Dr.Got} -> @v: {Fl.Atom.vals(env, bs) == Some{ws} : Maybe<&2, Fl.Val>} -> @b: R.True(Dr.Syms.are(ks, rest, t)) -> On(ks, ws)) -> On(Con{k, ks}, us):
  (+p, q) = sp
  (+bs, q1) = q
  (ea, q2) = q1
  (la, m) = q2
  Tl.vals.use(Fl.Atom.val(env, p), Fl.Atom.vals(env, bs), w => On(Con{k, ks}, w), us, (%ea : {Fl.Atom.vals(env, _) == Some{us} : Maybe<&2, Fl.Val>}; v),
    u => ws => a => c => on.con(k, ks, s, rest, t, x, env, r, y, h, p, la, u, ws, a, parts.of(k, ks, s, rest, t, b), next(bs)(ws)(m)(c)))

def on.nil(+as: List<&2, Fl.Atom>, +us: Fl.Val, +env: Fl.Val, e: {Dr.Got.ok{Nil{}} == Dr.Got.ok{as} : Dr.Got}, v: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}) -> On(Nil{}, us):
  %Ki.some.inj(Fl.Val, Fl.Val.nil{}, us, (%Equal.sym(List<&2, Fl.Atom>, Nil{}, as, Nu.got.inj(Nil{}, as, e)) : {Fl.Atom.vals(env, _) == Some{us} : Maybe<&2, Fl.Val>}; v)) : On(Nil{}, _)
  Unit{}

# LEMMA: the symbols ss of the state at hand are of the kinds ks, so their atoms have such values
def kinds.on(ks: Dr.Kinds(), ss: List<&2, Dr.Sym>, +as: List<&2, Fl.Atom>, +us: Fl.Val, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +xs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs), b: R.True(Dr.Syms.are(ks, ss, t)),
  +e: {Dr.Tab.atoms(t, ss) == Dr.Got.ok{as} : Dr.Got}, +v: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}) -> On(ks, us):
  match ks ss:
    case Nil{} Nil{}:
      on.nil(as, us, env, e, v)
    case Nil{} Con{_, _}:
      K.ff(On(Nil{}, us), b)
    case Con{+k, +ks2} Con{+s, +rest}:
      +b0 = {b : R.True(Dr.Syms.are(Con{k, ks2}, Con{s, rest}, t))}
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, rest), z => On(Con{k, ks2}, us), xs, d,
        y => ys => d1 => d2 => on.split(k, ks2, s, rest, as, us, t, x, env, r, y, Tn.look(s, t, x, env, r, h, y, d1), b0, Nu.atoms.split(s, rest, t, as, e), v, bs => ws => e2 => v2 => b2 => kinds.on(ks2, rest, bs, ws, t, x, env, r, h, ys, d2, b2, e2, v2)))
    case Con{None{}, +ks2} Nil{}:
      K.ff(On(Con{None{}, ks2}, us), b)
    case Con{Some{+n}, +ks2} Nil{}:
      K.ff(On(Con{Some{n}, ks2}, us), b)

# The round
# ---------

# K held the list of the arguments, as the only value of an environment too
def held.one(+x: R.Cx, +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, m: R.Held(x, n, 2n, R.Hands(xs, gs))) -> R.Held(x, n, 4n, R.Gives(Sy.one(xs), gs)):
  Wo.held.by(x, n, 2n, R.Hands(xs, gs), 4n, R.Gives(Sy.one(xs), gs), m,
    Li.lin([Wo.all(Sy.one(xs)), Wo.one(xs), Sp.Frames.words(gs)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.k{4n}}, {==}, (Wo.all.one(xs), {==})))

# K calls the def k with vs, which are the values us of the kinds ks: the block that knows this
# starts there
def tpl.place(+ks: Dr.Kinds(), +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +x: R.Cx, +n: Nat, +us: Fl.Val, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, +du: R.Is(D.Val.den(R.Cx.env(x), us), vs), +s: Ta.Same(ds, vs), w: R.True(Ks.Val.are_terms(vs)),
  +o: On(ks, us), k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}, m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs))) -> R.Place(Dr.Loop.tpl(k, ds, ks), x, n, us, gs):
  Lp.body.place(k, ds, Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), False{}, x, n, us, vs, gs, du, s, w,
    Lp.kinds.names(ks, ds, R.Cx.env(x), us, vs, du, s, on.from(ks, us, o), Equal.trans(Nat, List.length(&2, Maybe<&2, Nt.Num>, ks), Fl.Val.length(us), F.len(ds), on.length(ks, us, o), Go.flow.length(ds, us, R.Cx.env(x), vs, du, s))),
    k0, held.one(x, n, Ta.zip(ds, vs), gs, m))

def round.end(+ks: Dr.Kinds(), +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +tb: R.TabOk(t, x, env, r), +vs: Cd.Val, +gs: List<&2, Cd.Frame>, +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step},
  +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs)), +l: Ki.Lt(R.Cx.start(x), n), +ss: List<&2, Dr.Sym>, +dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +s: Ta.Same(ds, vs), +b: R.True(Dr.Syms.are(ks, ss, t)), +as: List<&2, Fl.Atom>, +e: {Dr.Tab.atoms(t, ss) == Dr.Got.ok{as} : Dr.Got},
  i: Sigma<&2, &2, Fl.Val, us => R.Atoms.are(R.Cx.env(x), env, as, us, vs)>, +w: R.True(Ks.Val.are_terms(vs))) -> R.End.is(Dr.End.goto{Dr.Loop.tpl(k, ds, ks), as}, x, env, gs):
  (+us, q) = i
  (+v, +du) = q
  (us, (v, (n, (l, tpl.place(ks, k, ds, x, n, us, vs, gs, du, s, w, kinds.on(ks, ss, as, us, t, x, env, r, tb, vs, dv, b, e, v), k0, m)))))

def goto.is(+h: Dr.Tpl, +as: List<&2, Fl.Atom>) -> {Dr.Fin.end(Dr.Fin.goto{h}, as) == Dr.End.goto{h, as} : Dr.End}:
  {==}

def round.got(~limits: Cfg.Limits, g: Dr.Got, +ks: Dr.Kinds(), +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +tb: R.TabOk(t, x, env, r), +went: R.Went(Dr.Mode.goes(o), x, n),
  +vs: Cd.Val, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs)), +ss: List<&2, Dr.Sym>,
  +dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +s: Ta.Same(ds, vs), +b: R.True(Dr.Syms.are(ks, ss, t)), e: {Dr.Tab.atoms(t, ss) == g : Dr.Got}, c: T.Got.is(g, x, env, r, vs)) ->
  R.Act.is(Dr.St.tail.got(~limits, g, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}), x, env):
  match g:
    case Dr.Got.ok{+as}:
      (i, w) = c
      %Equal.sym(Dr.Act, Dr.St.tail.got(~limits, Dr.Got.ok{as}, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}), Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{Dr.Run.args{k, p}, fs, t, o}), fs), Dr.Mode.goes(o), Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Fin.end(Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}, as)), Fu.tail.is(~limits, as, Dr.Run.args{k, p}, fs, t, o, Dr.Mode.goes(o), Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)})) : R.Act.is(_, x, env)
      %Equal.sym(Dr.End, Dr.Fin.end(Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}, as), Dr.End.goto{Dr.Loop.tpl(k, ds, ks), as}, goto.is(Dr.Loop.tpl(k, ds, ks), as)) : R.Act.is(Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{Dr.Run.args{k, p}, fs, t, o}), fs), Dr.Mode.goes(o), Dr.St{Dr.Run.args{k, p}, fs, t, o}, _), x, env)
      Tl.push.ok(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), Dr.Run.args{k, p}, fs, t, o, Dr.Mode.goes(o), fs, Dr.End.goto{Dr.Loop.tpl(k, ds, ks), as}, x, env, r, n, h, gs, a, Wa.need.any(fs, Dr.End.goto{Dr.Loop.tpl(k, ds, ks), as}, gs, Cs.args.plain(k, p, fs, t, o, x, env, r, n, h, gs, a)),
        go => round.end(ks, ds, k, t, x, env, r, n, tb, vs, gs, k0, m, (%go : R.Went(_, x, n); went), ss, dv, s, b, as, e, i, w))
    case Dr.Got.miss{+i}:
      Ac.task.act(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n, h, i, c)
    case Dr.Got.no{}:
      Unit{}

# LEMMA: a call that is a round of a loop goes to the block of the loop
def round.ok(~limits: Cfg.Limits, +ks: Dr.Kinds(), +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +vs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs)), +ss: List<&2, Dr.Sym>, +dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +s: Ta.Same(ds, vs), +b: R.True(Dr.Syms.are(ks, ss, t))) ->
  R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}), x, env):
  St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.goto{Dr.Loop.tpl(k, ds, ks)}), x, env), h,
    tb => _ => went => _ => _ => _ => round.got(~limits, Dr.Tab.atoms(t, ss), ks, ds, k, p, fs, t, o, x, env, r, n, h, tb, went, vs, gs, a, k0, m, ss, dv, s, b, {==}, T.atoms.ok(t, x, env, r, tb, ss, vs, dv)))

def if.use(ok: Bool, -t: Unit -> Dr.Tpl, -G: Maybe<&2, Dr.Tpl> -> Type, +b: Bool, e: {b == ok : Bool}, no: G(None{}), yes: @h: R.True(b) -> G(Some{t(Unit{})})) -> G(Dr.Loop.if(ok, t)):
  match ok:
    case True{}:
      yes(e)
    case False{}:
      no

# the block for calls of the def k by another def
def copy.use(js: Maybe<&2, Dr.Kinds()>, +own: Bool, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -G: Maybe<&2, Dr.Tpl> -> Type, no: G(None{}), yes: @+ks: Dr.Kinds() -> @b: R.True(Dr.Syms.are(ks, ss, t)) -> G(Some{Dr.Loop.tpl(k, ds, ks)})) -> G(Dr.Loop.copy(js, own, k, ds, ss, t)):
  match js:
    case Some{+ks}:
      if.use(Dr.Bool.all(Bool.not(own), u => Dr.Syms.are(ks, ss, t)), u => Dr.Loop.tpl(k, ds, ks), G, Dr.Bool.all(Bool.not(own), u => Dr.Syms.are(ks, ss, t)), {==}, no,
        b => yes(ks)(Q.all.r(Bool.not(own), u => Dr.Syms.are(ks, ss, t), b)))
    case None{}:
      no

def or.use(ok: Bool, +js: Maybe<&2, Dr.Kinds()>, +own: Bool, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ks: Dr.Kinds(), +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -G: Maybe<&2, Dr.Tpl> -> Type, e: {Dr.Bool.all(own, u => Dr.Syms.are(ks, ss, t)) == ok : Bool}, no: G(None{}),
  yes: @+ks: Dr.Kinds() -> @b: R.True(Dr.Syms.are(ks, ss, t)) -> G(Some{Dr.Loop.tpl(k, ds, ks)})) -> G(Dr.Loop.or(Dr.Loop.if(ok, u => Dr.Loop.tpl(k, ds, ks)), u => Dr.Loop.copy(js, own, k, ds, ss, t))):
  match ok:
    case True{}:
      yes(ks)(Q.all.r(own, u => Dr.Syms.are(ks, ss, t), e))
    case False{}:
      copy.use(js, own, k, ds, ss, t, G, no, yes)

def round.use(l: Dr.Loop, +own: Bool, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -G: Maybe<&2, Dr.Tpl> -> Type, no: G(None{}), yes: @+ks: Dr.Kinds() -> @b: R.True(Dr.Syms.are(ks, ss, t)) -> G(Some{Dr.Loop.tpl(k, ds, ks)})) -> G(Dr.Loop.round(l, own, k, ds, ss, t)):
  match l:
    case Dr.Loop.at{+ks}:
      or.use(Dr.Bool.all(own, u => Dr.Syms.are(ks, ss, t)), Fc.Copy.kinds(k), own, k, ds, ks, ss, t, G, {==}, no, yes)
    case Dr.Loop.may{}:
      copy.use(Fc.Copy.kinds(k), own, k, ds, ss, t, G, no, yes)
    case Dr.Loop.no{}:
      copy.use(Fc.Copy.kinds(k), own, k, ds, ss, t, G, no, yes)

# LEMMA: what the optimizer says of a call that is a round of a loop, or that gets a copy: the
# block is one of the def k, whichever def calls it
def loop.use(cx: Dr.Ctx, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -G: Maybe<&2, Dr.Tpl> -> Type, no: G(None{}), yes: @+ks: Dr.Kinds() -> @b: R.True(Dr.Syms.are(ks, ss, t)) -> G(Some{Dr.Loop.tpl(k, ds, ks)})) -> G(Dr.Ctx.loop(cx, k, ds, ss, t)):
  match cx:
    case Dr.Ctx{_, +d, Dr.Infos{_, l}}:
      round.use(l, Sd.Name.same(Cd.Def.name(d), k), k, ds, ss, t, G, no, yes)
