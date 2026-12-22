# Drive: names that an operation builds
# =====================================
#
# One lemma for each node that St.build builds with an operation of Flow.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./val_num.bend as Vn
import ./val_pack.bend as P
import ./name_sort.bend as S
import ./name_pair.bend as N
import ./name_parts.bend as Pt
import ./name_op.bend as O
import ./name_ops.bend as Os
import ./name_num.bend as Nu

# Tests before an operation
# -------------------------

def if.ok(ok: Bool, -act: Unit -> Dr.Act, -x: R.Cx, +env: Fl.Val, f: @e: R.True(ok) -> R.Act.is(act(Unit{}), x, env)) -> R.Act.is(Dr.St.build.if(ok, act), x, env):
  match ok:
    case True{}:
      f({==})
    case False{}:
      Unit{}

def names.of(t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), h: R.TabOk(t, x, env, r)) -> {Dr.Tab.names(t) == D.Rho.length(r) : Nat}:
  match t:
    case Dr.Tab{+es, +m, +n}:
      match h:
        case (_, (e, _)):
          e

# a name that stands for a value is one of the table
def name.lt(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +i: Nat, -v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v)) -> R.True(Nat.is_lt(i, Dr.Tab.names(t))):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), names.of(t, x, env, r, h)) : R.True(Nat.is_lt(i, _))
  Tn.length.at(r, i, v, hi)

# Pairs
# -----

def tup.ok(+q: Bk.Quan, +a: Dr.Sym, +b: Dr.Sym, +so: Dr.Sort, st: @v: Cd.Val -> @w: Fl.Val -> O.Stores(so, v, w), +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.tup{q, a, b}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.tup{q, a, b}, so, up}, x, i, env, r, v), k: R.Is(D.Pair.den(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b)), v)) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, Dr.Node.tup{q, a, b}, as => Dr.Tup.op(q, as)), x, env):
  +kd = R.Cx.defs(x)
  +t = Dr.St.tab(s)
  K.pair.use(q, D.Sym.den(kd, r, a), D.Sym.den(kd, r, b), w => @g: {w == v : Cd.Val} -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, Dr.Node.tup{q, a, b}, as => Dr.Tup.op(q, as)), x, env), v, k, +y => +z => +ha => +hb => +tt => g =>
    O.got.ok(Dr.Tab.atoms(t, [a, b]), s, x, env, r, n, h, i, Dr.Node.tup{q, a, b}, so, up, v, hi, e, he, as => Dr.Tup.op(q, as), [a, b], Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}, {==},
      T.atoms.ok(t, x, env, r, O.tab.of(s, x, env, r, n, h), [a, b], Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}, K.con.mk(D.Sym.den(kd, r, a), D.Syms.den(kd, r, [b]), y, Cd.Val.con{z, Cd.Val.nil{}}, ha, K.con.mk(D.Sym.den(kd, r, b), Some{Cd.Val.nil{}}, z, Cd.Val.nil{}, hb, {==}))),
      as => e2 => sp => t2 => (%g : O.Does(Dr.Tup.op(q, as), Dr.Node.tup{q, a, b}, so, x, env, _);
        Os.does.tup(q, a, b, so, x, env, as, y, z, sp, K.and.l(Ks.Val.is_term(y), Ks.Val.is_term(z), tt), K.and.r(Ks.Val.is_term(y), Ks.Val.is_term(z), tt), st(Cd.Val.tup{q, y, z})))))({==})

# Constructors
# ------------

def ctor.does(+k: List<&2, Word(8n)>, +ss: List<&2, Dr.Sym>, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, +as: List<&2, Fl.Atom>, +ys: Cd.Val, sp: O.Spread(as, R.Cx.env(x), env, ys), +t: R.True(Ks.Val.are_terms(ys)),
  st: @+vs: Fl.Val -> @+e: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>} -> O.Stores(so, D.K.ctor(k, ys), Fl.Val.pack(k, vs))) -> O.Does(Fl.Op.ctor{k, as}, Dr.Node.ctor{k, ss}, so, x, env, D.K.ctor(k, ys)):
  match sp:
    case (+vs, (+e, d)):
      Os.does.ctor(k, Dr.Node.ctor{k, ss}, so, x, env, as, ys, vs, e, d, t, st(vs, e), Unit{})

# the constructor k of the fields ss. st: how it is stored, for the atoms as of the fields
def ctor.ok(+k: List<&2, Word(8n)>, +ss: List<&2, Dr.Sym>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.ctor{k, ss}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.ctor{k, ss}, so, up}, x, i, env, r, v), c: R.Is(D.Ctor.den(k, D.Syms.den(R.Cx.defs(x), r, ss)), v),
  st: @+ys: Cd.Val -> @+d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), ys) -> @+as: List<&2, Fl.Atom> -> @+ea: {Dr.Tab.atoms(Dr.St.tab(s), ss) == Dr.Got.ok{as} : Dr.Got} -> @+vs: Fl.Val -> @+ev: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>} -> O.Stores(so, D.K.ctor(k, ys), Fl.Val.pack(k, vs))) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.ctor{k, ss}, bs => Fl.Op.ctor{k, bs}), x, env):
  +t = Dr.St.tab(s)
  K.ctor.use(k, D.Syms.den(R.Cx.defs(x), r, ss), w => @g: {w == v : Cd.Val} -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.ctor{k, ss}, bs => Fl.Op.ctor{k, bs}), x, env), v, c, +ys => +d => +tt => g =>
    O.got.ok(Dr.Tab.atoms(t, ss), s, x, env, r, n, h, i, Dr.Node.ctor{k, ss}, so, up, v, hi, e, he, bs => Fl.Op.ctor{k, bs}, ss, ys, {==}, T.atoms.ok(t, x, env, r, O.tab.of(s, x, env, r, n, h), ss, ys, d),
      as => e2 => sp => t2 => (%g : O.Does(Fl.Op.ctor{k, as}, Dr.Node.ctor{k, ss}, so, x, env, _); ctor.does(k, ss, so, x, env, as, ys, sp, tt, st(ys, d, as, e2)))))({==})

# Succ of a Nat
# -------------

def unone(v: Cd.Val, d: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, _, Cd.Val.tup{_, y, _}}:
      y
    case _:
      d

def is_one(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.tup{_, _, Cd.Val.tup{_, _, _}}:
      True{}
    case _:
      False{}

def succ.of(m: Nat, +k: List<&2, Word(8n)>, +y: Cd.Val, +zp: Nt.Number, e: {D.K.nat(m) == D.K.ctor(k, D.K.one(y)) : Cd.Val}, g: {y == D.K.num(zp) : Cd.Val}) -> {Nt.Prim.run(Nt.Prim.nat_add{}, Nt.Number.nat{1n}, zp) == Some{Nt.Number.nat{m}} : Maybe<&2, Nt.Number>}:
  match m:
    case 0n:
      K.ff({Nt.Prim.run(Nt.Prim.nat_add{}, Nt.Number.nat{1n}, zp) == Some{Nt.Number.nat{0n}} : Maybe<&2, Nt.Number>}, Equal.cong(Cd.Val, Bool, v => is_one(v), D.K.nat(0n), D.K.ctor(k, D.K.one(y)), e))
    case 1n+(+p):
      %V.num.one(Nt.Number.nat{p}, zp, Equal.trans(Cd.Val, D.K.nat(p), y, D.K.num(zp), Equal.cong(Cd.Val, Cd.Val, v => unone(v, D.K.nat(p)), D.K.nat(1n+p), D.K.ctor(k, D.K.one(y)), e), g)) :
        {Nt.Prim.run(Nt.Prim.nat_add{}, Nt.Number.nat{1n}, _) == Some{Nt.Number.nat{1n+p}} : Maybe<&2, Nt.Number>}
      {==}

# the number z is one more than zp
def succ.run(+z: Nt.Number, k0: Vn.Of(z, Nt.Num.nat{}), +k: List<&2, Word(8n)>, +y: Cd.Val, +zp: Nt.Number, e: {D.K.num(z) == D.K.ctor(k, D.K.one(y)) : Cd.Val}, g: {y == D.K.num(zp) : Cd.Val}) -> {Nt.Prim.run(Nt.Prim.nat_add{}, Nt.Number.nat{1n}, zp) == Some{z} : Maybe<&2, Nt.Number>}:
  Vn.nat.use(z, k0, z2 => @e2: {D.K.num(z2) == D.K.ctor(k, D.K.one(y)) : Cd.Val} -> {Nt.Prim.run(Nt.Prim.nat_add{}, Nt.Number.nat{1n}, zp) == Some{z2} : Maybe<&2, Nt.Number>}, m => e2 => succ.of(m, k, y, zp, e2, g))(e)

def succ.does(+k: List<&2, Word(8n)>, +p: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +i: Nat, +y: Cd.Val, +as: List<&2, Fl.Atom>, a: Sigma<&2, &2, Fl.Atom, c => R.P2({as == [c] : List<&2, Fl.Atom>}, Nu.Stored(c, env, y))>, g: R.Sorted(Dr.Sort.num{Nt.Num.nat{}}, None{}, x, i, env, D.K.ctor(k, D.K.one(y))),
  l: R.True(Nat.is_lt(i, Dr.Tab.names(t))), sh: R.True(Dr.Tab.is_short(t))) -> O.Does(Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, as}), Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, x, env, D.K.ctor(k, D.K.one(y))):
  match a:
    case (+c, (e1, (+zp, (e2, hc)))):
      match g:
        case (+z, (+ez, (kz, (_, few)))):
          %Equal.sym(List<&2, Fl.Atom>, as, [c], e1) : O.Does(Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, _}), Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, x, env, D.K.ctor(k, D.K.one(y)))
          Os.does.prim(Nt.Prim.nat_add{}, Fl.Atom.imm{Fl.Val.nat{1n}}, c, Dr.Node.ctor{k, [p]}, Nt.Num.nat{}, x, i, Dr.Tab.names(t), env, Nt.Number.nat{1n}, zp, z, D.K.ctor(k, D.K.one(y)), {==}, hc, succ.run(z, kz, k, y, zp, Equal.sym(Cd.Val, D.K.ctor(k, D.K.one(y)), D.K.num(z), ez), e2), ez, few, l, sh, Unit{})

def one.stored(+p: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Cd.Val, d: R.Is(D.Sym.den(R.Cx.defs(x), r, p), y), b: R.True(Dr.Look.is_num(Dr.Tab.look(t, p))), -as: List<&2, Fl.Atom>,
  a: Sigma<&2, &2, Fl.Atom, c => R.P2({as == [c] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c]} : Dr.Got})>) -> Sigma<&2, &2, Fl.Atom, c => R.P2({as == [c] : List<&2, Fl.Atom>}, Nu.Stored(c, env, y))>:
  match a:
    case (+c, (e, l)):
      (c, (e, Nu.sym.stored(p, t, x, env, r, h, y, d, b, c, l)))

# the constructor k of the field p, which is a Nat
def succ.ok(+k: List<&2, Word(8n)>, +p: Dr.Sym, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, up}, x, i, env, r, v), c: R.Is(D.Ctor.den(k, D.Syms.den(R.Cx.defs(x), r, [p])), v),
  +g: R.Sorted(Dr.Sort.num{Nt.Num.nat{}}, None{}, x, i, env, v)) ->
  R.Act.is(Dr.St.build.num([p], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [p]), s, i, Dr.Node.ctor{k, [p]}, bs => Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs}))), x, env):
  +t = Dr.St.tab(s)
  +ht = {O.tab.of(s, x, env, r, n, h) : R.TabOk(t, x, env, r)}
  +kd = R.Cx.defs(x)
  if.ok(Bool.and(Dr.Syms.are_nums([p], t), Dr.Tab.is_short(t)), u => Dr.St.build.got(Dr.Tab.atoms(t, [p]), s, i, Dr.Node.ctor{k, [p]}, bs => Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs})), x, env, +b =>
    K.ctor.use(k, D.Syms.den(kd, r, [p]), w => @a: {w == v : Cd.Val} -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(t, [p]), s, i, Dr.Node.ctor{k, [p]}, bs => Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs})), x, env), v, c, +ys => +d => +tt => +a =>
      O.got.ok(Dr.Tab.atoms(t, [p]), s, x, env, r, n, h, i, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, up, v, hi, e, he, bs => Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs}), [p], ys, {==}, T.atoms.ok(t, x, env, r, ht, [p], ys, d),
        +as => +e2 => sp => t2 => (%a : O.Does(Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, as}), Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, x, env, _);
          S.one.use(D.Sym.den(kd, r, p), z => @g2: R.Sorted(Dr.Sort.num{Nt.Num.nat{}}, None{}, x, i, env, D.K.ctor(k, z)) -> O.Does(Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, as}), Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, x, env, D.K.ctor(k, z)), ys, d,
            +y => +hy => g2 => succ.does(k, p, t, x, env, i, y, as, one.stored(p, t, x, env, r, ht, y, hy, K.and.l(Dr.Look.is_num(Dr.Tab.look(t, p)), True{}, K.and.l(Dr.Syms.are_nums([p], t), Dr.Tab.is_short(t), b)), as, Nu.one.at(p, t, as, e2)), g2,
              name.lt(t, x, env, r, ht, i, v, hi), K.and.r(Dr.Syms.are_nums([p], t), Dr.Tab.is_short(t), b)))((%Equal.sym(Cd.Val, D.K.ctor(k, ys), v, a) : R.Sorted(Dr.Sort.num{Nt.Num.nat{}}, None{}, x, i, env, _); g)))))({==}))

# Operations on two numbers
# -------------------------

def nums.two(+a: Dr.Sym, +b: Dr.Sym, +rest: List<&2, Dr.Sym>, +t: Dr.Tab, +h: R.True(Dr.Syms.are_nums(Con{a, Con{b, rest}}, t))) -> R.P3(R.True(Dr.Look.is_num(Dr.Tab.look(t, a))), R.True(Dr.Look.is_num(Dr.Tab.look(t, b))), R.True(Dr.Syms.are_nums(rest, t))):
  +p = Dr.Look.is_num(Dr.Tab.look(t, a))
  +q = Dr.Look.is_num(Dr.Tab.look(t, b))
  +z = Dr.Syms.are_nums(rest, t)
  (K.and.l(p, Bool.and(q, z), h), (K.and.l(q, z, K.and.r(p, Bool.and(q, z), h)), K.and.r(q, z, K.and.r(p, Bool.and(q, z), h))))

def prim.last(+p: Nt.Prim, +a: Dr.Sym, +b: Dr.Sym, +t0: Nt.Num, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +i: Nat, +v: Cd.Val, +c: Fl.Atom, +d: Fl.Atom, lc: {Dr.Look.atom(Dr.Tab.look(t, a)) == Dr.Got.ok{[c]} : Dr.Got}, ld: {Dr.Look.atom(Dr.Tab.look(t, b)) == Dr.Got.ok{[d]} : Dr.Got},
  +z2: Nt.Number, e2: {v == D.K.num(z2) : Cd.Val}, few: R.Few(z2, x, i), l: R.True(Nat.is_lt(i, Dr.Tab.names(t))), sh: R.True(Dr.Tab.is_short(t)), na: R.True(Dr.Look.is_num(Dr.Tab.look(t, a))), nb: R.True(Dr.Look.is_num(Dr.Tab.look(t, b))), +za: Nt.Number, +zb: Nt.Number, +z: Nt.Number,
  da: R.Is(D.Sym.den(R.Cx.defs(x), r, a), D.K.num(za)), db: R.Is(D.Sym.den(R.Cx.defs(x), r, b), D.K.num(zb)), run: {Nt.Prim.run(p, za, zb) == Some{z} : Maybe<&2, Nt.Number>}, +ev: {v == D.K.num(z) : Cd.Val}) -> O.Does(Dr.Prim.op(p, [c, d]), Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, x, env, v):
  Os.does.prim(p, c, d, Dr.Node.prim{p, a, b}, t0, x, i, Dr.Tab.names(t), env, za, zb, z, v, Nu.num.same(za, c, env, D.K.num(za), {==}, Nu.sym.stored(a, t, x, env, r, ht, D.K.num(za), da, na, c, lc)), Nu.num.same(zb, d, env, D.K.num(zb), {==}, Nu.sym.stored(b, t, x, env, r, ht, D.K.num(zb), db, nb, d, ld)),
    run, ev, (%V.num.one(z2, z, Equal.trans(Cd.Val, D.K.num(z2), v, D.K.num(z), Equal.sym(Cd.Val, v, D.K.num(z2), e2), ev)) : R.Few(_, x, i); few), l, sh, Unit{})

def prim.does(+p: Nt.Prim, +a: Dr.Sym, +b: Dr.Sym, +t0: Nt.Num, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +i: Nat, +v: Cd.Val, +as: List<&2, Fl.Atom>, q: Nu.Pair.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), as), g: R.Sorted(Dr.Sort.num{t0}, None{}, x, i, env, v),
  l: R.True(Nat.is_lt(i, Dr.Tab.names(t))), sh: R.True(Dr.Tab.is_short(t)), ab: R.P3(R.True(Dr.Look.is_num(Dr.Tab.look(t, a))), R.True(Dr.Look.is_num(Dr.Tab.look(t, b))), R.True(Dr.Syms.are_nums(Nil{}, t))), k: R.Known(Dr.Node.prim{p, a, b}, R.Cx.env(x), env, r, v)) ->
  O.Does(Dr.Prim.op(p, as), Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, x, env, v):
  match q:
    case (+c, (+d, (e, (lc, ld)))):
      match g:
        case (+z2, (e2, (_, (_, few)))):
          match ab:
            case (na, (nb, _)):
              match k:
                case (+za, (+zb, (+z, (da, (db, (run, ev)))))):
                  %Equal.sym(List<&2, Fl.Atom>, as, [c, d], e) : O.Does(Dr.Prim.op(p, _), Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, x, env, v)
                  prim.last(p, a, b, t0, t, x, env, r, ht, i, v, c, d, lc, ld, z2, e2, few, l, sh, na, nb, za, zb, z, da, db, run, ev)

# the values of the symbols of a prim
def Prim.list(+p: Nt.Prim, +a: Dr.Sym, +b: Dr.Sym, +x: R.Cx, +r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, y => R.Is(D.Syms.den(R.Cx.defs(x), r, [a, b]), y)>

def prim.list(+p: Nt.Prim, +a: Dr.Sym, +b: Dr.Sym, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, k: R.Known(Dr.Node.prim{p, a, b}, R.Cx.env(x), env, r, v)) -> Prim.list(p, a, b, x, r):
  match k:
    case (+za, (+zb, (_, (da, (db, _))))):
      +kd = R.Cx.defs(x)
      (Cd.Val.con{D.K.num(za), D.K.one(D.K.num(zb))}, K.con.mk(D.Sym.den(kd, r, a), D.Syms.den(kd, r, [b]), D.K.num(za), D.K.one(D.K.num(zb)), da, K.con.mk(D.Sym.den(kd, r, b), Some{Cd.Val.nil{}}, D.K.num(zb), Cd.Val.nil{}, db, {==})))

def prim.of(+p: Nt.Prim, +a: Dr.Sym, +b: Dr.Sym, +t0: Nt.Num, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, up}, x, i, env, r, v), +k: R.Known(Dr.Node.prim{p, a, b}, R.Cx.env(x), env, r, v),
  +g: R.Sorted(Dr.Sort.num{t0}, None{}, x, i, env, v), +c: R.True(Bool.and(Dr.Syms.are_nums([a, b], Dr.St.tab(s)), Dr.Tab.is_short(Dr.St.tab(s)))), d: Prim.list(p, a, b, x, r)) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, Dr.Node.prim{p, a, b}, bs => Dr.Prim.op(p, bs)), x, env):
  match d:
    case (+ys, d1):
      +t = Dr.St.tab(s)
      +ht = {O.tab.of(s, x, env, r, n, h) : R.TabOk(t, x, env, r)}
      O.got.ok(Dr.Tab.atoms(t, [a, b]), s, x, env, r, n, h, i, Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, up, v, hi, e, he, bs => Dr.Prim.op(p, bs), [a, b], ys, {==}, T.atoms.ok(t, x, env, r, ht, [a, b], ys, d1),
        +as => +e2 => sp => t2 => prim.does(p, a, b, t0, t, x, env, r, ht, i, v, as, Nu.two.at(a, b, t, as, e2), g, name.lt(t, x, env, r, ht, i, v, hi), K.and.r(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t), c),
          nums.two(a, b, Nil{}, t, K.and.l(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t), c)), k))

# the number that p gives
def prim.ok(+p: Nt.Prim, +a: Dr.Sym, +b: Dr.Sym, +t0: Nt.Num, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, up}, x, i, env, r, v), +k: R.Known(Dr.Node.prim{p, a, b}, R.Cx.env(x), env, r, v), +g: R.Sorted(Dr.Sort.num{t0}, None{}, x, i, env, v)) ->
  R.Act.is(Dr.St.build.num([a, b], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, Dr.Node.prim{p, a, b}, bs => Dr.Prim.op(p, bs))), x, env):
  if.ok(Bool.and(Dr.Syms.are_nums([a, b], Dr.St.tab(s)), Dr.Tab.is_short(Dr.St.tab(s))), u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, Dr.Node.prim{p, a, b}, bs => Dr.Prim.op(p, bs)), x, env,
    +c => prim.of(p, a, b, t0, up, s, x, env, r, n, h, i, v, hi, e, he, k, g, c, prim.list(p, a, b, x, env, r, v, k)))

# Picks
# -----

# the atom a has the value w, which is y
def Pick.val(-a: Fl.Atom, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -y: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, w => R.P2({Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), w), y))>

def imm.val(+p: Fl.Val, -u: Fl.Atom, -env: Fl.Val, -v: Fl.Val, l: {Dr.Look.atom(Dr.Look.imm{p}) == Dr.Got.ok{[u]} : Dr.Got}, e: {Fl.Atom.val(env, u) == Some{v} : Maybe<&2, Fl.Val>}) -> {v == p : Fl.Val}:
  Equal.sym(Fl.Val, p, v, K.some.inj(Fl.Val, p, v, (%Equal.sym(Fl.Atom, Fl.Atom.imm{p}, u, Nu.imm.atom(p, u, l)) : {Fl.Atom.val(env, _) == Some{v} : Maybe<&2, Fl.Val>}; e)))

def picks.of(c: Bool, +o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, s: Dr.Sym, t: Dr.Sym, +u: Fl.Atom, +w: Fl.Atom, -env: Fl.Val, +v: Fl.Val, -tb: Dr.Tab, ls: {Dr.Look.atom(Dr.Tab.look(tb, s)) == Dr.Got.ok{[u]} : Dr.Got}, lt: {Dr.Look.atom(Dr.Tab.look(tb, t)) == Dr.Got.ok{[w]} : Dr.Got},
  e: {Fl.Atom.val(env, Fl.Pick.atom(c, u, w)) == Some{v} : Maybe<&2, Fl.Val>}) -> O.Picks(Dr.Node.pick{o, a, b, s, t}, v):
  match c s t:
    case True{} Dr.Sym.imm{+p} Dr.Sym.imm{+q}:
      (True{}, imm.val(p, u, env, v, ls, e))
    case False{} Dr.Sym.imm{+p} Dr.Sym.imm{+q}:
      (False{}, imm.val(q, w, env, v, lt, e))
    case _ Dr.Sym.nam{_} _:
      Unit{}
    case _ Dr.Sym.con{_, _} _:
      Unit{}
    case _ Dr.Sym.imm{_} Dr.Sym.nam{_}:
      Unit{}
    case _ Dr.Sym.imm{_} Dr.Sym.con{_, _}:
      Unit{}

# the pick of the symbols s1 and s2 by the test o of the numbers a and b. st: how what it
# picks is stored
def pick.last(+c: Bool, +o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +so: Dr.Sort, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +v: Cd.Val, +p: Fl.Atom, +q: Fl.Atom, +u: Fl.Atom, +w: Fl.Atom,
  lp: {Dr.Look.atom(Dr.Tab.look(t, a)) == Dr.Got.ok{[p]} : Dr.Got}, lq: {Dr.Look.atom(Dr.Tab.look(t, b)) == Dr.Got.ok{[q]} : Dr.Got}, lu: {Dr.Look.atom(Dr.Tab.look(t, s1)) == Dr.Got.ok{[u]} : Dr.Got}, lw: {Dr.Look.atom(Dr.Tab.look(t, s2)) == Dr.Got.ok{[w]} : Dr.Got},
  na: R.True(Dr.Look.is_num(Dr.Tab.look(t, a))), nb: R.True(Dr.Look.is_num(Dr.Tab.look(t, b))), +za: Nt.Number, +zb: Nt.Number, da: R.Is(D.Sym.den(R.Cx.defs(x), r, a), D.K.num(za)), db: R.Is(D.Sym.den(R.Cx.defs(x), r, b), D.K.num(zb)), rel: {Nt.Rel.run(o, za, zb) == Some{c} : Maybe<&2, Bool>},
  h: Sigma<&2, &2, Fl.Val, y => R.P3({Fl.Atom.val(env, Fl.Pick.atom(c, u, w)) == Some{y} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), y), v), O.Stores(so, v, y))>) -> O.Does(Dr.Pick.op(o, [p, q, u, w]), Dr.Node.pick{o, a, b, s1, s2}, so, x, env, v):
  match h:
    case (+y, (+e, (d, st))):
      Os.does.pick(o, p, q, u, w, Dr.Node.pick{o, a, b, s1, s2}, so, x, env, za, zb, c, y, v, Nu.num.same(za, p, env, D.K.num(za), {==}, Nu.sym.stored(a, t, x, env, r, ht, D.K.num(za), da, na, p, lp)),
        Nu.num.same(zb, q, env, D.K.num(zb), {==}, Nu.sym.stored(b, t, x, env, r, ht, D.K.num(zb), db, nb, q, lq)), rel, e, d, st, picks.of(c, o, a, b, s1, s2, u, w, env, y, t, lu, lw, e))

# the value v is at the atom a, stored as the sort so says
def Chosen(-so: Dr.Sort, -a: Fl.Atom, -x: R.Cx, -env: Fl.Val, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, y => R.P3({Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), y), v), O.Stores(so, v, y))>

def chosen.num(+t0: Nt.Num, +a: Fl.Atom, -x: R.Cx, +env: Fl.Val, -v: Cd.Val, h: Sigma<&2, &2, Fl.Val, y => R.P2({Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), y), v))>, g: Nu.Stored(a, env, v)) -> Chosen(Dr.Sort.num{t0}, a, x, env, v):
  match h:
    case (+y, (+e, d)):
      match g:
        case (+z, (e2, s)):
          (y, (e, (d, (z, (e2, K.some.inj(Fl.Val, y, Fl.Number.val(z), Equal.trans(Maybe<&2, Fl.Val>, Some{y}, Fl.Atom.val(env, a), Some{Fl.Number.val(z)}, Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{y}, e), s)))))))

def chosen(so: Dr.Sort, +a: Fl.Atom, -x: R.Cx, +env: Fl.Val, -v: Cd.Val, h: Sigma<&2, &2, Fl.Val, y => R.P2({Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), y), v))>, g: @e: R.True(Nu.is_num(so)) -> Nu.Stored(a, env, v)) -> Chosen(so, a, x, env, v):
  match so:
    case Dr.Sort.num{+t0}:
      chosen.num(t0, a, x, env, v, h, g({==}))
    case Dr.Sort.any{}:
      (y, (e, d)) = h
      (y, (e, (d, Unit{})))
    case Dr.Sort.free{}:
      (y, (e, d)) = h
      (y, (e, (d, Unit{})))
    case Dr.Sort.data{}:
      (y, (e, d)) = h
      (y, (e, (d, Unit{})))

# the symbol s with the value v is at its atom u
def sym.chosen(+s: Dr.Sym, +so: Dr.Sort, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +v: Cd.Val, +u: Fl.Atom, +lu: {Dr.Look.atom(Dr.Tab.look(t, s)) == Dr.Got.ok{[u]} : Dr.Got}, +d: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v),
  n: @e: R.True(Nu.is_num(so)) -> R.True(Dr.Look.is_num(Dr.Tab.look(t, s)))) -> Chosen(so, u, x, env, v):
  chosen(so, u, x, env, v, Tn.vals.at(Fl.Atom.val(env, u), R.Cx.env(x), v, Nu.look.den(Dr.Tab.look(t, s), s, x, env, r, v, Tn.look(s, t, x, env, r, ht, v, d), u, lu)), e => Nu.sym.stored(s, t, x, env, r, ht, v, d, n(e), u, lu))

def fst.of(-A: Data, -B: Data, h: R.P2(A, B)) -> A:
  (a, _) = h
  a

def snd.of(-A: Data, -B: Data, h: R.P2(A, B)) -> B:
  (_, b) = h
  b

def pick.chosen(c: Bool, +s1: Dr.Sym, +s2: Dr.Sym, +so: Dr.Sort, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +v: Cd.Val, +u: Fl.Atom, +w: Fl.Atom, lu: {Dr.Look.atom(Dr.Tab.look(t, s1)) == Dr.Got.ok{[u]} : Dr.Got}, lw: {Dr.Look.atom(Dr.Tab.look(t, s2)) == Dr.Got.ok{[w]} : Dr.Got},
  d: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(c, s1, s2)), v), n: @e: R.True(Nu.is_num(so)) -> R.P2(R.True(Dr.Look.is_num(Dr.Tab.look(t, s1))), R.True(Dr.Look.is_num(Dr.Tab.look(t, s2))))) -> Chosen(so, Fl.Pick.atom(c, u, w), x, env, v):
  match c:
    case True{}:
      sym.chosen(s1, so, t, x, env, r, ht, v, u, lu, d, e => fst.of(R.True(Dr.Look.is_num(Dr.Tab.look(t, s1))), R.True(Dr.Look.is_num(Dr.Tab.look(t, s2))), n(e)))
    case False{}:
      sym.chosen(s2, so, t, x, env, r, ht, v, w, lw, d, e => snd.of(R.True(Dr.Look.is_num(Dr.Tab.look(t, s1))), R.True(Dr.Look.is_num(Dr.Tab.look(t, s2))), n(e)))

def pick.does(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +so: Dr.Sort, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +v: Cd.Val, +as: List<&2, Fl.Atom>, q: Nu.Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), as),
  na: R.True(Dr.Look.is_num(Dr.Tab.look(t, a))), nb: R.True(Dr.Look.is_num(Dr.Tab.look(t, b))), n: @e: R.True(Nu.is_num(so)) -> R.P2(R.True(Dr.Look.is_num(Dr.Tab.look(t, s1))), R.True(Dr.Look.is_num(Dr.Tab.look(t, s2)))), k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v)) ->
  O.Does(Dr.Pick.op(o, as), Dr.Node.pick{o, a, b, s1, s2}, so, x, env, v):
  match q:
    case (+p1, (+p2, (+u, (+w, (e, (lp, (lq, (lu0, lw0)))))))):
      match k:
        case (+za, (+zb, (+c, (da, (db, (rel, (dv, _))))))):
          +lu = {lu0 : {Dr.Look.atom(Dr.Tab.look(t, s1)) == Dr.Got.ok{[u]} : Dr.Got}}
          +lw = {lw0 : {Dr.Look.atom(Dr.Tab.look(t, s2)) == Dr.Got.ok{[w]} : Dr.Got}}
          %Equal.sym(List<&2, Fl.Atom>, as, [p1, p2, u, w], e) : O.Does(Dr.Pick.op(o, _), Dr.Node.pick{o, a, b, s1, s2}, so, x, env, v)
          pick.last(c, o, a, b, s1, s2, so, t, x, env, r, ht, v, p1, p2, u, w, lp, lq, lu, lw, na, nb, za, zb, da, db, rel, pick.chosen(c, s1, s2, so, t, x, env, r, ht, v, u, w, lu, lw, dv, n))

# the values of the symbols of a pick
def Syms.are(-ss: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, ys => R.Is(D.Syms.den(R.Cx.defs(x), r, ss), ys)>

def syms.two(+a: Dr.Sym, +b: Dr.Sym, +rest: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +y: Cd.Val, +z: Cd.Val, ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), y), hb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), z), h: Syms.are(rest, x, r)) -> Syms.are(Con{a, Con{b, rest}}, x, r):
  match h:
    case (+ys, d):
      +kd = R.Cx.defs(x)
      (Cd.Val.con{y, Cd.Val.con{z, ys}}, K.con.mk(D.Sym.den(kd, r, a), D.Syms.den(kd, r, Con{b, rest}), y, Cd.Val.con{z, ys}, ha, K.con.mk(D.Sym.den(kd, r, b), D.Syms.den(kd, r, rest), z, ys, hb, d)))

def pick.pair(c: Bool, +s1: Dr.Sym, +s2: Dr.Sym, +x: R.Cx, +r: D.Rho(), +v: Cd.Val, d: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(c, s1, s2)), v), h: Sigma<&2, &2, Cd.Val, w => R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(Bool.not(c), s1, s2)), w)>) -> Syms.are([s1, s2], x, r):
  match c:
    case True{}:
      (+w, e) = h
      syms.two(s1, s2, Nil{}, x, r, v, w, d, e, (Cd.Val.nil{}, {==}))
    case False{}:
      (+w, e) = h
      syms.two(s1, s2, Nil{}, x, r, w, v, e, d, (Cd.Val.nil{}, {==}))

def pick.list(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v)) -> Syms.are([a, b, s1, s2], x, r):
  match k:
    case (+za, (+zb, (+c, (da, (db, (_, (dv, (_, dw)))))))):
      syms.two(a, b, [s1, s2], x, r, D.K.num(za), D.K.num(zb), da, db, pick.pair(c, s1, s2, x, r, v, dv, dw))

def pick.of(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, so, up}, x, i, env, r, v), +k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v),
  +na: R.True(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), a))), +nb: R.True(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), b))), q: @e: R.True(Nu.is_num(so)) -> R.P2(R.True(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), s1))), R.True(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), s2)))), d: Syms.are([a, b, s1, s2], x, r)) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs)), x, env):
  match d:
    case (+ys, d1):
      +t = Dr.St.tab(s)
      +ht = {O.tab.of(s, x, env, r, n, h) : R.TabOk(t, x, env, r)}
      O.got.ok(Dr.Tab.atoms(t, [a, b, s1, s2]), s, x, env, r, n, h, i, Dr.Node.pick{o, a, b, s1, s2}, so, up, v, hi, e, he, bs => Dr.Pick.op(o, bs), [a, b, s1, s2], ys, {==}, T.atoms.ok(t, x, env, r, ht, [a, b, s1, s2], ys, d1),
        +as => +e2 => sp => t2 => pick.does(o, a, b, s1, s2, so, t, x, env, r, ht, v, as, Nu.four.at(a, b, s1, s2, t, as, e2), na, nb, q, k))

def nums.pair(+s1: Dr.Sym, +s2: Dr.Sym, +t: Dr.Tab, h: R.P3(R.True(Dr.Look.is_num(Dr.Tab.look(t, s1))), R.True(Dr.Look.is_num(Dr.Tab.look(t, s2))), R.True(Dr.Syms.are_nums(Nil{}, t)))) ->
  R.P2(R.True(Dr.Look.is_num(Dr.Tab.look(t, s1))), R.True(Dr.Look.is_num(Dr.Tab.look(t, s2)))):
  match h:
    case (a, (b, _)):
      (a, b)

def mid.of(-A: Data, -B: Data, -C: Data, h: R.P3(A, B, C)) -> B:
  match h:
    case (_, (b, _)):
      b

def nums.four(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +t0: Nt.Num, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, Dr.Sort.num{t0}, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, Dr.Sort.num{t0}, up}, x, i, env, r, v), +k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v),
  c: R.P3(R.True(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), a))), R.True(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), b))), R.True(Dr.Syms.are_nums([s1, s2], Dr.St.tab(s))))) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs)), x, env):
  match c:
    case (na, (nb, ns)):
      pick.of(o, a, b, s1, s2, Dr.Sort.num{t0}, up, s, x, env, r, n, h, i, v, hi, e, he, k, na, nb, e2 => nums.pair(s1, s2, Dr.St.tab(s), nums.two(s1, s2, Nil{}, Dr.St.tab(s), ns)), pick.list(o, a, b, s1, s2, x, env, r, v, k))

# a pick that gives no number for sure
def pick.ok(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +so: Dr.Sort, +ns: {Nu.is_num(so) == False{} : Bool}, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, so, up}, x, i, env, r, v), +k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.St.build.num([a, b], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs))), x, env):
  +t = Dr.St.tab(s)
  if.ok(Bool.and(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t)), u => Dr.St.build.got(Dr.Tab.atoms(t, [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs)), x, env, +c =>
    pick.of(o, a, b, s1, s2, so, up, s, x, env, r, n, h, i, v, hi, e, he, k, fst.of(R.True(Dr.Look.is_num(Dr.Tab.look(t, a))), R.P2(R.True(Dr.Look.is_num(Dr.Tab.look(t, b))), R.True(True{})), nums.two(a, b, Nil{}, t, K.and.l(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t), c))),
      mid.of(R.True(Dr.Look.is_num(Dr.Tab.look(t, a))), R.True(Dr.Look.is_num(Dr.Tab.look(t, b))), R.True(True{}), nums.two(a, b, Nil{}, t, K.and.l(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t), c))),
      e2 => K.ft(R.P2(R.True(Dr.Look.is_num(Dr.Tab.look(t, s1))), R.True(Dr.Look.is_num(Dr.Tab.look(t, s2)))), Equal.trans(Bool, True{}, Nu.is_num(so), False{}, Equal.sym(Bool, Nu.is_num(so), True{}, e2), ns)), pick.list(o, a, b, s1, s2, x, env, r, v, k)))

# a pick of two numbers
def pick.num(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +t0: Nt.Num, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, Dr.Sort.num{t0}, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, Dr.Sort.num{t0}, up}, x, i, env, r, v), +k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.St.build.num([a, b, s1, s2], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs))), x, env):
  +t = Dr.St.tab(s)
  if.ok(Bool.and(Dr.Syms.are_nums([a, b, s1, s2], t), Dr.Tab.is_short(t)), u => Dr.St.build.got(Dr.Tab.atoms(t, [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs)), x, env, +c =>
    nums.four(o, a, b, s1, s2, t0, up, s, x, env, r, n, h, i, v, hi, e, he, k, nums.two(a, b, [s1, s2], t, K.and.l(Dr.Syms.are_nums([a, b, s1, s2], t), Dr.Tab.is_short(t), c))))
