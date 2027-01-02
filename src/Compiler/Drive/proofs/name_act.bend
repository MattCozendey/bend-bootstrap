# Drive: building a name
# ======================
#
# A name has an entry that says how to make its value. Each step of Dr.St.build is one of
# the cases of the other files name_*.bend.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_pack.bend as P
import ./test_ent.bend as En
import ./name_pair.bend as N
import ./name_op.bend as O
import ./name_num.bend as Nu
import ./name_build.bend as Bu
import ./name_half.bend as Ha
import ./name_rest.bend as Re
import ./name_hold.bend as Ho
import ../../../Shared/proofs/kit.bend as K
import ./val_kit.bend as Val
import ./name_sort.bend as Nam
import ./name_ops.bend as Nam2
import ./val_num.bend as Val2
import ../../../Shared/proofs/split.bend as Spl
import ./val_spec.bend as Val3
import ./code_sym.bend as Cod
import ./tab_syms.bend as Tab
import ./terms.bend as Te

# a constructor that is a number for sure
def op.nat_add(bs: List<&2, Fl.Atom>) -> Fl.Op:
  Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs})

def ctor.num(+k: List<&2, Word(8n)>, +ss: List<&2, Dr.Sym>, +t0: Nt.Num, +ns: K.No(Nu.is_nat_one(t0, ss)), +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.ctor{k, ss}, Dr.Sort.num{t0}, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.ctor{k, ss}, Dr.Sort.num{t0}, up}, x, i, env, r, v), +c: R.Is(D.Ctor.den(k, R.den.defs(x, r, ss)), v)) ->
  R.Act.is(Dr.St.build.if(Dr.Sort.is_eq(Dr.Sort.num{t0}, Dr.Ctor.sort(Nt.Special.of(k), ss, Dr.St.tab(s))), u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.ctor{k, ss}, bs => Fl.Op.ctor{k, bs})), x, env):
  +t = Dr.St.tab(s)
  Bu.if.ok(Dr.Sort.is_eq(Dr.Sort.num{t0}, Dr.Ctor.sort(Nt.Special.of(k), ss, t)), u => Dr.St.build.got(Dr.Tab.atoms(t, ss), s, i, Dr.Node.ctor{k, ss}, bs => Fl.Op.ctor{k, bs}), x, env,
    b => Bu.ctor.ok(k, ss, Dr.Sort.num{t0}, up, s, x, env, r, n, h, i, v, hi, e, he, c,
      ys => d => as => ea => vs => ev => Nu.ctor.stores(Nt.Special.of(k), ss, t0, t, x, env, r, O.tab.of(s, x, env, r, n, h), k, P.special.named(k), ns, ys, d, as, ea, vs, ev, b)))

# e: the entry of the name i, which stands for v
def build.ent(e: Dr.Ent, +cx: Dr.Ctx, +s: Dr.St, +x: R.Cx, f: @+k: List<&2, Word(8n)> -> R.Name.known(cx, R.Cx.env(x), k), +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +q: {Dr.Tab.at(Dr.St.tab(s), i) == e : Dr.Ent}, +he: R.EntOk(e, x, i, env, r, v)) -> R.Act.is(Dr.St.build(e, cx, s, i), x, env):
  match e:
    case Dr.Ent{Some{_}, _, _, _}:
      (r, (n, O.done.ok(s, x, env, r, n, h, Dr.St.tab(s), env, r, N.grown.refl(r), O.tab.of(s, x, env, r, n, h))))
    case Dr.Ent{None{}, Dr.Node.tup{_, _, _}, Dr.Sort.num{_}, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.tup{+qn, +a, +b}, Dr.Sort.any{}, +up}:
      Bu.tup.ok(qn, a, b, Dr.Sort.any{}, y => w => Unit{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.tup{+qn, +a, +b}, Dr.Sort.free{}, +up}:
      Bu.tup.ok(qn, a, b, Dr.Sort.free{}, y => w => Unit{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.tup{+qn, +a, +b}, Dr.Sort.data{}, +up}:
      Bu.tup.ok(qn, a, b, Dr.Sort.data{}, y => w => Unit{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.num{Nt.Num.nat{}}, +up}:
      ctor.num(k, Nil{}, Nt.Num.nat{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.num{Nt.Num.u32{}}, +up}:
      ctor.num(k, Nil{}, Nt.Num.u32{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.num{Nt.Num.word{+w}}, +up}:
      ctor.num(k, Nil{}, Nt.Num.word{w}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Nil{}}, Dr.Sort.num{Nt.Num.word{w}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.any{}, +up}:
      Bu.ctor.ok(k, Nil{}, Dr.Sort.any{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.free{}, +up}:
      Bu.ctor.ok(k, Nil{}, Dr.Sort.free{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.data{}, +up}:
      Bu.ctor.ok(k, Nil{}, Dr.Sort.data{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.num{Nt.Num.nat{}}, +up}:
      +t3: Dr.Node = Dr.Node.ctor{k, [p]}
      +t1: Dr.Sort = Dr.Sort.num{Nt.Num.nat{}}
      +t = Dr.St.tab(s)
      +t7 = Dr.Syms.are_nums([p], t)
      -t6 = Dr.St.build.got(Dr.Tab.atoms(t, [p]), s, i, t3, bs => op.nat_add(bs))
      +ht = {O.tab.of(s, x, env, r, n, h) : R.TabOk(t, x, env, r)}
      +kd = R.Cx.defs(x)
      Bu.if.ok(Bool.and(t7, Dr.Tab.is_short(t)), u => t6, x, env, +b => Val.ctor.use(k, D.Syms.den(kd, r, [p]), w => @a: {w == v : Cd.Val} -> R.Act.is(t6, x, env), v, En.ent.known(Dr.Ent{None{}, t3, t1, up}, x, i, env, r, v, he), +ys => +d => tt => +a => O.got.ok(Dr.Tab.atoms(t, [p]), s, x, env, r, n, h, i, t3, t1, up, v, hi, q, he, bs => op.nat_add(bs), [p], ys, {==}, T.atoms.ok(t, x, env, r, ht, [p], ys, d), +as => e2 => sp => t2 => (%a : O.Does(op.nat_add(as), t3, t1, x, env, _); Nam.one.use(D.Sym.den(kd, r, p), z => @g2: R.Sorted(t1, None{}, x, i, env, D.K.ctor(k, z)) -> O.Does(op.nat_add(as), t3, t1, x, env, D.K.ctor(k, z)), ys, d, +y => hy => g2 => (-t4 = D.K.ctor(k, D.K.one(y)); {\{Tuple: +c2 => \{Tuple: e1 => \{Tuple: +zp => (-t5 = Nt.Prim.run(Nt.Prim.nat_add{}, Nt.Number.nat{1n}, zp); \{Tuple: e23 => hc => \{Tuple: +z3 => \{Tuple: +ez => \{Tuple: kz => \{Tuple: _ => few => (%Equal.sym(List<&2, Fl.Atom>, as, [c2], e1) : O.Does(Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, _}), t3, t1, x, env, t4); Nam2.does.prim(Nt.Prim.nat_add{}, Fl.Atom.imm{Fl.Val.nat{1n}}, c2, t3, Nt.Num.nat{}, x, i, Dr.Tab.names(t), env, Nt.Number.nat{1n}, zp, z3, t4, {==}, hc, Val2.nat.use(z3, kz, z2 => @e22: {D.K.num(z2) == t4 : Cd.Val} -> {t5 == Some{z2} : Maybe<&2, Nt.Number>}, m => e22 => Spl.nat(m, m2 => @e3: {D.K.nat(m2) == t4 : Cd.Val} -> {t5 == Some{Nt.Number.nat{m2}} : Maybe<&2, Nt.Number>}, e3 => K.ff({t5 == Some{Nt.Number.nat{0n}} : Maybe<&2, Nt.Number>}, (%e3 : {Bu.is_one(D.K.nat(0n)) == Bu.is_one(_) : Bool}; {==})), +p2 => e3 => (%Val3.num.one(Nt.Number.nat{p2}, zp, (%e23 : {D.K.nat(p2) == _ : Cd.Val}; %e3 : {Bu.unone(D.K.nat(1n+p2), D.K.nat(p2)) == Bu.unone(_, D.K.nat(p2)) : Cd.Val}; {==})) : {Nt.Prim.run(Nt.Prim.nat_add{}, Nt.Number.nat{1n}, _) == Some{Nt.Number.nat{1n+p2}} : Maybe<&2, Nt.Number>}; {==}))(e22))(Equal.sym(Cd.Val, t4, D.K.num(z3), ez)), ez, few, Bu.name.lt(t, x, env, r, ht, i, v, hi), K.and.r(t7, Dr.Tab.is_short(t), b), Unit{})); \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}}; \{}} : @a2: Sigma<&2, &2, Fl.Atom, c3 => K.P2({as == [c3] : List<&2, Fl.Atom>}, Nu.Stored(c3, env, y))> -> @g3: R.Sorted(t1, None{}, x, i, env, t4) -> O.Does(op.nat_add(as), t3, t1, x, env, t4)}({\{Tuple: +c4 => \{Tuple: e4 => l => (c4, (e4, Nu.sym.stored(p, t, x, env, r, ht, y, hy, K.and.l(Te.is_num.look(t, p), True{}, K.and.l(t7, Dr.Tab.is_short(t), b)), c4, l))); \{}}; \{}} : @a3: Sigma<&2, &2, Fl.Atom, c5 => K.P2({as == [c5] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c5]} : Dr.Got})> -> Sigma<&2, &2, Fl.Atom, c5 => K.P2({as == [c5] : List<&2, Fl.Atom>}, Nu.Stored(c5, env, y))>}(Nu.one.at(p, t, as, e2)), g2)))((%Equal.sym(Cd.Val, D.K.ctor(k, ys), v, a) : R.Sorted(t1, None{}, x, i, env, _); En.ent.sorted(Dr.Ent{None{}, t3, t1, up}, x, i, env, r, v, he))))))({==}))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.num{Nt.Num.u32{}}, +up}:
      ctor.num(k, [p], Nt.Num.u32{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.u32{}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.num{Nt.Num.word{+w}}, +up}:
      ctor.num(k, [p], Nt.Num.word{w}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.word{w}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.any{}, +up}:
      Bu.ctor.ok(k, [p], Dr.Sort.any{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.any{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.free{}, +up}:
      Bu.ctor.ok(k, [p], Dr.Sort.free{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.free{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.data{}, +up}:
      Bu.ctor.ok(k, [p], Dr.Sort.data{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.data{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.num{Nt.Num.nat{}}, +up}:
      ctor.num(k, Con{p, Con{p2, rest}}, Nt.Num.nat{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.num{Nt.Num.u32{}}, +up}:
      ctor.num(k, Con{p, Con{p2, rest}}, Nt.Num.u32{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.num{Nt.Num.word{+w}}, +up}:
      ctor.num(k, Con{p, Con{p2, rest}}, Nt.Num.word{w}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Con{p, Con{p2, rest}}}, Dr.Sort.num{Nt.Num.word{w}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.any{}, +up}:
      Bu.ctor.ok(k, Con{p, Con{p2, rest}}, Dr.Sort.any{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.free{}, +up}:
      Bu.ctor.ok(k, Con{p, Con{p2, rest}}, Dr.Sort.free{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.data{}, +up}:
      Bu.ctor.ok(k, Con{p, Con{p2, rest}}, Dr.Sort.data{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.part{+p, +fst, +j}, +so, +up}:
      Ha.part.ok(p, fst, j, s, x, env, r, n, h, i, v, hi, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.rest{+p, +m}, +so, +up}:
      Re.rest.ok(p, m, so, s, x, env, r, n, h, i, v, hi, En.ent.clean(e, x, i, env, r, v, he), En.ent.sorted(e, x, i, env, r, v, he), En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.tail{+p, +m, Con{+a, +as}}, +so, +up}:
      +t8: Dr.Ent = Dr.Ent{None{}, Dr.Node.tail{p, m, Con{a, as}}, so, up}
      {\{Tuple: d2 => _ => Re.rest.ok(p, m, so, s, x, env, r, n, h, i, v, hi, En.ent.clean(t8, x, i, env, r, v, he), En.ent.sorted(t8, x, i, env, r, v, he), d2); \{}} : @k2: R.Known(Dr.Node.tail{p, m, Con{a, as}}, R.Cx.env(x), env, r, v) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Tab.rest(Dr.St.tab(s), i, p, m, so))}, x, env)}(En.ent.known(t8, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.tail{+p, +m, Nil{}}, +so, +up}:
      Empty.absurd(R.Act.is(Dr.St.build(e, cx, s, i), x, env), En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.prim{+p, +a, +b}, Dr.Sort.num{+t0}, +up}:
      +t9: Dr.Node = Dr.Node.prim{p, a, b}
      Bu.if.ok(Bool.and(Dr.Syms.are_nums([a, b], Dr.St.tab(s)), Dr.Tab.is_short(Dr.St.tab(s))), u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, t9, bs => Dr.Prim.op(p, bs)), x, env, +c => {\{Tuple: +ys => d1 => (+t = Dr.St.tab(s); +ht = {O.tab.of(s, x, env, r, n, h) : R.TabOk(t, x, env, r)}; O.got.ok(Dr.Tab.atoms(t, [a, b]), s, x, env, r, n, h, i, t9, Dr.Sort.num{t0}, up, v, hi, q, he, bs2 => Dr.Prim.op(p, bs2), [a, b], ys, {==}, T.atoms.ok(t, x, env, r, ht, [a, b], ys, d1), +as => e2 => sp => t2 => {\{Tuple: +c2 => \{Tuple: +d2 => \{Tuple: e3 => \{Tuple: lc => ld => \{Tuple: z2 => \{Tuple: e22 => \{Tuple: _ => \{Tuple: _ => few => \{Tuple: na => \{Tuple: nb => _ => \{Tuple: +za2 => \{Tuple: +zb2 => \{Tuple: +z => \{Tuple: da2 => \{Tuple: db2 => \{Tuple: run => ev_c => (+ev = {ev_c : {v == D.K.num(z) : Cd.Val}}; (%Equal.sym(List<&2, Fl.Atom>, as, [c2, d2], e3) : O.Does(Dr.Prim.op(p, _), t9, Dr.Sort.num{t0}, x, env, v); Nam2.does.prim(p, c2, d2, t9, t0, x, i, Dr.Tab.names(t), env, za2, zb2, z, v, Nu.num.same(za2, c2, env, D.K.num(za2), {==}, Nu.sym.stored(a, t, x, env, r, ht, D.K.num(za2), da2, na, c2, lc)), Nu.num.same(zb2, d2, env, D.K.num(zb2), {==}, Nu.sym.stored(b, t, x, env, r, ht, D.K.num(zb2), db2, nb, d2, ld)), run, ev, (%Val3.num.one(z2, z, (%e22 : {_ == D.K.num(z) : Cd.Val}; ev)) : R.Few(_, x, i); few), Bu.name.lt(t, x, env, r, ht, i, v, hi), K.and.r(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t), c), Unit{}))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @q2: Nu.Pair.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), as) -> @g2: R.Sorted(Dr.Sort.num{t0}, None{}, x, i, env, v) -> @ab2: K.P3(K.Yes(Te.is_num.look(t, a)), K.Yes(Te.is_num.look(t, b)), K.Yes(Dr.Syms.are_nums(Nil{}, t))) -> @k22: R.Known(t9, R.Cx.env(x), env, r, v) -> O.Does(Dr.Prim.op(p, as), t9, Dr.Sort.num{t0}, x, env, v)}(Nu.two.at(a, b, t, as, e2), En.ent.sorted(e, x, i, env, r, v, he), Bu.nums.two(a, b, Nil{}, t, K.and.l(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t), c)), En.ent.known(e, x, i, env, r, v, he)))); \{}} : @d3: Bu.Prim.list(p, a, b, x, r) -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, t9, bs3 => Dr.Prim.op(p, bs3)), x, env)}({\{Tuple: +za => \{Tuple: +zb => \{Tuple: _ => \{Tuple: da => \{Tuple: db => _ => (+kd = R.Cx.defs(x); (Cd.Val.con{D.K.num(za), D.K.one(D.K.num(zb))}, Cod.con.mk(D.Sym.den(kd, r, a), D.Syms.den(kd, r, [b]), D.K.num(za), D.K.one(D.K.num(zb)), da, Cod.con.mk(D.Sym.den(kd, r, b), Some{Cd.Val.nil{}}, D.K.num(zb), Cd.Val.nil{}, db, {==})))); \{}}; \{}}; \{}}; \{}}; \{}} : @k2: R.Known(t9, R.Cx.env(x), env, r, v) -> Bu.Prim.list(p, a, b, x, r)}(En.ent.known(e, x, i, env, r, v, he))))
    case Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.any{}, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.free{}, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.data{}, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.pick{+o, +a, +b, +s1, +s2}, Dr.Sort.num{+t0}, +up}:
      -t11 = K.Yes(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), s2)))
      -t10 = K.Yes(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), s1)))
      +t = Dr.St.tab(s)
      Bu.if.ok(Bool.and(Dr.Syms.are_nums([a, b, s1, s2], t), Dr.Tab.is_short(t)), u => Dr.St.build.got(Dr.Tab.atoms(t, [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs)), x, env, c => {\{Tuple: na => \{Tuple: nb => ns => Bu.pick.of(o, a, b, s1, s2, Dr.Sort.num{t0}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he), na, nb, e2 => {\{Tuple: a2 => \{Tuple: b2 => _ => (a2, b2); \{}}; \{}} : @h2: K.P3(t10, t11, K.Yes(Dr.Syms.are_nums(Nil{}, Dr.St.tab(s)))) -> K.P2(t10, t11)}(Bu.nums.two(s1, s2, Nil{}, Dr.St.tab(s), ns)), Bu.pick.list(o, a, b, s1, s2, x, env, r, v, En.ent.known(e, x, i, env, r, v, he))); \{}}; \{}} : @c2: K.P3(K.Yes(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), a))), K.Yes(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), b))), K.Yes(Dr.Syms.are_nums([s1, s2], Dr.St.tab(s)))) -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs3 => Dr.Pick.op(o, bs3)), x, env)}(Bu.nums.two(a, b, [s1, s2], t, K.and.l(Dr.Syms.are_nums([a, b, s1, s2], t), Dr.Tab.is_short(t), c))))
    case Dr.Ent{None{}, Dr.Node.pick{+o, +a, +b, +s1, +s2}, Dr.Sort.any{}, +up}:
      Bu.pick.ok(o, a, b, s1, s2, Dr.Sort.any{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.pick{+o, +a, +b, +s1, +s2}, Dr.Sort.free{}, +up}:
      Bu.pick.ok(o, a, b, s1, s2, Dr.Sort.free{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.pick{+o, +a, +b, +s1, +s2}, Dr.Sort.data{}, +up}:
      Bu.pick.ok(o, a, b, s1, s2, Dr.Sort.data{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(e, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.row{Con{+a, +as}}, +so, +up}:
      Re.row.ok(a, as, s, x, env, r, n, h, i, v, hi, En.ent.clean(Dr.Ent{None{}, Dr.Node.row{Con{a, as}}, so, up}, x, i, env, r, v, he), En.ent.known(Dr.Ent{None{}, Dr.Node.row{Con{a, as}}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.row{Nil{}}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.fun{+d, +c, +vs}, +so, +up}:
      Val.map.use(R.den.defs(x, r, vs), z => Cd.Val.fun{d, c, z}, w => @hi3: R.Is(D.Rho.at(r, i), w) -> R.Act.is(Dr.Made.hold(Dr.Fun.tpl(Dr.St.tab(s), d, c, vs), s, i, Dr.Node.fun{d, c, vs}), x, env), v, En.ent.known(Dr.Ent{None{}, Dr.Node.fun{d, c, vs}, so, up}, x, i, env, r, v, he), +xs => +a => hi2 => Ho.hold.ok(Dr.Fun.tpl(Dr.St.tab(s), d, c, vs), s, x, env, r, n, h, i, Dr.Node.fun{d, c, vs}, Cd.Val.fun{d, c, xs}, hi2, {==}, Tab.map.mk(R.den.defs(x, r, vs), z => Cd.Val.fun{d, c, z}, xs, a), T.fun.tpl(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), d, c, vs, xs, a)))(hi)
    case Dr.Ent{None{}, Dr.Node.exp{+c, +vs}, +so, +up}:
      Val.map.use(R.den.defs(x, r, vs), z => Cd.Val.exp{c, z}, w => @hi3: R.Is(D.Rho.at(r, i), w) -> R.Act.is(Dr.Made.hold(Dr.Exp.tpl(Dr.St.tab(s), c, vs), s, i, Dr.Node.exp{c, vs}), x, env), v, En.ent.known(Dr.Ent{None{}, Dr.Node.exp{c, vs}, so, up}, x, i, env, r, v, he), +xs => +a => hi2 => Ho.hold.ok(Dr.Exp.tpl(Dr.St.tab(s), c, vs), s, x, env, r, n, h, i, Dr.Node.exp{c, vs}, Cd.Val.exp{c, xs}, hi2, {==}, Tab.map.mk(R.den.defs(x, r, vs), z => Cd.Val.exp{c, z}, xs, a), T.exp.tpl(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), c, vs, xs, a)))(hi)
    case Dr.Ent{None{}, Dr.Node.pap{+k, +d, +p}, +so, +up}:
      Ho.pap.ok(cx, k, x, f(k), d, p, so, up, s, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.any{}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.norm{_}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.view{_, _}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.two{_, _, _}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.open{_}, _, _}:
      Unit{}

# The law
# -------

def build.name(+cx: Dr.Ctx, +s: Dr.St, +x: R.Cx, f: @+k: List<&2, Word(8n)> -> R.Name.known(cx, R.Cx.env(x), k), +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, k: R.Named(r, i)) -> R.Act.is(Dr.St.build(Dr.Tab.at(Dr.St.tab(s), i), cx, s, i), x, env):
  match k:
    case (+v, hi0):
      +hi = {hi0 : R.Is(D.Rho.at(r, i), v)}
      build.ent(Dr.Tab.at(Dr.St.tab(s), i), cx, s, x, f, env, r, n, h, i, v, hi, {==}, T.tab.at(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), i, v, hi))

def build.mode(+x: R.Cx, +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, o: Dr.Mode, +i: Nat, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St.task(Dr.St{u, fs, t, o}, i), x, env, r, n)) ->
  R.Act.is(Dr.St.build(Dr.Tab.at(t, i), cx, Dr.St.task(Dr.St{u, fs, t, o}, i), i), x, env):
  match hc:
    case (_, f):
      match o:
        case Dr.Mode{+tk, +sh, +no, +sl, +pl, +go, +ev}:
          +t1: Dr.St = Dr.St{u, fs, t, Dr.Mode{Con{i, tk}, sh, no, sl, pl, go, ev}}
          build.name(cx, t1, x, f, env, r, n, h, i, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: \{Tuple: k => _ => _ => k; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: R.StOk(t1, x, env, r, n) -> R.Named(r, i)}(h))

def A.build.ok(x, cx, hc, u, fs, t, o, i, env, r, n, h):
  build.mode(x, cx, hc, u, fs, t, o, i, env, r, n, h)
