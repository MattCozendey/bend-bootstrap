# Drive, tests: a number is a constructor
# =======================================
#
# Dr.St.case.num: the fields of a number are numbers again, which the operations of Native
# give. Only for a Nat does the code ask something: is it 0?

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/lin.bend as Li
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./val_num.bend as Nu
import ./val_den.bend as Vd
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./name_sort.bend as Ns
import ./name_tab.bend as Nb
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./code_step.bend as Sp
import ./code_act.bend as Ac
import ./code_name.bend as Na
import ./test_ent.bend as En
import ./test_mark.bend as Mk
import ./test_spot.bend as Pl
import ../../../Shared/proofs/split.bend as By

# One field
# ---------

# the name that p makes from the number i
def prim.ent(+x: R.Cx, -m: Nat, -env: Fl.Val, +r2: D.Rho(), +i: Nat, +p: Nt.Prim, +u: Nt.Num, +z: Nt.Number, +y: Nt.Number, +g: R.Is(D.Rho.at(r2, i), D.K.num(z)), e: {Nt.Prim.run(p, z, z) == Some{y} : Maybe<&2, Nt.Number>}, f: Nu.Of(y, u), w: R.Few(y, x, m)) ->
  R.EntOk(Dr.Ent{None{}, Dr.Node.prim{p, Dr.Sym.nam{i}, Dr.Sym.nam{i}}, Dr.Sort.num{u}, Some{i}}, x, m, env, r2, D.K.num(y)):
  (Vd.num.clean(y), (Unit{}, ((z, (z, (y, (g, (g, (e, {==})))))), ((y, ({==}, (f, (Unit{}, w)))), ((D.K.num(z), g), Unit{})))))

# the entry of the number i, whose view is the constructor k with the symbols as
def view.ent(+e0: Dr.Ent, +x: R.Cx, -i: Nat, +env: Fl.Val, +r: D.Rho(), +r2: D.Rho(), +l: L.Less(r, r2), -v: Cd.Val, ke: R.EntOk(e0, x, i, env, r, v), cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val,
  d: R.Is(D.Syms.den(R.Cx.defs(x), r2, as), ys), w: R.View(v, k, List.length(&2, Dr.Sym, as), ys)) -> R.EntOk(Dr.Ent.with(e0, Dr.Node.view{k, as}), x, i, env, r2, v):
  En.with.ok(e0, Dr.Node.view{k, as}, x, i, env, env, K.more.refl(env), r, r2, l, v, ke, cl, {==}, (ys, (d, w)))

# the number z of the name i is the constructor k of the number y, which p gives
def field.tab(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +i: Nat, +z: Nt.Number, +g: R.Is(D.Rho.at(r, i), D.K.num(z)), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, D.K.num(z)), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool},
  +k: List<&2, Word(8n)>, +p: Nt.Prim, +y: Nt.Number, +e: {Nt.Prim.run(p, z, z) == Some{y} : Maybe<&2, Nt.Number>}, +f: Nu.Of(y, Nt.Prim.num(p)), +fw: R.Few(y, x, D.Rho.length(r)), +w: R.View(D.K.num(z), k, 1n, D.K.one(D.K.num(y)))) ->
  R.TabOk(Dr.Tab.field(t, i, e0, k, p), x, env, D.Rho.snoc(r, Some{D.K.num(y)})):
  +g2 = {L.less.at(r, D.Rho.snoc(r, Some{D.K.num(y)}), i, D.K.num(z), N.less.snoc(r, Some{D.K.num(y)}), g) : R.Is(D.Rho.at(D.Rho.snoc(r, Some{D.K.num(y)}), i), D.K.num(z))}
  T.tab.set(Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.prim{p, Dr.Sym.nam{i}, Dr.Sym.nam{i}}, Dr.Sort.num{Nt.Prim.num(p)}, Some{i}}), x, env, D.Rho.snoc(r, Some{D.K.num(y)}),
    T.tab.add(t, x, env, r, h, Dr.Ent{None{}, Dr.Node.prim{p, Dr.Sym.nam{i}, Dr.Sym.nam{i}}, Dr.Sort.num{Nt.Prim.num(p)}, Some{i}}, D.K.num(y), prim.ent(x, D.Rho.length(r), env, D.Rho.snoc(r, Some{D.K.num(y)}), i, p, Nt.Prim.num(p), z, y, g2, e, f, fw)),
    i, Dr.Ent.with(e0, Dr.Node.view{k, [Dr.Tab.next(t)]}), D.K.num(z), g2,
    view.ent(e0, x, i, env, r, D.Rho.snoc(r, Some{D.K.num(y)}), N.less.snoc(r, Some{D.K.num(y)}), D.K.num(z), ke, cl, k, [Dr.Tab.next(t)], D.K.one(D.K.num(y)),
      Sy.syms.one(Dr.Tab.next(t), R.Cx.defs(x), D.Rho.snoc(r, Some{D.K.num(y)}), D.K.num(y), Na.next.den(t, x, env, r, h, D.K.num(y))), w))

def few.word(y: Nt.Number, +n: Nat, -x: R.Cx, -i: Nat, h: Nu.Of(y, Nt.Num.word{n})) -> R.Few(y, x, i):
  Nu.word.use(n, y, h, z => R.Few(z, x, i), w => Unit{})

# The bits of a Word
# ------------------

def bool.den(c: Bool, -kd: List<&2, Cd.Def>, -r: D.Rho()) -> R.Is(D.Sym.den(kd, r, R.K.pick(c, Dr.Sym.bool(True{}), Dr.Sym.bool(False{}))), D.K.bool(c)):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# The act
# -------

# the number z is the constant z0
def same.tab(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +i: Nat, +z: Nt.Number, +g: R.Is(D.Rho.at(r, i), D.K.num(z)), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, D.K.num(z)), +u: Fl.Val, d: R.Is(D.Imm.den(R.Cx.defs(x), u), D.K.num(z))) ->
  R.TabOk(Dr.Tab.set(t, i, Dr.Ent.known(e0, u)), x, env, r):
  T.tab.set(t, x, env, r, h, i, Dr.Ent.known(e0, u), D.K.num(z), g, En.known.ok(e0, u, x, i, env, r, D.K.num(z), ke, d, S.num.data(z)))

# go on with s2, or build the name i first
def once.ok(e0: Dr.Ent, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +i: Nat, k: R.Named(r, i), +s2: Dr.St, g: R.Right(s2, x, env)) -> R.Act.is(Dr.St.once(e0, s, i, s2), x, env):
  match e0:
    case Dr.Ent{Some{_}, _, _, _}:
      g
    case Dr.Ent{None{}, _, _, _}:
      Ac.task.act(s, x, env, r, n, h, i, k)

# look into the number z of the name i, whose entry is e0
def num.ok(u: Nt.Num, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +z: Nt.Number, +g: R.Is(D.Rho.at(r, i), D.K.num(z)), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, D.K.num(z)), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +fz: Nu.Of(z, u), +sz: R.Stored(Ac.Ent.at(e0), env, z), +fw: R.Few(z, x, i),
  +m1: Cd.Code) -> R.Act.is(Dr.St.case.num(u, Sp.at(c, e, fs, t, o), i, e0, t, m1), x, env):
  match u:
    case Nt.Num.nat{}:
      Nu.nat.use(z, fz, w => @g: R.Is(D.Rho.at(r, i), D.K.num(w)) -> R.EntOk(e0, x, i, env, r, D.K.num(w)) -> R.Stored(Ac.Ent.at(e0), env, w) -> R.Few(w, x, i) -> R.Act.is(Dr.St.case.num(u, Sp.at(c, e, fs, t, o), i, e0, t, m1), x, env),
        +q => +g => +ke => +sz => +fw => Ac.use.ok(e0, Sp.at(c, e, fs, t, o), i, a => Dr.Act.test(Dr.Fork.test{Nt.Rel.eq{}, a, Fl.Atom.imm{Fl.Val.nat{0n}}}, Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.nat{0n}))), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.field(t, i, e0, Nt.Name.succ(), Nt.Prim.nat_pred{})), m1), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), (D.K.nat(q), g), a => p => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{Fl.Val.nat{q}}, (%p : R.Stored(_, env, Nt.Number.nat{q}); sz)) : R.Way.is(R.Way.test(Fl.Rel.maybe(Nt.Rel.eq{}, _, Some{Fl.Val.nat{0n}}), env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.nat{0n})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.field(t, i, e0, Nt.Name.succ(), Nt.Prim.nat_pred{})))); By.nat(q, q2 => @+g2: R.Is(D.Rho.at(r, i), D.K.nat(q2)) -> @+ke2: R.EntOk(e0, x, i, env, r, D.K.nat(q2)) -> @+fw2: R.Few(Nt.Number.nat{q2}, x, i) -> R.Way.is(R.Way.test(Fl.Rel.run(Nt.Rel.eq{}, Fl.Val.nat{q2}, Fl.Val.nat{0n}), env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.nat{0n})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.field(t, i, e0, Nt.Name.succ(), Nt.Prim.nat_pred{})))), +g2 => +ke2 => +fw2 => Mk.mark.ok(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.nat{0n}))), x, env, Pl.names.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.nat{0n})), env, same.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, Nt.Number.nat{0n}, g2, e0, ke2, Fl.Val.nat{0n}, {==}))), +p2 => +g2 => +ke2 => +fw2 => Mk.mark.ok(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.field(t, i, e0, Nt.Name.succ(), Nt.Prim.nat_pred{})), x, env, Pl.names(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.field(t, i, e0, Nt.Name.succ(), Nt.Prim.nat_pred{}), env, D.Rho.snoc(r, Some{D.K.nat(p2)}), Na.grown.snoc(r, Some{D.K.nat(p2)}), field.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, Nt.Number.nat{1n+p2}, g2, e0, ke2, cl, Nt.Name.succ(), Nt.Prim.nat_pred{}, Nt.Number.nat{p2}, {==}, {==}, {\{Tuple: +w2 => \{Tuple: e2 => g3 => (w2, (e2, Li.le([w2, Nat.double(p2), Nat.double(i), Nat.double(D.Rho.length(r))], [Li.F{Li.P{Li.C{2n}, Li.V{1n}}, Li.P{Li.V{0n}, Li.V{2n}}}, Li.F{Li.P{Li.C{2n}, Li.V{2n}}, Li.V{3n}}], Li.V{1n}, Li.P{Li.V{0n}, Li.V{3n}}, (g3, Ns.double.lt(i, D.Rho.length(r), N.length.at(r, i, D.K.nat(1n+p2), g2)), {==})))); \{}}; \{}} : @h2: R.Few(Nt.Number.nat{1n+p2}, x, i) -> R.Few(Nt.Number.nat{p2}, x, D.Rho.length(r))}(fw2), (Cd.Val.tup{Bk.Quan.Q1{}, D.K.nat(p2), Cd.Val.lab{Pg.Program.name.unit()}}, ({==}, {==}))))))(g)(ke)(fw))))(g, ke, sz, fw)
    case Nt.Num.u32{}:
      Ki.sig.use(Nt.Number, y => R.TabOk(Dr.Tab.field(t, i, e0, Nt.Name.u32(), Nt.Prim.u32_word{}), x, env, D.Rho.snoc(r, Some{D.K.num(y)})), R.Act.is(Dr.St.case.num(Nt.Num.u32{}, Sp.at(c, e, fs, t, o), i, e0, t, m1), x, env), {\{Tuple: +y2 => \{Tuple: +e22 => \{Tuple: +f2 => w3 => (y2, field.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, z, g, e0, ke, cl, Nt.Name.u32(), Nt.Prim.u32_word{}, y2, e22, f2, few.word(y2, 32n, x, D.Rho.length(r), f2), w3)); \{}}; \{}}; \{}} : @q4: Nu.Field(Nt.Prim.u32_word{}, Nt.Name.u32(), z) -> Sigma<&2, &2, Nt.Number, y3 => R.TabOk(Dr.Tab.field(t, i, e0, Nt.Name.u32(), Nt.Prim.u32_word{}), x, env, D.Rho.snoc(r, Some{D.K.num(y3)}))>}(Nu.u32.view(z, fz)), y => tb => once.ok(e0, Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (D.K.num(z), g), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.field(t, i, e0, Nt.Name.u32(), Nt.Prim.u32_word{})), Pl.names(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.field(t, i, e0, Nt.Name.u32(), Nt.Prim.u32_word{}), env, D.Rho.snoc(r, Some{D.K.num(y)}), Na.grown.snoc(r, Some{D.K.num(y)}), tb)))
    case Nt.Num.word{0n}:
      Pl.names.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.word{0n, WNil{}})), env,
        same.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, z, g, e0, ke, Fl.Val.word{0n, WNil{}}, (%Equal.sym(Nt.Number, z, Nt.Number.word{0n, WNil{}}, Nu.word.is_empty(z, fz)) : R.Is(D.Imm.den(R.Cx.defs(x), Fl.Val.word{0n, WNil{}}), D.K.num(_)); {==})))
    case Nt.Num.word{1n+(+l)}:
      {\{Tuple: +b => \{Tuple: +y4 => \{Tuple: +e1 => \{Tuple: +e23 => \{Tuple: +f => w4 => once.ok(e0, Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (D.K.num(z), g), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.bits(t, i, e0, l)), Pl.names(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.bits(t, i, e0, l), env, Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), Nb.snoc2.grown(r, D.K.bool(b), D.K.num(y4)), (+r1 = D.Rho.snoc(r, Some{D.K.bool(b)}); +l1 = {N.less.snoc(r, Some{D.K.bool(b)}) : L.Less(r, r1)}; +l2 = {N.less.snoc(r1, Some{D.K.num(y4)}) : L.Less(r1, Nb.snoc2(r, D.K.bool(b), D.K.num(y4)))}; +g1 = {L.less.at(r, r1, i, D.K.num(z), l1, g) : R.Is(D.Rho.at(r1, i), D.K.num(z))}; +g22 = {L.less.at(r1, Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), i, D.K.num(z), l2, g1) : R.Is(D.Rho.at(Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), i), D.K.num(z))}; T.tab.set(Dr.Tab.add(Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.pick{Nt.Rel.bit{}, Dr.Sym.nam{i}, Dr.Sym.nam{i}, Dr.Sym.bool(True{}), Dr.Sym.bool(False{})}, Dr.Sort.data{}, Some{i}}), Dr.Ent{None{}, Dr.Node.prim{Nt.Prim.word_tail{l}, Dr.Sym.nam{i}, Dr.Sym.nam{i}}, Dr.Sort.num{Nt.Num.word{l}}, Some{i}}), x, env, Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), T.tab.add(Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.pick{Nt.Rel.bit{}, Dr.Sym.nam{i}, Dr.Sym.nam{i}, Dr.Sym.bool(True{}), Dr.Sym.bool(False{})}, Dr.Sort.data{}, Some{i}}), x, env, r1, T.tab.add(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Dr.Ent{None{}, Dr.Node.pick{Nt.Rel.bit{}, Dr.Sym.nam{i}, Dr.Sym.nam{i}, Dr.Sym.bool(True{}), Dr.Sym.bool(False{})}, Dr.Sort.data{}, Some{i}}, D.K.bool(b), ({==}, (Unit{}, ((z, (z, (b, (g1, (g1, (e1, (bool.den(b, R.Cx.defs(x), r1), ({==}, (D.K.bool(Bool.not(b)), bool.den(Bool.not(b), R.Cx.defs(x), r1)))))))))), ({==}, ((D.K.num(z), g1), Unit{})))))), Dr.Ent{None{}, Dr.Node.prim{Nt.Prim.word_tail{l}, Dr.Sym.nam{i}, Dr.Sym.nam{i}}, Dr.Sort.num{Nt.Num.word{l}}, Some{i}}, D.K.num(y4), prim.ent(x, D.Rho.length(r1), env, Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), i, Nt.Prim.word_tail{l}, Nt.Num.word{l}, z, y4, g22, e23, f, few.word(y4, l, x, D.Rho.length(r1), f))), i, Dr.Ent.with(e0, Dr.Node.view{Pg.Program.name.wcon(), [Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}]}), D.K.num(z), g22, view.ent(e0, x, i, env, r, Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), L.less.trans(r, r1, Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), l1, l2), D.K.num(z), ke, cl, Pg.Program.name.wcon(), [Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}], Cd.Val.con{D.K.bool(b), D.K.one(D.K.num(y4))}, (%Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), Na.names.of(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp))) : R.Is(D.Syms.den(R.Cx.defs(x), Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), [Dr.Sym.nam{_}, Dr.Sym.nam{1n+_}]), Cd.Val.con{D.K.bool(b), D.K.one(D.K.num(y4))}); Sy.syms.two(Dr.Sym.nam{D.Rho.length(r)}, Dr.Sym.nam{1n+D.Rho.length(r)}, R.Cx.defs(x), Nb.snoc2(r, D.K.bool(b), D.K.num(y4)), D.K.bool(b), D.K.num(y4), Nb.snoc2.fst(r, D.K.bool(b), D.K.num(y4)), Nb.snoc2.snd(r, D.K.bool(b), D.K.num(y4)))), w4))))); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Nu.Bits(l, z) -> R.Act.is(Dr.St.case.num(Nt.Num.word{1n+l}, Sp.at(c, e, fs, t, o), i, e0, t, m1), x, env)}(Nu.word.view(l, z, fz))
