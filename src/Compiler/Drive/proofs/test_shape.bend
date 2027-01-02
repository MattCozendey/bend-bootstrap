# Drive, tests: a label that is the first component of a normal form
# ==================================================================
#
# Dr.St.shape: the code asks for the whole constructor at once. Its label is then known,
# and so are its fields and what follows the label.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./tab_less.bend as L
import ./code_st.bend as St
import ./code_step.bend as Sp
import ./code_act.bend as Ac
import ./name_op.bend as O
import ./test_fields.bend as Fd
import ./test_ent.bend as En
import ./test_mark.bend as Mk
import ./test_hit.bend as Hi
import ./test_spot.bend as Pl
import ./test_step.bend as Ts
import ./test_arm.bend as Am
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./name_pair.bend as Sname_p
import ../../Naive/proofs/terms.bend as Te
import ./terms.bend as Te2

# The pair
# --------


def Tup.fst(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, a, _}:
      a
    case _:
      Cd.Val.nil{}

def Tup.snd(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, _, b}:
      b
    case _:
      Cd.Val.nil{}

# the first component of a constructor is its label
def view.label(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, -j: List<&2, Word(8n)>, -u: Cd.Val, h: {R.K.view(Cd.Val.tup{q, a, b}) == Some{R.Ctor{j, u}} : Maybe<&2, R.Ctor>}) -> K1.P2({a == Cd.Val.lab{j} : Cd.Val}, {b == u : Cd.Val}):
  Fd.view.use(Cd.Val.tup{q, a, b}, j, u, w => K1.P2({Tup.fst(w) == Cd.Val.lab{j} : Cd.Val}, {Tup.snd(w) == u : Cd.Val}), h, p => d => ({==}, {==}))

# no fields: the label ()
def unit.of(b: Cd.Val, h: R.Is(Cd.Val.fields.end(Cd.Val.is_unit(b)), Cd.Val.nil{})) -> {b == Te2.lab.unit() : Cd.Val}:
  match b:
    case Cd.Val.lab{+k}:
      By.bool.of(Te.is_eq.unit(k), ok => @h2: R.Is(Cd.Val.fields.end(ok), Cd.Val.nil{}) -> {Cd.Val.lab{k} == Te2.lab.unit() : Cd.Val}, e => h2 => (%K.name.eq(k, Cd.Name.unit(), e) : {Cd.Val.lab{k} == Cd.Val.lab{_} : Cd.Val}; {==}), e => h2 => K.no.use({Cd.Val.lab{k} == Te2.lab.unit() : Cd.Val}, Cd.Val.nil{}, h2))(h)
    case Cd.Val.rfl{}:
      K.no.use({b == Te2.lab.unit() : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.opq{}:
      K.no.use({b == Te2.lab.unit() : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.tup{+q, +a, +c}:
      K.no.use({b == Te2.lab.unit() : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.fun{+d, +f, +vs}:
      K.no.use({b == Te2.lab.unit() : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.exp{+f, +vs}:
      K.no.use({b == Te2.lab.unit() : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.pap{+k, +d, +vs}:
      K.no.use({b == Te2.lab.unit() : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.nil{}:
      K.no.use({b == Te2.lab.unit() : Cd.Val}, b, h)
    case Cd.Val.con{+a, +c}:
      K.no.use({b == Te2.lab.unit() : Cd.Val}, Cd.Val.nil{}, h)

# s: the state that goes on when the label is k
def shaped.ok(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +b: Cd.Val, +dq: K1.No(Cd.Quan.is_dead(q)),
  +gx: R.Is(D.Rho.at(r, x0), Te2.tup.lab(q, k, b)), +gy: R.Is(D.Rho.at(r, y0), Cd.Val.lab{k}), +gz: R.Is(D.Rho.at(r, z0), b),
  +w: Fl.Val, +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +vs: Fl.Val, +ys: Cd.Val, +e1: {Fl.Val.view(w) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, +d: S.Is(R.Cx.env(x), vs, ys), +wv: R.View(Te2.tup.lab(q, k, b), k, Fl.Val.length(vs), ys)) ->
  R.Right(Dr.St.shaped(s, Fl.Atom.loc{j0}, k, x0, y0, z0, Fl.Val.length(vs)), x, Fl.Val.append(env, vs)):
  +t11 = Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k})
  +t10 = D.Env.defs(R.Cx.env(x))
  +t9 = Dr.Tab.hit.of(Fl.Val.length(vs), Dr.St.tab(s), Fl.Atom.loc{j0}, x0, k, Dr.Tab.at(Dr.St.tab(s), x0), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s))))
  +t6 = Dr.Tab.set(t9, y0, t11)
  +t5 = Fl.Val.append(env, vs)
  +t4 = Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))
  +t3 = Te2.tup.lab(q, k, b)
  +t2 = Hi.Hit.rho(r, k, ys)
  +t1 = Dr.Tab.at(Dr.St.tab(s), x0)
  +t8 = Dr.Ent.sort(t1)
  +t7 = Dr.Tail.ent(x0, t4, Dr.Sort.part(t8))
  +tb = {O.tab.of(s, x, env, r, n, h) : R.TabOk(Dr.St.tab(s), x, env, r)}
  +ke = {T.tab.at(Dr.St.tab(s), x, env, r, tb, x0, t3, gx) : R.EntOk(t1, x, x0, env, r, t3)}
  (t2, (n, T.st.names(s, x, env, r, n, h, Dr.Tab.set(t6, z0,
      t7), t5, t2, Hi.hit.grown(r, k, ys),
    (+cv = {En.ent.clean(t1, x, x0, env, r, t3, ke) : K1.Yes(Bool.and(True{}, Ks.Val.is_clean(b)))}; +dv = {Hi.sort.datas(t8, Ac.Ent.at(t1), x, x0, env, t3, En.ent.sorted(t1, x, x0, env, r, t3, ke)) : Fd.Datas(t8, t3)}; +l = {L.less.grown(r, t2, Hi.hit.grown(r, k, ys)) : L.Less(r, t2)}; K1.both(R.TabOk(t9, x, t5, t2), R.Is(D.Syms.den(R.Cx.defs(x), t2, t4), ys), R.TabOk(Dr.Tab.set(t6, z0, t7), x, t5, t2), Hi.hit.tab(Dr.St.tab(s), x, env, r, tb, x0, t3, gx, t1, ke, {\{Dr.Node.fun: d0 => f0 => vs0 => h3 => K.map.use(D.Syms.den(t10, r, vs0), z2 => Cd.Val.fun{d0, f0, z2}, w2 => K1.Yes(R.K.is_pair(w2)) -> K1.No(True{}), t3, h3, zs => p => d22 => K1.ff(K1.No(True{}), d22))({==}); \{Dr.Node.pap: k0 => d0 => p0 => h3 => K.map.use(D.Sym.den(t10, r, p0), z2 => Cd.Val.pap{k0, d0, z2}, w2 => K1.Yes(R.K.is_pair(w2)) -> K1.No(True{}), t3, h3, zs => p => d22 => K1.ff(K1.No(True{}), d22))({==}); \{Dr.Node.exp: f0 => vs0 => h3 => K.map.use(D.Syms.den(t10, r, vs0), z2 => Cd.Val.exp{f0, z2}, w2 => K1.Yes(R.K.is_pair(w2)) -> K1.No(True{}), t3, h3, zs => p => d22 => K1.ff(K1.No(True{}), d22))({==}); \{Dr.Node.any: h3 => {==}; \{Dr.Node.tup: _ => _ => _ => h3 => {==}; \{Dr.Node.row: _ => h3 => {==}; \{Dr.Node.ctor: _ => _ => h3 => {==}; \{Dr.Node.norm: _ => h3 => {==}; \{Dr.Node.view: _ => _ => h3 => {==}; \{Dr.Node.two: _ => _ => _ => h3 => {==}; \{Dr.Node.part: _ => _ => _ => h3 => {==}; \{Dr.Node.rest: _ => _ => h3 => {==}; \{Dr.Node.tail: _ => _ => _ => h3 => {==}; \{Dr.Node.open: _ => h3 => {==}; \{Dr.Node.prim: _ => _ => _ => h3 => {==}; \{Dr.Node.pick: _ => _ => _ => _ => _ => h3 => {==}; \{}}}}}}}}}}}}}}}}} : @nd2: Dr.Node -> @h3: R.Known(nd2, R.Cx.env(x), env, r, t3) -> K1.No(R.Node.is_closure(nd2))}(Dr.Ent.node(t1), En.ent.known(t1, x, x0, env, r, t3, ke)), j0, k, vs, ys, d, wv, Am.norm.at(env, j0, w, R.Cx.env(x), t3, k, vs, ys, pw, e1, d, wv, cv)), tb1 => ss => T.tab.set(t6, x, t5, t2, T.tab.set(t9, x, t5, t2, tb1, y0, t11, Cd.Val.lab{k}, L.less.at(r, t2, y0, Cd.Val.lab{k}, l, gy), En.known.of(None{}, Fl.Val.lab{k}, x, y0, t5, t2, Cd.Val.lab{k}, {==}, {==}, {==}, Unit{})), z0, t7, b, L.less.at(r, t2, z0, b, l, gz), {\{Nil: s2 => f2 => (+e2 = {unit.of(b, (%Equal.sym(Cd.Val, Cd.Val.nil{}, ys, K1.some.inj(Cd.Val, Cd.Val.nil{}, ys, s2)) : R.Is(Cd.Val.fields.end(Cd.Val.is_unit(b)), _); f2)) : {b == Te2.lab.unit() : Cd.Val}}; %Equal.sym(Cd.Val, b, Te2.lab.unit(), e2) : R.EntOk(Dr.Ent{Some{Fl.Atom.imm{Fl.Val.lab{Pg.Program.name.unit()}}}, Dr.Node.any{}, Dr.Sort.data{}, None{}}, x, z0, t5, t2, _); En.known.of(None{}, Fl.Val.lab{Pg.Program.name.unit()}, x, z0, t5, t2, Te2.lab.unit(), {==}, {==}, {==}, Unit{})); \{Con: _ => _ => s2 => f2 => (K1.and.r(True{}, Ks.Val.is_clean(b), cv), (Unit{}, (((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(t2, x0), Some{t3}, L.less.at(r, t2, x0, t3, l, gx)) : R.Is(R.K.rest(0n, _), b); {\{Bk.Quan.Q0: d2 => K1.ft(R.Is(None{}, b), d2); \{Bk.Quan.Q1: d2 => {==}; \{Bk.Quan.Q2: d2 => {==}; \{}}}} : @q2: Bk.Quan -> @d2: K1.No(Cd.Quan.is_dead(q2)) -> R.Is(R.K.live(Te2.tup.lab(q2, k, b)), b)}(q, dq)), (ys, (s2, f2))), (Fd.part.sorted(t8, None{}, x, z0, t5, b, Fd.datas.map(t8, t3, b, dv, z => K1.and.r(Bool.or(Cd.Quan.is_dead(q), True{}), Cd.Val.is_data(b), z))), (Unit{}, Unit{}))))); \{}}} : @as2: List<&2, Dr.Sym> -> @s2: R.Is(D.Syms.den(R.Cx.defs(x), t2, as2), ys) -> @f2: R.Is(Cd.Val.fields(List.length(&2, Dr.Sym, as2), b), ys) -> R.EntOk(Dr.Tail.ent(x0, as2, Dr.Sort.part(t8)), x, z0, t5, t2, b)}(t4, ss, (%Equal.sym(Nat, List.length(&2, Dr.Sym, t4), Fl.Val.length(vs), Hi.nams.length(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))) : R.Is(Cd.Val.fields(_, b), ys); {\{Tuple: +u => \{Tuple: e => f => (%Equal.sym(Cd.Val, b, u, K1.p2.snd({Cd.Val.lab{k} == Cd.Val.lab{k} : Cd.Val}, {b == u : Cd.Val}, view.label(q, Cd.Val.lab{k}, b, k, u, e))) : R.Is(Cd.Val.fields(Fl.Val.length(vs), _), ys); f); \{}}; \{}} : @h2: R.View(t3, k, Fl.Val.length(vs), ys) -> R.Is(Cd.Val.fields(Fl.Val.length(vs), b), ys)}(wv)))))))))

# The ways of the test
# --------------------

# K is at the mat of the value v
def Matting(-x: R.Cx, -n: Nat, -v: Cd.Val, -k: List<&2, Word(8n)>, -h1: Cd.Code, -m1: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>) -> Data:
  {R.Cx.at(x, 1n+n) == Cd.Step.mat(v, k, h1, m1, xs, gs) : Cd.Step}

def view.fst(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, -j: List<&2, Word(8n)>, -l: Nat, -ys: Cd.Val, h: R.View(Cd.Val.tup{q, a, b}, j, l, ys)) -> {a == Cd.Val.lab{j} : Cd.Val}:
  (+u, p) = h
  (e, _) = p
  K1.p2.fst({a == Cd.Val.lab{j} : Cd.Val}, {b == u : Cd.Val}, view.label(q, a, b, j, u, e))

def shape.view(+w: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: K1.No(Cd.Quan.is_dead(q)), +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs),
  nw: Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, ys => K1.P3({Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, R.is.den(x, vs, ys), R.View(Cd.Val.tup{q, a, b}, j, Fl.Val.length(vs), ys))>>>) ->
  R.Shape.view(Fl.Val.view(w), x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match nw:
    case (+j, (+vs, (+ys, (+e1, (+d, wv_c))))):
      +t4 = Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp)
      +t3 = Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)
      +t1 = Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t))
      +wv = {wv_c : Sigma<&2, &2, Cd.Val, t => Sigma<&2, &2, {R.K.view(Cd.Val.tup{q, a, b}) == Some{R.Ctor{j, t}} : Maybe<&2, R.Ctor>}, _ => {Cd.Val.fields(Fl.Val.length(vs), t) == Some{ys} : Maybe<&2, Cd.Val>}>>}
      +t2 = view.fst(q, a, b, j, Fl.Val.length(vs), ys, wv)
      %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(w), Some{Fl.View{j, vs}}, e1) : R.Shape.view(_, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, t1, Dr.St.mark.if(one, t3))
      By.bool.of(Sd.Name.is_eq(j, k), same => R.Shape.hit(same, x, env, vs, Fl.Atom.loc{j0}, k, x0, y0, z0, t1, Dr.St.mark.if(one, t3)), +es => (+ek = {Equal.trans(Cd.Val, a, Cd.Val.lab{j}, Cd.Val.lab{k}, t2, (%K.name.eq(j, k, es) : {Cd.Val.lab{j} == Cd.Val.lab{_} : Cd.Val}; {==})) : {a == Cd.Val.lab{k} : Cd.Val}}; shaped.ok(t1, x, env, r, 1n+n, Mk.mark.at(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t), x, env, r, 1n+n, St.go.at(c, e, fs, t, o, x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), h1, e, t, env, r, Sname_p.grown.refl(r), Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), gs, Pl.Spot.fs(c, e, fs, t, o, x, env, r, n, xs, gs, sp), xs, t4, (%Ts.mat.hit(a, j, k, h1, m1, xs, gs, t2, es) : {R.Cx.at(x, 1n+n) == _ : Cd.Step}; kk))), j0, k, x0, y0, z0, q, b, dq, (%ek : R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, _, b}); gx), (%ek : R.Is(D.Rho.at(r, y0), _); gy), gz, w, pw, vs, ys, (%K.name.eq(j, k, es) : {Fl.Val.view(w) == Some{Fl.View{_, vs}} : Maybe<&2, Fl.View>}; e1), d, (%K.name.eq(j, k, es) : R.View(Te2.tup.lab(q, k, b), _, Fl.Val.length(vs), ys); (%ek : R.View(Cd.Val.tup{q, _, b}, j, Fl.Val.length(vs), ys); wv)))), es => Mk.mark.ok(one, t3, x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, t4, (%Ts.mat.miss(a, j, k, h1, m1, xs, gs, t2, es) : {R.Cx.at(x, 1n+n) == _ : Cd.Step}; kk))))

# ask for the label of the name y0, which is the first component of the pair of the name x0
def shape.ok(ex: Dr.Ent, plain: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: K1.No(Cd.Quan.is_dead(q)), +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +ke: R.EntOk(ex, x, x0, env, r, Cd.Val.tup{q, a, b}), +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs), +ep: {plain == R.Cx.plain(x) : Bool}) ->
  R.Act.is(Dr.St.shape(ex, plain, Sp.at(c, e, fs, t, o), x0, y0, z0, k, h1, m1, e), x, env):
  match ex plain:
    case Dr.Ent{+at, Dr.Node.norm{+a0}, +so, +up} True{}:
      +t4 = Sp.at(c, e, fs, t, o)
      -t3 = Sp.if.is_stuck(m1, c, e, fs, t, o)
      +t1 = Dr.Code.is_stuck(m1)
      -t2 = Dr.St.mark.if(t1, Dr.St.go(t4, h1, e, t))
      Ac.emit.ok(t4, u => Dr.Act.shape{a0, k, x0, y0, z0, t2, t3, Dr.St.task(t4, y0)}, x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
        {\{Fl.Atom.imm: w372 => kn2 => Empty.absurd(R.Act.is(Dr.Act.shape{Fl.Atom.imm{w372}, k, x0, y0, z0, t2, t3, Dr.St.task(t4, y0)}, x, env), kn2); \{Fl.Atom.loc: +j0 => \{Tuple: +w => \{Tuple: +pw => nw => (Equal.sym(Bool, plain, R.Cx.plain(x), ep), ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, j0), Some{w}, pw) : R.Shape.is(_, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, t2, t3); {\{Fl.Val.odd: +j => pw2 => \{Tuple: +u2 => \{Tuple: ev => _ => By.bool.of(Sd.Name.is_eq(j, k), same => K1.Data.if(same, Unit, R.Right(t3, x, env)), +es => Unit{}, es => Mk.mark.ok(t1, Dr.St.go(t4, m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), (%Ts.mat.miss(a, j, k, h1, m1, xs, gs, K1.p2.fst({a == Cd.Val.lab{j} : Cd.Val}, {b == u2 : Cd.Val}, view.label(q, a, b, j, u2, ev)), es) : {R.Cx.at(x, 1n+n) == _ : Cd.Step}; kk)))); \{}}; \{}}; \{Fl.Val.lab: w356 => pw2 => nw2 => shape.view(Fl.Val.lab{w356}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.rfl: pw2 => nw2 => shape.view(Fl.Val.rfl{}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.opq: pw2 => nw2 => shape.view(Fl.Val.opq{}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.tup: w357 => w358 => w359 => pw2 => nw2 => shape.view(Fl.Val.tup{w357, w358, w359}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.ctor: w360 => w361 => pw2 => nw2 => shape.view(Fl.Val.ctor{w360, w361}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.nat: w362 => pw2 => nw2 => shape.view(Fl.Val.nat{w362}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.u32: w363 => pw2 => nw2 => shape.view(Fl.Val.u32{w363}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.word: w364 => w365 => pw2 => nw2 => shape.view(Fl.Val.word{w364, w365}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.fun: w366 => w367 => pw2 => nw2 => shape.view(Fl.Val.fun{w366, w367}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.exp: w368 => w369 => pw2 => nw2 => shape.view(Fl.Val.exp{w368, w369}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.nil: pw2 => nw2 => shape.view(Fl.Val.nil{}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.con: w370 => w371 => pw2 => nw2 => shape.view(Fl.Val.con{w370, w371}, t1, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{}}}}}}}}}}}}}} : @+w2: Fl.Val -> @+pw2: {Fl.Val.at(env, j0) == Some{w2} : Maybe<&2, Fl.Val>} -> @nw2: R.Norm(w2, R.Cx.env(x), Cd.Val.tup{q, a, b}) -> R.Shape.is(Some{w2}, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, t2, t3)}(w, pw, nw)), (r, (n, T.st.task(t4, x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy)))))); \{}}; \{}}; \{}}} : @a02: Fl.Atom -> @kn2: R.Known(Dr.Node.norm{a02}, R.Cx.env(x), env, r, Cd.Val.tup{q, a, b}) -> R.Act.is(Dr.Act.shape{a02, k, x0, y0, z0, t2, t3, Dr.St.task(t4, y0)}, x, env)}(a0, En.ent.known(ex, x, x0, env, r, Cd.Val.tup{q, a, b}, ke)))
    case Dr.Ent{_, Dr.Node.norm{_}, _, _} False{}:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.any{}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.tup{_, _, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.row{_}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.ctor{_, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.view{_, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.two{_, _, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.fun{_, _, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.pap{_, _, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.exp{_, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.part{_, _, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.rest{_, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.tail{_, _, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.open{_}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.prim{_, _, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
    case Dr.Ent{_, Dr.Node.pick{_, _, _, _, _}, _, _} _:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))
