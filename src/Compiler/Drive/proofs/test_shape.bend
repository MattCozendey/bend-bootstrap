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
import ./code_kit.bend as Ki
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
def view.label(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, -j: List<&2, Word(8n)>, -u: Cd.Val, h: {R.K.view(Cd.Val.tup{q, a, b}) == Some{R.Ctor{j, u}} : Maybe<&2, R.Ctor>}) -> R.P2({a == Cd.Val.lab{j} : Cd.Val}, {b == u : Cd.Val}):
  Fd.view.use(Cd.Val.tup{q, a, b}, j, u, w => R.P2({Tup.fst(w) == Cd.Val.lab{j} : Cd.Val}, {Tup.snd(w) == u : Cd.Val}), h, p => d => ({==}, {==}))

# no fields: the label ()
def unit.of(b: Cd.Val, h: R.Is(Cd.Val.fields.end(Cd.Val.is_unit(b)), Cd.Val.nil{})) -> {b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}:
  match b:
    case Cd.Val.lab{+k}:
      By.bool.of(Sd.Name.is_eq(k, Cd.Name.unit()), ok => @h2: R.Is(Cd.Val.fields.end(ok), Cd.Val.nil{}) -> {Cd.Val.lab{k} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, e => h2 => Equal.cong(List<&2, Word(8n)>, Cd.Val, j => Cd.Val.lab{j}, k, Cd.Name.unit(), K.name.eq(k, Cd.Name.unit(), e)), e => h2 => K.no.use({Cd.Val.lab{k} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h2))(h)
    case Cd.Val.rfl{}:
      K.no.use({b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.opq{}:
      K.no.use({b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.tup{+q, +a, +c}:
      K.no.use({b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.fun{+d, +f, +vs}:
      K.no.use({b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.exp{+f, +vs}:
      K.no.use({b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.pap{+k, +d, +vs}:
      K.no.use({b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.nil{}:
      K.no.use({b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, b, h)
    case Cd.Val.con{+a, +c}:
      K.no.use({b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)

# s: the state that goes on when the label is k
def shaped.ok(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool},
  +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, Cd.Val.lab{k}, b}), +gy: R.Is(D.Rho.at(r, y0), Cd.Val.lab{k}), +gz: R.Is(D.Rho.at(r, z0), b),
  +w: Fl.Val, +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +vs: Fl.Val, +ys: Cd.Val, +e1: {Fl.Val.view(w) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, +d: S.Is(R.Cx.env(x), vs, ys), +wv: R.View(Cd.Val.tup{q, Cd.Val.lab{k}, b}, k, Fl.Val.length(vs), ys)) ->
  R.Right(Dr.St.shaped(s, Fl.Atom.loc{j0}, k, x0, y0, z0, Fl.Val.length(vs)), x, Fl.Val.append(env, vs)):
  +tb = {O.tab.of(s, x, env, r, n, h) : R.TabOk(Dr.St.tab(s), x, env, r)}
  +ke = {T.tab.at(Dr.St.tab(s), x, env, r, tb, x0, Cd.Val.tup{q, Cd.Val.lab{k}, b}, gx) : R.EntOk(Dr.Tab.at(Dr.St.tab(s), x0), x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b})}
  (Hi.Hit.rho(r, k, ys), (n, T.st.names(s, x, env, r, n, h, Dr.Tab.set(Dr.Tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), Dr.St.tab(s), Fl.Atom.loc{j0}, x0, k, Dr.Tab.at(Dr.St.tab(s), x0), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))), y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k})), z0,
      Dr.Tail.ent(x0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s))), Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0))))), Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), Hi.hit.grown(r, k, ys),
    (+cv = {En.ent.clean(Dr.Tab.at(Dr.St.tab(s), x0), x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}, ke) : R.True(Bool.and(True{}, Ks.Val.is_clean(b)))}; +dv = {Hi.sort.datas(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0)), Ac.Ent.at(Dr.Tab.at(Dr.St.tab(s), x0)), x, x0, env, Cd.Val.tup{q, Cd.Val.lab{k}, b}, En.ent.sorted(Dr.Tab.at(Dr.St.tab(s), x0), x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}, ke)) : Fd.Datas(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0)), Cd.Val.tup{q, Cd.Val.lab{k}, b})}; +l = {L.less.grown(r, Hi.Hit.rho(r, k, ys), Hi.hit.grown(r, k, ys)) : L.Less(r, Hi.Hit.rho(r, k, ys))}; Ki.p2.use(R.TabOk(Dr.Tab.hit.of(Fl.Val.length(vs), Dr.St.tab(s), Fl.Atom.loc{j0}, x0, k, Dr.Tab.at(Dr.St.tab(s), x0), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys)), R.Is(D.Syms.den(R.Cx.defs(x), Hi.Hit.rho(r, k, ys), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))), ys), R.TabOk(Dr.Tab.set(Dr.Tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), Dr.St.tab(s), Fl.Atom.loc{j0}, x0, k, Dr.Tab.at(Dr.St.tab(s), x0), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))), y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k})), z0, Dr.Tail.ent(x0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s))), Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0))))), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys)), Hi.hit.tab(Dr.St.tab(s), x, env, r, tb, x0, Cd.Val.tup{q, Cd.Val.lab{k}, b}, gx, Dr.Tab.at(Dr.St.tab(s), x0), ke, {\{Dr.Node.fun: +d0 => +f0 => +vs0 => h3 => K.map.use(D.Syms.den(D.Env.defs(R.Cx.env(x)), r, vs0), z2 => Cd.Val.fun{d0, f0, z2}, w2 => R.True(R.K.is_pair(w2)) -> {True{} == False{} : Bool}, Cd.Val.tup{q, Cd.Val.lab{k}, b}, h3, zs => p => d22 => K.ff({True{} == False{} : Bool}, d22))({==}); \{Dr.Node.pap: +k0 => +d0 => +p0 => h3 => K.map.use(D.Sym.den(D.Env.defs(R.Cx.env(x)), r, p0), z2 => Cd.Val.pap{k0, d0, z2}, w2 => R.True(R.K.is_pair(w2)) -> {True{} == False{} : Bool}, Cd.Val.tup{q, Cd.Val.lab{k}, b}, h3, zs => p => d22 => K.ff({True{} == False{} : Bool}, d22))({==}); \{Dr.Node.exp: +f0 => +vs0 => h3 => K.map.use(D.Syms.den(D.Env.defs(R.Cx.env(x)), r, vs0), z2 => Cd.Val.exp{f0, z2}, w2 => R.True(R.K.is_pair(w2)) -> {True{} == False{} : Bool}, Cd.Val.tup{q, Cd.Val.lab{k}, b}, h3, zs => p => d22 => K.ff({True{} == False{} : Bool}, d22))({==}); \{Dr.Node.any: h3 => {==}; \{Dr.Node.tup: _ => _ => _ => h3 => {==}; \{Dr.Node.row: _ => h3 => {==}; \{Dr.Node.ctor: _ => _ => h3 => {==}; \{Dr.Node.norm: _ => h3 => {==}; \{Dr.Node.view: _ => _ => h3 => {==}; \{Dr.Node.two: _ => _ => _ => h3 => {==}; \{Dr.Node.part: _ => _ => _ => h3 => {==}; \{Dr.Node.rest: _ => _ => h3 => {==}; \{Dr.Node.tail: _ => _ => _ => h3 => {==}; \{Dr.Node.open: _ => h3 => {==}; \{Dr.Node.prim: _ => _ => _ => h3 => {==}; \{Dr.Node.pick: _ => _ => _ => _ => _ => h3 => {==}; \{}}}}}}}}}}}}}}}}} : @nd2: Dr.Node -> @h3: R.Known(nd2, R.Cx.env(x), env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}) -> {R.Node.is_closure(nd2) == False{} : Bool}}(Dr.Ent.node(Dr.Tab.at(Dr.St.tab(s), x0)), En.ent.known(Dr.Tab.at(Dr.St.tab(s), x0), x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}, ke)), j0, k, vs, ys, d, wv, Am.norm.at(env, j0, w, R.Cx.env(x), Cd.Val.tup{q, Cd.Val.lab{k}, b}, k, vs, ys, pw, e1, d, wv, cv)), tb1 => ss => T.tab.set(Dr.Tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), Dr.St.tab(s), Fl.Atom.loc{j0}, x0, k, Dr.Tab.at(Dr.St.tab(s), x0), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))), y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k})), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), T.tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), Dr.St.tab(s), Fl.Atom.loc{j0}, x0, k, Dr.Tab.at(Dr.St.tab(s), x0), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), tb1, y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k}), Cd.Val.lab{k}, L.less.at(r, Hi.Hit.rho(r, k, ys), y0, Cd.Val.lab{k}, l, gy), En.known.of(None{}, Fl.Val.lab{k}, x, y0, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), Cd.Val.lab{k}, {==}, {==}, {==}, Unit{})), z0, Dr.Tail.ent(x0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s))), Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0)))), b, L.less.at(r, Hi.Hit.rho(r, k, ys), z0, b, l, gz), {\{Nil: s2 => f2 => (+e2 = {unit.of(b, (%Equal.sym(Cd.Val, Cd.Val.nil{}, ys, K.some.inj(Cd.Val, Cd.Val.nil{}, ys, s2)) : R.Is(Cd.Val.fields.end(Cd.Val.is_unit(b)), _); f2)) : {b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}}; %Equal.sym(Cd.Val, b, Cd.Val.lab{Pg.Program.name.unit()}, e2) : R.EntOk(Dr.Ent{Some{Fl.Atom.imm{Fl.Val.lab{Pg.Program.name.unit()}}}, Dr.Node.any{}, Dr.Sort.data{}, None{}}, x, z0, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), _); En.known.of(None{}, Fl.Val.lab{Pg.Program.name.unit()}, x, z0, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), Cd.Val.lab{Pg.Program.name.unit()}, {==}, {==}, {==}, Unit{})); \{Con: _ => _ => s2 => f2 => (K.and.r(True{}, Ks.Val.is_clean(b), cv), (Unit{}, (((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(Hi.Hit.rho(r, k, ys), x0), Some{Cd.Val.tup{q, Cd.Val.lab{k}, b}}, L.less.at(r, Hi.Hit.rho(r, k, ys), x0, Cd.Val.tup{q, Cd.Val.lab{k}, b}, l, gx)) : R.Is(R.K.rest(0n, _), b); {\{Bk.Quan.Q0: d2 => K.ft(R.Is(None{}, b), d2); \{Bk.Quan.Q1: d2 => {==}; \{Bk.Quan.Q2: d2 => {==}; \{}}}} : @q2: Bk.Quan -> @d2: {Cd.Quan.is_dead(q2) == False{} : Bool} -> R.Is(R.K.live(Cd.Val.tup{q2, Cd.Val.lab{k}, b}), b)}(q, dq)), (ys, (s2, f2))), (Fd.part.sorted(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0)), None{}, x, z0, Fl.Val.append(env, vs), b, Fd.datas.map(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0)), Cd.Val.tup{q, Cd.Val.lab{k}, b}, b, dv, z => K.and.r(Bool.or(Cd.Quan.is_dead(q), True{}), Cd.Val.is_data(b), z))), (Unit{}, Unit{}))))); \{}}} : @as2: List<&2, Dr.Sym> -> @s2: R.Is(D.Syms.den(R.Cx.defs(x), Hi.Hit.rho(r, k, ys), as2), ys) -> @f2: R.Is(Cd.Val.fields(List.length(&2, Dr.Sym, as2), b), ys) -> R.EntOk(Dr.Tail.ent(x0, as2, Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0)))), x, z0, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), b)}(Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s))), ss, (%Equal.sym(Nat, List.length(&2, Dr.Sym, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))), Fl.Val.length(vs), Hi.nams.length(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))) : R.Is(Cd.Val.fields(_, b), ys); {\{Tuple: +u => \{Tuple: e => f => (%Equal.sym(Cd.Val, b, u, Ki.snd({Cd.Val.lab{k} == Cd.Val.lab{k} : Cd.Val}, {b == u : Cd.Val}, view.label(q, Cd.Val.lab{k}, b, k, u, e))) : R.Is(Cd.Val.fields(Fl.Val.length(vs), _), ys); f); \{}}; \{}} : @h2: R.View(Cd.Val.tup{q, Cd.Val.lab{k}, b}, k, Fl.Val.length(vs), ys) -> R.Is(Cd.Val.fields(Fl.Val.length(vs), b), ys)}(wv)))))))))

# The ways of the test
# --------------------

# K is at the mat of the value v
def Matting(-x: R.Cx, -n: Nat, -v: Cd.Val, -k: List<&2, Word(8n)>, -h1: Cd.Code, -m1: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>) -> Data:
  {R.Cx.at(x, 1n+n) == Cd.Step.mat(v, k, h1, m1, xs, gs) : Cd.Step}

def view.fst(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, -j: List<&2, Word(8n)>, -l: Nat, -ys: Cd.Val, h: R.View(Cd.Val.tup{q, a, b}, j, l, ys)) -> {a == Cd.Val.lab{j} : Cd.Val}:
  (+u, p) = h
  (e, _) = p
  Ki.fst({a == Cd.Val.lab{j} : Cd.Val}, {b == u : Cd.Val}, view.label(q, a, b, j, u, e))

def shape.view(+w: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs),
  nw: Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, ys => R.P3({Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, R.Is(D.Val.den(R.Cx.env(x), vs), ys), R.View(Cd.Val.tup{q, a, b}, j, Fl.Val.length(vs), ys))>>>) ->
  R.Shape.view(Fl.Val.view(w), x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match nw:
    case (+j, (+vs, (+ys, (+e1, (+d, +wv))))):
      %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(w), Some{Fl.View{j, vs}}, e1) : R.Shape.view(_, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)))
      By.bool.of(Sd.Name.is_eq(j, k), same => R.Shape.hit(same, x, env, vs, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))), +es => (+ek = {Equal.trans(Cd.Val, a, Cd.Val.lab{j}, Cd.Val.lab{k}, view.fst(q, a, b, j, Fl.Val.length(vs), ys, wv), Equal.cong(List<&2, Word(8n)>, Cd.Val, i => Cd.Val.lab{i}, j, k, K.name.eq(j, k, es))) : {a == Cd.Val.lab{k} : Cd.Val}}; shaped.ok(Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), x, env, r, 1n+n, Mk.mark.at(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t), x, env, r, 1n+n, St.go.at(c, e, fs, t, o, x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), h1, e, t, env, r, St.grown.refl(r), Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), gs, Pl.Spot.fs(c, e, fs, t, o, x, env, r, n, xs, gs, sp), xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(a, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{h1, xs, gs}}, kk, Ts.mat.hit(a, j, k, h1, m1, xs, gs, view.fst(q, a, b, j, Fl.Val.length(vs), ys, wv), es)))), j0, k, x0, y0, z0, q, b, dq, (%ek : R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, _, b}); gx), (%ek : R.Is(D.Rho.at(r, y0), _); gy), gz, w, pw, vs, ys, (%K.name.eq(j, k, es) : {Fl.Val.view(w) == Some{Fl.View{_, vs}} : Maybe<&2, Fl.View>}; e1), d, (%K.name.eq(j, k, es) : R.View(Cd.Val.tup{q, Cd.Val.lab{k}, b}, _, Fl.Val.length(vs), ys); (%ek : R.View(Cd.Val.tup{q, _, b}, j, Fl.Val.length(vs), ys); wv)))), +es => Mk.mark.ok(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(a, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.mat.miss(a, j, k, h1, m1, xs, gs, view.fst(q, a, b, j, Fl.Val.length(vs), ys, wv), es)))))

# ask for the label of the name y0, which is the first component of the pair of the name x0
def shape.ok(ex: Dr.Ent, plain: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +ke: R.EntOk(ex, x, x0, env, r, Cd.Val.tup{q, a, b}), +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs), +ep: {plain == R.Cx.plain(x) : Bool}) ->
  R.Act.is(Dr.St.shape(ex, plain, Sp.at(c, e, fs, t, o), x0, y0, z0, k, h1, m1, e), x, env):
  match ex plain:
    case Dr.Ent{+at, Dr.Node.norm{+a0}, +so, +up} True{}:
      Ac.emit.ok(Sp.at(c, e, fs, t, o), u => Dr.Act.shape{a0, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)), Dr.St.task(Sp.at(c, e, fs, t, o), y0)}, x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
        {\{Fl.Atom.imm: +w372 => kn2 => Empty.absurd(R.Act.is(Dr.Act.shape{Fl.Atom.imm{w372}, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)), Dr.St.task(Sp.at(c, e, fs, t, o), y0)}, x, env), kn2); \{Fl.Atom.loc: +j0 => \{Tuple: +w => \{Tuple: +pw => nw => (Equal.sym(Bool, plain, R.Cx.plain(x), ep), ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, j0), Some{w}, pw) : R.Shape.is(_, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))); {\{Fl.Val.odd: +j => +pw2 => \{Tuple: +u2 => \{Tuple: ev => _ => By.bool.of(Sd.Name.is_eq(j, k), same => R.Data.if(same, Unit, R.Right(Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)), x, env)), +es => Unit{}, +es => Mk.mark.ok(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(a, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.mat.miss(a, j, k, h1, m1, xs, gs, Ki.fst({a == Cd.Val.lab{j} : Cd.Val}, {b == u2 : Cd.Val}, view.label(q, a, b, j, u2, ev)), es))))); \{}}; \{}}; \{Fl.Val.lab: +w356 => +pw2 => nw2 => shape.view(Fl.Val.lab{w356}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.rfl: +pw2 => nw2 => shape.view(Fl.Val.rfl{}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.opq: +pw2 => nw2 => shape.view(Fl.Val.opq{}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.tup: +w357 => +w358 => +w359 => +pw2 => nw2 => shape.view(Fl.Val.tup{w357, w358, w359}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.ctor: +w360 => +w361 => +pw2 => nw2 => shape.view(Fl.Val.ctor{w360, w361}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.nat: +w362 => +pw2 => nw2 => shape.view(Fl.Val.nat{w362}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.u32: +w363 => +pw2 => nw2 => shape.view(Fl.Val.u32{w363}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.word: +w364 => +w365 => +pw2 => nw2 => shape.view(Fl.Val.word{w364, w365}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.fun: +w366 => +w367 => +pw2 => nw2 => shape.view(Fl.Val.fun{w366, w367}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.exp: +w368 => +w369 => +pw2 => nw2 => shape.view(Fl.Val.exp{w368, w369}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.nil: +pw2 => nw2 => shape.view(Fl.Val.nil{}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{Fl.Val.con: +w370 => +w371 => +pw2 => nw2 => shape.view(Fl.Val.con{w370, w371}, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw2, h1, m1, kk, nw2); \{}}}}}}}}}}}}}} : @+w2: Fl.Val -> @+pw2: {Fl.Val.at(env, j0) == Some{w2} : Maybe<&2, Fl.Val>} -> @nw2: R.Norm(w2, R.Cx.env(x), Cd.Val.tup{q, a, b}) -> R.Shape.is(Some{w2}, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)))}(w, pw, nw)), (r, (n, T.st.task(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy)))))); \{}}; \{}}; \{}}} : @a02: Fl.Atom -> @kn2: R.Known(Dr.Node.norm{a02}, R.Cx.env(x), env, r, Cd.Val.tup{q, a, b}) -> R.Act.is(Dr.Act.shape{a02, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)), Dr.St.task(Sp.at(c, e, fs, t, o), y0)}, x, env)}(a0, En.ent.known(ex, x, x0, env, r, Cd.Val.tup{q, a, b}, ke)))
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
