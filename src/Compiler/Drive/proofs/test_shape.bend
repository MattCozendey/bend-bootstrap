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

# the fields follow it
def view.rest(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, -j: List<&2, Word(8n)>, +l: Nat, -ys: Cd.Val, h: R.View(Cd.Val.tup{q, a, b}, j, l, ys)) -> R.Is(Cd.Val.fields(l, b), ys):
  (+u, q1) = h
  (e, f) = q1
  %Equal.sym(Cd.Val, b, u, Ki.snd({a == Cd.Val.lab{j} : Cd.Val}, {b == u : Cd.Val}, view.label(q, a, b, j, u, e))) : R.Is(Cd.Val.fields(l, _), ys)
  f

def live.at(q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, d: {Cd.Quan.is_dead(q) == False{} : Bool}) -> R.Is(R.K.live(Cd.Val.tup{q, a, b}), b):
  match q:
    case Bk.Quan.Q0{}:
      K.ft(R.Is(None{}, b), d)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# What follows the label
# ----------------------

def unit.if(ok: Bool, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(k, Cd.Name.unit()) == ok : Bool}, h: R.Is(Cd.Val.fields.end(ok), Cd.Val.nil{})) -> {Cd.Val.lab{k} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}:
  match ok:
    case True{}:
      Equal.cong(List<&2, Word(8n)>, Cd.Val, j => Cd.Val.lab{j}, k, Cd.Name.unit(), K.name.eq(k, Cd.Name.unit(), e))
    case False{}:
      K.no.use({Cd.Val.lab{k} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)

# no fields: the label ()
def unit.of(b: Cd.Val, h: R.Is(Cd.Val.fields.end(Cd.Val.is_unit(b)), Cd.Val.nil{})) -> {b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}:
  match b:
    case Cd.Val.lab{+k}:
      unit.if(Sd.Name.is_eq(k, Cd.Name.unit()), k, {==}, h)
    case Cd.Val.rfl{}:
      K.no.use({Cd.Val.rfl{} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.opq{}:
      K.no.use({Cd.Val.opq{} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.tup{+q, +a, +c}:
      K.no.use({Cd.Val.tup{q, a, c} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.fun{+d, +f, +vs}:
      K.no.use({Cd.Val.fun{d, f, vs} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.exp{+f, +vs}:
      K.no.use({Cd.Val.exp{f, vs} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.pap{+k, +d, +vs}:
      K.no.use({Cd.Val.pap{k, d, vs} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.nil{}:
      K.no.use({Cd.Val.nil{} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)
    case Cd.Val.con{+a, +c}:
      K.no.use({Cd.Val.con{a, c} == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}, Cd.Val.nil{}, h)

# b follows the label of the constructor of the name i, and the symbols as stand for its fields
def tail.ok(as: List<&2, Dr.Sym>, +x: R.Cx, -i: Nat, -m: Nat, -env: Fl.Val, +p: D.Rho(), +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +ys: Cd.Val, +so: Dr.Sort, d: {Cd.Quan.is_dead(q) == False{} : Bool}, g: R.Is(D.Rho.at(p, i), Cd.Val.tup{q, a, b}),
  c: R.True(Ks.Val.is_clean(b)), t: Fd.Datas(so, b), s: R.Is(D.Syms.den(R.Cx.defs(x), p, as), ys), f: R.Is(Cd.Val.fields(List.length(&2, Dr.Sym, as), b), ys)) -> R.EntOk(Dr.Tail.ent(i, as, Dr.Sort.part(so)), x, m, env, p, b):
  match as:
    case Nil{}:
      +e = {unit.of(b, (%Equal.sym(Cd.Val, Cd.Val.nil{}, ys, K.some.inj(Cd.Val, Cd.Val.nil{}, ys, s)) : R.Is(Cd.Val.fields.end(Cd.Val.is_unit(b)), _); f)) : {b == Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}}
      %Equal.sym(Cd.Val, b, Cd.Val.lab{Pg.Program.name.unit()}, e) : R.EntOk(Dr.Ent{Some{Fl.Atom.imm{Fl.Val.lab{Pg.Program.name.unit()}}}, Dr.Node.any{}, Dr.Sort.data{}, None{}}, x, m, env, p, _)
      En.known.of(None{}, Fl.Val.lab{Pg.Program.name.unit()}, x, m, env, p, Cd.Val.lab{Pg.Program.name.unit()}, {==}, {==}, {==}, Unit{})
    case Con{+a1, +rest}:
      (c, (Unit{}, (((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(p, i), Some{Cd.Val.tup{q, a, b}}, g) : R.Is(R.K.rest(0n, _), b); live.at(q, a, b, d)), (ys, (s, f))), (Fd.part.sorted(so, None{}, x, m, env, b, t), (Unit{}, Unit{})))))

# The table after the test
# ------------------------

# the names of the fields, then the label of the name y0, and what follows it, of the name z0
def shaped.tab(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool},
  +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, Cd.Val.lab{k}, b}), +gy: R.Is(D.Rho.at(r, y0), Cd.Val.lab{k}), +gz: R.Is(D.Rho.at(r, z0), b), +e0: Dr.Ent, +ke: R.EntOk(e0, x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool},
  +w: Fl.Val, +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +vs: Fl.Val, +ys: Cd.Val, +e1: {Fl.Val.view(w) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, +d: S.Is(R.Cx.env(x), vs, ys), +wv: R.View(Cd.Val.tup{q, Cd.Val.lab{k}, b}, k, Fl.Val.length(vs), ys)) ->
  R.TabOk(Dr.Tab.set(Dr.Tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), t, Fl.Atom.loc{j0}, x0, k, e0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k})), z0,
    Dr.Tail.ent(x0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t)), Dr.Sort.part(Dr.Ent.sort(e0)))), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys)):
  +cv = {En.ent.clean(e0, x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}, ke) : R.True(Bool.and(True{}, Ks.Val.is_clean(b)))}
  +dv = {Hi.sort.datas(Dr.Ent.sort(e0), Ac.Ent.at(e0), x, x0, env, Cd.Val.tup{q, Cd.Val.lab{k}, b}, En.ent.sorted(e0, x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}, ke)) : Fd.Datas(Dr.Ent.sort(e0), Cd.Val.tup{q, Cd.Val.lab{k}, b})}
  +l = {L.less.grown(r, Hi.Hit.rho(r, k, ys), Hi.hit.grown(r, k, ys)) : L.Less(r, Hi.Hit.rho(r, k, ys))}
  Ki.p2.use(R.TabOk(Dr.Tab.hit.of(Fl.Val.length(vs), t, Fl.Atom.loc{j0}, x0, k, e0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys)),
    R.Is(D.Syms.den(R.Cx.defs(x), Hi.Hit.rho(r, k, ys), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), ys),
    R.TabOk(Dr.Tab.set(Dr.Tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), t, Fl.Atom.loc{j0}, x0, k, e0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k})), z0,
      Dr.Tail.ent(x0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t)), Dr.Sort.part(Dr.Ent.sort(e0)))), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys)),
    Hi.hit.tab(t, x, env, r, tb, x0, Cd.Val.tup{q, Cd.Val.lab{k}, b}, gx, e0, ke, cl, j0, k, vs, ys, d, wv, Am.norm.at(env, j0, w, R.Cx.env(x), Cd.Val.tup{q, Cd.Val.lab{k}, b}, k, vs, ys, pw, e1, d, wv, cv)),
    tb1 => ss => T.tab.set(Dr.Tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), t, Fl.Atom.loc{j0}, x0, k, e0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k})), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys),
      T.tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), t, Fl.Atom.loc{j0}, x0, k, e0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), tb1, y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k}), Cd.Val.lab{k},
        L.less.at(r, Hi.Hit.rho(r, k, ys), y0, Cd.Val.lab{k}, l, gy), En.known.of(None{}, Fl.Val.lab{k}, x, y0, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), Cd.Val.lab{k}, {==}, {==}, {==}, Unit{})),
      z0, Dr.Tail.ent(x0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t)), Dr.Sort.part(Dr.Ent.sort(e0))), b, L.less.at(r, Hi.Hit.rho(r, k, ys), z0, b, l, gz),
      tail.ok(Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t)), x, x0, z0, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), q, Cd.Val.lab{k}, b, ys, Dr.Ent.sort(e0), dq, L.less.at(r, Hi.Hit.rho(r, k, ys), x0, Cd.Val.tup{q, Cd.Val.lab{k}, b}, l, gx),
        K.and.r(True{}, Ks.Val.is_clean(b), cv), Fd.datas.map(Dr.Ent.sort(e0), Cd.Val.tup{q, Cd.Val.lab{k}, b}, b, dv, z => K.and.r(Bool.or(Cd.Quan.is_dead(q), True{}), Cd.Val.is_data(b), z)), ss,
        (%Equal.sym(Nat, List.length(&2, Dr.Sym, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), Fl.Val.length(vs), Hi.nams.length(Fl.Val.length(vs), Dr.Tab.names(t))) : R.Is(Cd.Val.fields(_, b), ys);
          view.rest(q, Cd.Val.lab{k}, b, k, Fl.Val.length(vs), ys, wv)))))

# The state after the test
# ------------------------

# a pair is no closure
def pair.open(nd: Dr.Node, +E: D.Env, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, E, env, r, v), d: R.True(R.K.is_pair(v))) -> {R.Node.is_closure(nd) == False{} : Bool}:
  match nd:
    case Dr.Node.fun{+d0, +f0, +vs0}:
      K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.fun{d0, f0, z}, w => R.True(R.K.is_pair(w)) -> {True{} == False{} : Bool}, v, h, zs => p => d2 => K.ff({True{} == False{} : Bool}, d2))(d)
    case Dr.Node.pap{+k0, +d0, +p0}:
      K.map.use(D.Sym.den(D.Env.defs(E), r, p0), z => Cd.Val.pap{k0, d0, z}, w => R.True(R.K.is_pair(w)) -> {True{} == False{} : Bool}, v, h, zs => p => d2 => K.ff({True{} == False{} : Bool}, d2))(d)
    case Dr.Node.exp{+f0, +vs0}:
      K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.exp{f0, z}, w => R.True(R.K.is_pair(w)) -> {True{} == False{} : Bool}, v, h, zs => p => d2 => K.ff({True{} == False{} : Bool}, d2))(d)
    case Dr.Node.any{}:
      {==}
    case Dr.Node.tup{_, _, _}:
      {==}
    case Dr.Node.row{_}:
      {==}
    case Dr.Node.ctor{_, _}:
      {==}
    case Dr.Node.norm{_}:
      {==}
    case Dr.Node.view{_, _}:
      {==}
    case Dr.Node.two{_, _, _}:
      {==}
    case Dr.Node.part{_, _, _}:
      {==}
    case Dr.Node.rest{_, _}:
      {==}
    case Dr.Node.tail{_, _, _}:
      {==}
    case Dr.Node.open{_}:
      {==}
    case Dr.Node.prim{_, _, _}:
      {==}
    case Dr.Node.pick{_, _, _, _, _}:
      {==}

# s: the state that goes on when the label is k
def shaped.ok(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool},
  +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, Cd.Val.lab{k}, b}), +gy: R.Is(D.Rho.at(r, y0), Cd.Val.lab{k}), +gz: R.Is(D.Rho.at(r, z0), b),
  +w: Fl.Val, +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +vs: Fl.Val, +ys: Cd.Val, +e1: {Fl.Val.view(w) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, +d: S.Is(R.Cx.env(x), vs, ys), +wv: R.View(Cd.Val.tup{q, Cd.Val.lab{k}, b}, k, Fl.Val.length(vs), ys)) ->
  R.Right(Dr.St.shaped(s, Fl.Atom.loc{j0}, k, x0, y0, z0, Fl.Val.length(vs)), x, Fl.Val.append(env, vs)):
  +tb = {O.tab.of(s, x, env, r, n, h) : R.TabOk(Dr.St.tab(s), x, env, r)}
  +ke = {T.tab.at(Dr.St.tab(s), x, env, r, tb, x0, Cd.Val.tup{q, Cd.Val.lab{k}, b}, gx) : R.EntOk(Dr.Tab.at(Dr.St.tab(s), x0), x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b})}
  (Hi.Hit.rho(r, k, ys), (n, T.st.names(s, x, env, r, n, h, Dr.Tab.set(Dr.Tab.set(Dr.Tab.hit.of(Fl.Val.length(vs), Dr.St.tab(s), Fl.Atom.loc{j0}, x0, k, Dr.Tab.at(Dr.St.tab(s), x0), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s)))), y0, Dr.Ent.known(Dr.Ent.none(), Fl.Val.lab{k})), z0,
      Dr.Tail.ent(x0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(Dr.St.tab(s))), Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(Dr.St.tab(s), x0))))), Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), Hi.hit.grown(r, k, ys),
    shaped.tab(Dr.St.tab(s), x, env, r, tb, j0, k, x0, y0, z0, q, b, dq, gx, gy, gz, Dr.Tab.at(Dr.St.tab(s), x0), ke,
      pair.open(Dr.Ent.node(Dr.Tab.at(Dr.St.tab(s), x0)), R.Cx.env(x), env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}, En.ent.known(Dr.Tab.at(Dr.St.tab(s), x0), x, x0, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, b}, ke), {==}), w, pw, vs, ys, e1, d, wv))))

# The ways of the test
# --------------------

# K is at the mat of the value v
def Matting(-x: R.Cx, -n: Nat, -v: Cd.Val, -k: List<&2, Word(8n)>, -h1: Cd.Code, -m1: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>) -> Data:
  {R.Cx.at(x, 1n+n) == Cd.Step.mat(v, k, h1, m1, xs, gs) : Cd.Step}

# the label of the pair is j, which is k or not
def shape.hit(same: Bool, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +w: Fl.Val, +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +j: List<&2, Word(8n)>, +vs: Fl.Val, +ys: Cd.Val, +e1: {Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>},
  +d: S.Is(R.Cx.env(x), vs, ys), +wv: R.View(Cd.Val.tup{q, a, b}, j, Fl.Val.length(vs), ys), +ea: {a == Cd.Val.lab{j} : Cd.Val}, +h1: Cd.Code, +m1: Cd.Code, +es: {Sd.Name.is_eq(j, k) == same : Bool}, +kk: Matting(x, n, a, k, h1, m1, xs, gs)) ->
  R.Shape.hit(same, x, env, vs, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match same:
    case True{}:
      +ek = {Equal.trans(Cd.Val, a, Cd.Val.lab{j}, Cd.Val.lab{k}, ea, Equal.cong(List<&2, Word(8n)>, Cd.Val, i => Cd.Val.lab{i}, j, k, K.name.eq(j, k, es))) : {a == Cd.Val.lab{k} : Cd.Val}}
      shaped.ok(Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), x, env, r, 1n+n, Mk.mark.at(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t), x, env, r, 1n+n,
          St.go.at(c, e, fs, t, o, x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), h1, e, t, env, r, St.grown.refl(r), Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), gs, Pl.Spot.fs(c, e, fs, t, o, x, env, r, n, xs, gs, sp), xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
            Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(a, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{h1, xs, gs}}, kk, Ts.mat.hit(a, j, k, h1, m1, xs, gs, ea, es)))),
        j0, k, x0, y0, z0, q, b, dq, (%ek : R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, _, b}); gx), (%ek : R.Is(D.Rho.at(r, y0), _); gy), gz, w, pw, vs, ys, (%K.name.eq(j, k, es) : {Fl.Val.view(w) == Some{Fl.View{_, vs}} : Maybe<&2, Fl.View>}; e1), d,
        (%K.name.eq(j, k, es) : R.View(Cd.Val.tup{q, Cd.Val.lab{k}, b}, _, Fl.Val.length(vs), ys); (%ek : R.View(Cd.Val.tup{q, _, b}, j, Fl.Val.length(vs), ys); wv)))
    case False{}:
      Mk.mark.ok(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
        Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(a, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.mat.miss(a, j, k, h1, m1, xs, gs, ea, es))))

# a constructor that Flow cannot count: the plain version of the block goes on when its label is k
def shape.odd(same: Bool, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +a: Cd.Val, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ea: {a == Cd.Val.lab{j} : Cd.Val}, +h1: Cd.Code, +m1: Cd.Code, +es: {Sd.Name.is_eq(j, k) == same : Bool}, +kk: Matting(x, n, a, k, h1, m1, xs, gs)) ->
  R.Data.if(same, Unit, R.Right(Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)), x, env)):
  match same:
    case True{}:
      Unit{}
    case False{}:
      Mk.mark.ok(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
        Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(a, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.mat.miss(a, j, k, h1, m1, xs, gs, ea, es))))

def view.fst(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, -j: List<&2, Word(8n)>, -l: Nat, -ys: Cd.Val, h: R.View(Cd.Val.tup{q, a, b}, j, l, ys)) -> {a == Cd.Val.lab{j} : Cd.Val}:
  (+u, p) = h
  (e, _) = p
  Ki.fst({a == Cd.Val.lab{j} : Cd.Val}, {b == u : Cd.Val}, view.label(q, a, b, j, u, e))

def shape.view.of(+w: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs),
  +j: List<&2, Word(8n)>, +vs: Fl.Val, +ys: Cd.Val, +e1: {Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, +d: S.Is(R.Cx.env(x), vs, ys), +wv: R.View(Cd.Val.tup{q, a, b}, j, Fl.Val.length(vs), ys)) -> R.Shape.view(Fl.Val.view(w), x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(w), Some{Fl.View{j, vs}}, e1) : R.Shape.view(_, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)))
  shape.hit(Sd.Name.is_eq(j, k), one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, w, pw, j, vs, ys, e1, d, wv, view.fst(q, a, b, j, Fl.Val.length(vs), ys, wv), h1, m1, {==}, kk)

def shape.view(+w: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs),
  nw: Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, ys => R.P3({Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, R.Is(D.Val.den(R.Cx.env(x), vs), ys), R.View(Cd.Val.tup{q, a, b}, j, Fl.Val.length(vs), ys))>>>) ->
  R.Shape.view(Fl.Val.view(w), x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match nw:
    case (+j, (+vs, (+ys, (+e1, (+d, wv))))):
      shape.view.of(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, j, vs, ys, e1, d, wv)

def shape.way(+w: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +j0: Nat, +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +pw: {Fl.Val.at(env, j0) == Some{w} : Maybe<&2, Fl.Val>}, +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs), nw: R.Norm(w, R.Cx.env(x), Cd.Val.tup{q, a, b})) ->
  R.Shape.is(Some{w}, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match w:
    case Fl.Val.odd{+j}:
      (+u, p) = nw
      (ev, _) = p
      shape.odd(Sd.Name.is_eq(j, k), one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, a, j, k, Ki.fst({a == Cd.Val.lab{j} : Cd.Val}, {b == u : Cd.Val}, view.label(q, a, b, j, u, ev)), h1, m1, {==}, kk)
    case Fl.Val.lab{_}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.rfl{}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.opq{}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.tup{_, _, _}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.ctor{_, _}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.nat{_}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.u32{_}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.word{_, _}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.fun{_, _}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.exp{_, _}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.nil{}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)
    case Fl.Val.con{_, _}:
      shape.view(w, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)

# The act
# -------

def shape.act(a0: Fl.Atom, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs), pl: R.True(R.Cx.plain(x)), kn: R.Known(Dr.Node.norm{a0}, R.Cx.env(x), env, r, Cd.Val.tup{q, a, b})) ->
  R.Act.is(Dr.Act.shape{a0, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)), Dr.St.task(Sp.at(c, e, fs, t, o), y0)}, x, env):
  match a0:
    case Fl.Atom.imm{+u}:
      Empty.absurd(R.Act.is(Dr.Act.shape{Fl.Atom.imm{u}, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)), Dr.St.task(Sp.at(c, e, fs, t, o), y0)}, x, env), kn)
    case Fl.Atom.loc{+j0}:
      match kn:
        case (+w, (+pw, nw)):
          (pl, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, j0), Some{w}, pw) : R.Shape.is(_, x, env, Fl.Atom.loc{j0}, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)));
              shape.way(w, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, j0, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, pw, h1, m1, kk, nw)),
            (r, (n, T.st.task(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y0, (a, gy))))))

# ask for the label of the name y0, which is the first component of the pair of the name x0
def shape.ok(ex: Dr.Ent, plain: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +k: List<&2, Word(8n)>, +x0: Nat, +y0: Nat, +z0: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +gy: R.Is(D.Rho.at(r, y0), a), +gz: R.Is(D.Rho.at(r, z0), b), +ke: R.EntOk(ex, x, x0, env, r, Cd.Val.tup{q, a, b}), +h1: Cd.Code, +m1: Cd.Code, +kk: Matting(x, n, a, k, h1, m1, xs, gs), +ep: {plain == R.Cx.plain(x) : Bool}) ->
  R.Act.is(Dr.St.shape(ex, plain, Sp.at(c, e, fs, t, o), x0, y0, z0, k, h1, m1, e), x, env):
  match ex plain:
    case Dr.Ent{+at, Dr.Node.norm{+a0}, +so, +up} True{}:
      Ac.emit.ok(Sp.at(c, e, fs, t, o), u => Dr.Act.shape{a0, k, x0, y0, z0, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, t)), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)), Dr.St.task(Sp.at(c, e, fs, t, o), y0)}, x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
        shape.act(a0, c, e, fs, t, o, x, env, r, n, xs, gs, sp, k, x0, y0, z0, q, a, b, dq, gx, gy, gz, h1, m1, kk, Equal.sym(Bool, True{}, R.Cx.plain(x), ep), En.ent.known(Dr.Ent{at, Dr.Node.norm{a0}, so, up}, x, x0, env, r, Cd.Val.tup{q, a, b}, ke)))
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
