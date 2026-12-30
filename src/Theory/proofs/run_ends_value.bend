import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Np
import ../live.bend as Lv
import ./run_live_steps.bend as St

# A value has no step
# ===================
#
# Lean: eval_value, walk_init and walk_sn.

# A walk that ends does not wait
# ------------------------------

def node.if(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, h: {b == False{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk.app(b, r, u)) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({Ev.Eval.waits(r) == False{} : Bool}, h)
    case False{}:
      {==}

def node.stops(t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, hn: {Lv.Term.node(t) == False{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk(t, e, xs)) == False{} : Bool}:
  Vt.term.at.walk(Bool, t, u => Ev.Eval.waits(Ev.Eval.walk(u, e, xs)), _ => False{},
    u => r => @h0: {Lv.Term.node(u) == False{} : Bool} -> {r == False{} : Bool},
    _ => _ => {==}, {==},
    z0 => z1 => h0 => K.ft({Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Lam{z0, z1}, e, xs)) == False{} : Bool}, h0),
    z0 => z1 => z2 => h0 => Vt.term.at.f(0n, Bool, z2, y => Ev.Eval.waits(Ev.Eval.walk(Bk.Term.App{z0, z1, y}, e, xs)), _ => False{},
      y => r => @h1: {Lv.Term.node(Bk.Term.App{z0, z1, y}) == False{} : Bool} -> {r == False{} : Bool},
      _ => _ => {==}, {==},
      y0 => h1 => node.if(Ev.Term.takes(Ev.Term.head(z1)), Ev.Eval.walk(z1, e, Con{Ev.Arg{z0, Ev.Env.sub(e, y0)}, xs}), Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{y0}}, e, 0n)), h1))(h0),
    z0 => h0 => K.ft({Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Prj{z0}, e, xs)) == False{} : Bool}, h0),
    z0 => z1 => z2 => h0 => K.ft({Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Mat{z0, z1, z2}, e, xs)) == False{} : Bool}, h0),
    h0 => K.ft({Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Efq{}, e, xs)) == False{} : Bool}, h0))(hn)

def walk.stops(-t: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, Ev.Arg>, -u: Bk.Term, w: St.Walk<t, e, xs, u>, +t1: Bk.Term, +e1: List<&2, Bk.Term>, +x1: List<&2, Ev.Arg>, +st: {t1 == t : Bk.Term}, +se: {e1 == e : List<&2, Bk.Term>}, +sx: {x1 == xs : List<&2, Ev.Arg>}) -> {Ev.Eval.waits(Ev.Eval.walk(t, e, xs)) == False{} : Bool}:
  match w:
    case St.Walk.lam{+p, +f, +q, +x, +rest, +hb, w, +et, +ex}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{p, f}, et) : {Ev.Eval.waits(Ev.Eval.walk(_, e, xs)) == False{} : Bool}
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, x}, rest}, ex) : {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Lam{p, f}, e, _)) == False{} : Bool}
      %Equal.sym(Bool, Ev.Quan.binds(p, q, x), True{}, hb) : {Ev.Eval.waits(Ev.Eval.walk.if(_, Ev.Eval.walk(f, Con{x, e}, rest))) == False{} : Bool}
      walk.stops(f, Con{x, e}, rest, u, w, f, Con{x, e1}, rest, {==}, (%se : {Con{x, e1} == Con{x, _} : List<&2, Bk.Term>}; {==}), {==})
    case St.Walk.prj{+h, +q, +r, +a, +b, +rest, +hq, w, +et, +ex}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : {Ev.Eval.waits(Ev.Eval.walk(_, e, xs)) == False{} : Bool}
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, ex) : {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Prj{h}, e, _)) == False{} : Bool}
      %Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : {Ev.Eval.waits(Ev.Eval.walk.if(_, Ev.Eval.walk(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}))) == False{} : Bool}
      walk.stops(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u, w, h, e1, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, {==}, se, {==})
    case St.Walk.hit{+k, +h, +m, +q, +rest, +hq, w, +et, +ex}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : {Ev.Eval.waits(Ev.Eval.walk(_, e, xs)) == False{} : Bool}
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, ex) : {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Mat{k, h, m}, e, _)) == False{} : Bool}
      %Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : {Ev.Eval.waits(Ev.Eval.walk.if(_, Ev.Eval.walk.pick(Sd.Name.is_eq(k, k), Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest})))) == False{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Ev.Eval.waits(Ev.Eval.walk.pick(_, Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}))) == False{} : Bool}
      walk.stops(h, e, rest, u, w, h, e1, rest, {==}, se, {==})
    case St.Walk.miss{+k, +h, +m, +q, +j, +rest, +hj, +hq, w, +et, +ex}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : {Ev.Eval.waits(Ev.Eval.walk(_, e, xs)) == False{} : Bool}
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, ex) : {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Mat{k, h, m}, e, _)) == False{} : Bool}
      %Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : {Ev.Eval.waits(Ev.Eval.walk.if(_, Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})))) == False{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, hj) : {Ev.Eval.waits(Ev.Eval.walk.pick(_, Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}))) == False{} : Bool}
      walk.stops(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u, w, m, e1, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, {==}, se, {==})
    case St.Walk.app{+q, +f, +v, +hn, w, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, Bk.Term.Var{v}}, et) : {Ev.Eval.waits(Ev.Eval.walk(_, e, xs)) == False{} : Bool}
      %Equal.sym(Bool, Ev.Term.takes(Ev.Term.head(f)), True{}, hn) : {Ev.Eval.waits(Ev.Eval.walk.app(_, Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}), Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)))) == False{} : Bool}
      walk.stops(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}, u, w, f, e1, Con{Ev.Arg{q, Ev.Env.sub(e1, v)}, x1}, {==}, se, (%se : {Con{Ev.Arg{q, Ev.Env.sub(e1, v)}, x1} == Con{Ev.Arg{q, Ev.Env.sub(_, v)}, xs} : List<&2, Ev.Arg>}; %sx : {Con{Ev.Arg{q, Ev.Env.sub(e1, v)}, x1} == Con{Ev.Arg{q, Ev.Env.sub(e1, v)}, _} : List<&2, Ev.Arg>}; {==}))
    case St.Walk.done{+hn, +eu}:
      %st : {Ev.Eval.waits(Ev.Eval.walk(_, e, xs)) == False{} : Bool}
      %se : {Ev.Eval.waits(Ev.Eval.walk(t1, _, xs)) == False{} : Bool}
      %sx : {Ev.Eval.waits(Ev.Eval.walk(t1, e1, _)) == False{} : Bool}
      node.stops(t1, e1, x1, (%Equal.sym(Bk.Term, t1, t, st) : {Lv.Term.node(_) == False{} : Bool}; hn))

# A walk that waits for more than p waits before p
# ------------------------------------------------

def init.if(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, h: {Ev.Eval.waits(Ev.Eval.walk.if(b, r)) == True{} : Bool}, f: @z: {Ev.Eval.waits(r) == True{} : Bool} -> {Ev.Eval.waits(s) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk.if(b, s)) == True{} : Bool}:
  match b:
    case True{}:
      f(h)
    case False{}:
      h

def init.pick(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>, -s2: Maybe<Maybe<Bk.Term>>, h: {Ev.Eval.waits(Ev.Eval.walk.pick(b, r, s)) == True{} : Bool}, f: @z: {Ev.Eval.waits(r) == True{} : Bool} -> {Ev.Eval.waits(r2) == True{} : Bool}, g: @z: {Ev.Eval.waits(s) == True{} : Bool} -> {Ev.Eval.waits(s2) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk.pick(b, r2, s2)) == True{} : Bool}:
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def init.app(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -w: Bk.Term, h: {Ev.Eval.waits(Ev.Eval.walk.app(b, r, u)) == True{} : Bool}, f: @z: {Ev.Eval.waits(r) == True{} : Bool} -> {Ev.Eval.waits(s) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk.app(b, s, w)) == True{} : Bool}:
  match b:
    case True{}:
      f(h)
    case False{}:
      h

def walk.init.lam(+z0: Bk.Quan, +z1: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, Ev.Arg>, +p: Ev.Arg, h: {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Lam{z0, z1}, e, List.append(&2, Ev.Arg, xs, Con{p, Nil{}}))) == True{} : Bool}, rec: @+e0: List<&2, Bk.Term> -> @+ys: List<&2, Ev.Arg> -> @+p0: Ev.Arg -> @h0: {Ev.Eval.waits(Ev.Eval.walk(z1, e0, List.append(&2, Ev.Arg, ys, Con{p0, Nil{}}))) == True{} : Bool} -> {Ev.Eval.waits(Ev.Eval.walk(z1, e0, ys)) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Lam{z0, z1}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      init.if(Ev.Quan.binds(z0, q, x), Ev.Eval.walk(z1, Con{x, e}, List.append(&2, Ev.Arg, rest, Con{p, Nil{}})), Ev.Eval.walk(z1, Con{x, e}, rest), h, y => rec(Con{x, e}, rest, p, y))

def walk.init.prj(+z0: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, Ev.Arg>, +p: Ev.Arg, h: {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Prj{z0}, e, List.append(&2, Ev.Arg, xs, Con{p, Nil{}}))) == True{} : Bool}, rec: @+e0: List<&2, Bk.Term> -> @+ys: List<&2, Ev.Arg> -> @+p0: Ev.Arg -> @h0: {Ev.Eval.waits(Ev.Eval.walk(z0, e0, List.append(&2, Ev.Arg, ys, Con{p0, Nil{}}))) == True{} : Bool} -> {Ev.Eval.waits(Ev.Eval.walk(z0, e0, ys)) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Prj{z0}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      Vt.term.at.f(10n, K.P2(Bool, Bool), x,
        u => (Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Prj{z0}, e, Con{Ev.Arg{q, u}, List.append(&2, Ev.Arg, rest, Con{p, Nil{}})})), Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Prj{z0}, e, Con{Ev.Arg{q, u}, rest}))),
        _ => (False{}, False{}),
        _ => r => @h0: {K.p2.fst(Bool, Bool, r) == True{} : Bool} -> {K.p2.snd(Bool, Bool, r) == True{} : Bool},
        _ => h0 => h0, {==},
        y0 => y1 => y2 => h0 => init.if(Ev.Quan.live(q), Ev.Eval.walk(z0, e, Con{Ev.Arg{Ev.Quan.fld(y0, q), y1}, Con{Ev.Arg{q, y2}, List.append(&2, Ev.Arg, rest, Con{p, Nil{}})}}), Ev.Eval.walk(z0, e, Con{Ev.Arg{Ev.Quan.fld(y0, q), y1}, Con{Ev.Arg{q, y2}, rest}}), h0, y => rec(e, Con{Ev.Arg{Ev.Quan.fld(y0, q), y1}, Con{Ev.Arg{q, y2}, rest}}, p, y)))(h)

def walk.init.mat(+z0: List<&2, Word(8n)>, +z1: Bk.Term, +z2: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, Ev.Arg>, +p: Ev.Arg, h: {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Mat{z0, z1, z2}, e, List.append(&2, Ev.Arg, xs, Con{p, Nil{}}))) == True{} : Bool}, rec_h: @+e0: List<&2, Bk.Term> -> @+ys: List<&2, Ev.Arg> -> @+p0: Ev.Arg -> @h0: {Ev.Eval.waits(Ev.Eval.walk(z1, e0, List.append(&2, Ev.Arg, ys, Con{p0, Nil{}}))) == True{} : Bool} -> {Ev.Eval.waits(Ev.Eval.walk(z1, e0, ys)) == True{} : Bool}, rec_m: @+e0: List<&2, Bk.Term> -> @+ys: List<&2, Ev.Arg> -> @+p0: Ev.Arg -> @h0: {Ev.Eval.waits(Ev.Eval.walk(z2, e0, List.append(&2, Ev.Arg, ys, Con{p0, Nil{}}))) == True{} : Bool} -> {Ev.Eval.waits(Ev.Eval.walk(z2, e0, ys)) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Mat{z0, z1, z2}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      Vt.term.at.f(13n, K.P2(Bool, Bool), x,
        u => (Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Mat{z0, z1, z2}, e, Con{Ev.Arg{q, u}, List.append(&2, Ev.Arg, rest, Con{p, Nil{}})})), Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Mat{z0, z1, z2}, e, Con{Ev.Arg{q, u}, rest}))),
        _ => (False{}, False{}),
        _ => r => @h0: {K.p2.fst(Bool, Bool, r) == True{} : Bool} -> {K.p2.snd(Bool, Bool, r) == True{} : Bool},
        _ => h0 => h0, {==},
        y0 => h0 => init.if(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(y0, z0), Ev.Eval.walk(z1, e, List.append(&2, Ev.Arg, rest, Con{p, Nil{}})), Ev.Eval.walk(z2, e, Con{Ev.Arg{q, Bk.Term.Lab{y0}}, List.append(&2, Ev.Arg, rest, Con{p, Nil{}})})), Ev.Eval.walk.pick(Sd.Name.is_eq(y0, z0), Ev.Eval.walk(z1, e, rest), Ev.Eval.walk(z2, e, Con{Ev.Arg{q, Bk.Term.Lab{y0}}, rest})), h0, y => init.pick(Sd.Name.is_eq(y0, z0), Ev.Eval.walk(z1, e, List.append(&2, Ev.Arg, rest, Con{p, Nil{}})), Ev.Eval.walk(z2, e, Con{Ev.Arg{q, Bk.Term.Lab{y0}}, List.append(&2, Ev.Arg, rest, Con{p, Nil{}})}), Ev.Eval.walk(z1, e, rest), Ev.Eval.walk(z2, e, Con{Ev.Arg{q, Bk.Term.Lab{y0}}, rest}), y, i => rec_h(e, rest, p, i), i => rec_m(e, Con{Ev.Arg{q, Bk.Term.Lab{y0}}, rest}, p, i))))(h)

def walk.init.efq(xs: List<&2, Ev.Arg>, +e: List<&2, Bk.Term>, +p: Ev.Arg, h: {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Efq{}, e, List.append(&2, Ev.Arg, xs, Con{p, Nil{}}))) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk(Bk.Term.Efq{}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      h

def walk.init.view(u: Bk.Term) -> List<&2, Bk.Term> -> List<&2, Ev.Arg> -> Ev.Arg -> K.P2(Bool, Bool):
  e0 => xs0 => p0 =>
    +u = u
    +e0 = e0
    +xs0 = xs0
    (Ev.Eval.waits(Ev.Eval.walk(u, e0, List.append(&2, Ev.Arg, xs0, Con{p0, Nil{}}))), Ev.Eval.waits(Ev.Eval.walk(u, e0, xs0)))

def walk.init.Goal(term: Bk.Term, r: List<&2, Bk.Term> -> List<&2, Ev.Arg> -> Ev.Arg -> K.P2(Bool, Bool)) -> Type:
  @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, Ev.Arg> -> @+p0: Ev.Arg -> @h0: {K.p2.fst(Bool, Bool, r(e0, xs0, p0)) == True{} : Bool} -> {K.p2.snd(Bool, Bool, r(e0, xs0, p0)) == True{} : Bool}

def walk.init.app(+z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  ih: walk.init.Goal(z1, walk.init.view(z1))) -> walk.init.Goal(Bk.Term.App{z0, z1, z2}, walk.init.view(Bk.Term.App{z0, z1, z2})):
  +e0 => +xs0 => +p0 => h0 =>
    Vt.term.at.f(0n, K.P2(Bool, Bool), z2,
      u => (Ev.Eval.waits(Ev.Eval.walk(Bk.Term.App{z0, z1, u}, e0, List.append(&2, Ev.Arg, xs0, Con{p0, Nil{}}))), Ev.Eval.waits(Ev.Eval.walk(Bk.Term.App{z0, z1, u}, e0, xs0))),
      _ => (False{}, False{}),
      _ => r => @h1: {K.p2.fst(Bool, Bool, r) == True{} : Bool} -> {K.p2.snd(Bool, Bool, r) == True{} : Bool},
      _ => h1 => h1, {==},
      y0 => h1 => init.app(Ev.Term.takes(Ev.Term.head(z1)), Ev.Eval.walk(z1, e0, Con{Ev.Arg{z0, Ev.Env.sub(e0, y0)}, List.append(&2, Ev.Arg, xs0, Con{p0, Nil{}})}), Ev.Eval.walk(z1, e0, Con{Ev.Arg{z0, Ev.Env.sub(e0, y0)}, xs0}), Ev.Term.spine(List.append(&2, Ev.Arg, xs0, Con{p0, Nil{}}), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{y0}}, e0, 0n)), Ev.Term.spine(xs0, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{y0}}, e0, 0n)), h1, y => ih(e0, Con{Ev.Arg{z0, Ev.Env.sub(e0, y0)}, xs0}, p0, y)))(h0)

def walk.init(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +p: Ev.Arg, h: {Ev.Eval.waits(Ev.Eval.walk(t, e, List.append(&2, Ev.Arg, xs, Con{p, Nil{}}))) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk(t, e, xs)) == True{} : Bool}:
  Vt.term.walk_ind(~(List<&2, Bk.Term> -> List<&2, Ev.Arg> -> Ev.Arg -> K.P2(Bool, Bool)), ~walk.init.view,
    ~(_ => _ => _ => _ => (False{}, False{})), ~walk.init.Goal,
    ~(_ => _ => _ => _ => h0 => h0), ~{==},
    ~(z0 => z1 => ih => e0 => xs0 => p0 => h0 => walk.init.lam(z0, z1, e0, xs0, p0, h0, ih)),
    ~walk.init.app,
    ~(z0 => ih => e0 => xs0 => p0 => h0 => walk.init.prj(z0, e0, xs0, p0, h0, ih)),
    ~(z0 => z1 => z2 => ihh => ihm => e0 => xs0 => p0 => h0 => walk.init.mat(z0, z1, z2, e0, xs0, p0, h0, ihh, ihm)),
    ~(e0 => xs0 => p0 => h0 => walk.init.efq(xs0, e0, p0, h0)), t)(e, xs, p, h)

# Values
# ------

def args.app.view(u: Bk.Term) -> List<&2, Ev.Arg> -> List<&2, Ev.Arg> -> K.P2(List<&2, Ev.Arg>, List<&2, Ev.Arg>):
  xs0 => ys0 =>
    +u = u
    +xs0 = xs0
    +ys0 = ys0
    (Ev.Term.args(u, List.append(&2, Ev.Arg, xs0, ys0)), List.append(&2, Ev.Arg, Ev.Term.args(u, xs0), ys0))

def args.app.Goal(term: Bk.Term, r: List<&2, Ev.Arg> -> List<&2, Ev.Arg> -> K.P2(List<&2, Ev.Arg>, List<&2, Ev.Arg>)) -> Type:
  @+xs0: List<&2, Ev.Arg> -> @+ys0: List<&2, Ev.Arg> -> {K.p2.fst(List<&2, Ev.Arg>, List<&2, Ev.Arg>, r(xs0, ys0)) == K.p2.snd(List<&2, Ev.Arg>, List<&2, Ev.Arg>, r(xs0, ys0)) : List<&2, Ev.Arg>}

def args.app.on_app(+z0: Bk.Quan, +f: Bk.Term, +z2: Bk.Term,
  ih: args.app.Goal(f, args.app.view(f))) -> args.app.Goal(Bk.Term.App{z0, f, z2}, args.app.view(Bk.Term.App{z0, f, z2})):
  +xs0 => +ys0 =>
    ih(Con{Ev.Arg{z0, z2}, xs0}, ys0)

def args.app(t: Bk.Term, +xs: List<&2, Ev.Arg>, +ys: List<&2, Ev.Arg>) -> {Ev.Term.args(t, List.append(&2, Ev.Arg, xs, ys)) == List.append(&2, Ev.Arg, Ev.Term.args(t, xs), ys) : List<&2, Ev.Arg>}:
  Vt.term.app_ind(~(List<&2, Ev.Arg> -> List<&2, Ev.Arg> -> K.P2(List<&2, Ev.Arg>, List<&2, Ev.Arg>)), ~args.app.view,
    ~(_ => xs0 => ys0 => (List.append(&2, Ev.Arg, xs0, ys0), List.append(&2, Ev.Arg, xs0, ys0))), ~args.app.Goal,
    ~(_ => _ => _ => {==}), ~{==},
    ~args.app.on_app, t)(xs, ys)

def init.def(m: Maybe<Bk.Def>, +xs: List<&2, Ev.Arg>, +p: Ev.Arg, h: {Ev.Eval.waits(Ev.Eval.callWalk.def(m, List.append(&2, Ev.Arg, xs, Con{p, Nil{}}))) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.callWalk.def(m, xs)) == True{} : Bool}:
  match m:
    case None{}:
      h
    case Some{Bk.Def{_, _, +v, _}}:
      walk.init(v, Nil{}, xs, p, h)

def init.head(t: Bk.Term, +ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +p: Ev.Arg, h: {Ev.Eval.waits(Ev.Eval.callWalk.head(ds, t, List.append(&2, Ev.Arg, xs, Con{p, Nil{}}))) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.callWalk.head(ds, t, xs)) == True{} : Bool}:
  Vt.term.at.f(1n, K.P2(Bool, Bool), t,
    u => (Ev.Eval.waits(Ev.Eval.callWalk.head(ds, u, List.append(&2, Ev.Arg, xs, Con{p, Nil{}}))), Ev.Eval.waits(Ev.Eval.callWalk.head(ds, u, xs))),
    _ => (False{}, False{}),
    _ => r => @h0: {K.p2.fst(Bool, Bool, r) == True{} : Bool} -> {K.p2.snd(Bool, Bool, r) == True{} : Bool},
    _ => h0 => h0, {==},
    z0 => h0 => init.def(Ev.Book.get(ds, z0), xs, p, h0))(h)

# the function of a call that waits is a value
def fun.val(f: Bk.Term, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +x: Bk.Term, v: {Ev.Eval.vals(ds, f, True{}) == True{} : Bool}, w: {Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, f, x})) == True{} : Bool}) -> {Ev.Eval.vals(ds, f, False{}) == True{} : Bool}:
  Vt.term.at.f2(1n, 8n, Bool, f, u => Ev.Eval.vals(ds, u, True{}), _ => False{},
    u => r => @v0: {r == True{} : Bool} -> @w0: {Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, u, x})) == True{} : Bool} -> {Ev.Eval.vals(ds, u, False{}) == True{} : Bool},
    u => v0 => _ => K.ff({Ev.Eval.vals(ds, u, False{}) == True{} : Bool}, v0), {==},
    z0 => _ => w0 => init.head(Ev.Term.head(Bk.Term.Ref{z0}), ds, Ev.Term.args(Bk.Term.Ref{z0}, Nil{}), Ev.Arg{q, x}, (%args.app(Bk.Term.Ref{z0}, Nil{}, Con{Ev.Arg{q, x}, Nil{}}) : {Ev.Eval.waits(Ev.Eval.callWalk.head(ds, Ev.Term.head(Bk.Term.Ref{z0}), _)) == True{} : Bool}; w0)),
    z0 => z1 => z2 => v0 => w0 => K.and.i(Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), v0, init.head(Ev.Term.head(Bk.Term.App{z0, z1, z2}), ds, Ev.Term.args(Bk.Term.App{z0, z1, z2}, Nil{}), Ev.Arg{q, x}, (%args.app(Bk.Term.App{z0, z1, z2}, Nil{}, Con{Ev.Arg{q, x}, Nil{}}) : {Ev.Eval.waits(Ev.Eval.callWalk.head(ds, Ev.Term.head(Bk.Term.App{z0, z1, z2}), _)) == True{} : Bool}; w0))))(v, w)

def or.arg(-q: Bk.Quan, -b: Bool, hq: {Ev.Quan.live(q) == True{} : Bool}, h: {Bool.or(Bool.not(Ev.Quan.live(q)), b) == True{} : Bool}) -> {b == True{} : Bool}:
  (%hq : {Bool.or(Bool.not(_), b) == True{} : Bool}; h)

def walk.def(m: Maybe<Bk.Def>, -n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, -xs: List<&2, Ev.Arg>, hd: {m == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, h: {Ev.Eval.waits(Ev.Eval.callWalk.def(m, xs)) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.walk(v, Nil{}, xs)) == True{} : Bool}:
  (%hd : {Ev.Eval.waits(Ev.Eval.callWalk.def(_, xs)) == True{} : Bool}; h)

def Term.is_ref(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

def not.ref(-G: Type, -t: Bk.Term, -k: List<&2, Word(8n)>, n: {Term.is_ref(t) == False{} : Bool}, h: {t == Bk.Term.Ref{k} : Bk.Term}) -> G:
  K.ft(G, (%h : {Term.is_ref(_) == False{} : Bool}; n))

# the call t waits, when it is a value whose head is a def
def call.waits(t: Bk.Term, +ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, hh: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}, v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> {Ev.Eval.waits(Ev.Eval.callWalk(ds, t)) == True{} : Bool}:
  Vt.term.at.f2(1n, 8n, Bool, t, u => Term.is_ref(Ev.Term.head(u)), _ => False{},
    u => r => @er: {Term.is_ref(Ev.Term.head(u)) == r : Bool} -> @h0: {Ev.Term.head(u) == Bk.Term.Ref{k} : Bk.Term} -> @v0: {Ev.Eval.vals(ds, u, False{}) == True{} : Bool} -> {Ev.Eval.waits(Ev.Eval.callWalk(ds, u)) == True{} : Bool},
    u => er => h0 => _ => not.ref({Ev.Eval.waits(Ev.Eval.callWalk(ds, u)) == True{} : Bool}, Ev.Term.head(u), k, er, h0), {==},
    _ => _ => _ => v0 => v0,
    z0 => z1 => z2 => _ => _ => v0 => K.and.r(Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), v0))({==}, hh, v)

def value.stuck(+ds: List<&2, Bk.Def>, -t0: Bk.Term, -u: Bk.Term, s: St.Step<ds, t0, u>, +t: Bk.Term, +st: {t == t0 : Bk.Term}, +v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match s:
    case St.Step.ann{+x, +T, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Ann{x, T}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Ann{x, T}, False{}) == True{} : Bool}}
      vt
    case St.Step.app_f{+q, +f, +g, +x, s, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, x}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}}
      value.stuck(ds, f, g, s, f, {==}, fun.val(f, ds, q, x, K.and.l(Ev.Eval.vals(ds, f, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), K.and.l(Bool.and(Ev.Eval.vals(ds, f, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, f, x})), vt)), K.and.r(Bool.and(Ev.Eval.vals(ds, f, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, f, x})), vt)))
    case St.Step.app_x{+q, +f, +x, +y, +vf, +hq, s, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, x}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}}
      value.stuck(ds, x, y, s, x, {==}, or.arg(q, Ev.Eval.vals(ds, x, False{}), hq, K.and.r(Ev.Eval.vals(ds, f, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), K.and.l(Bool.and(Ev.Eval.vals(ds, f, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, f, x})), vt))))
    case St.Step.beta{+p, +f, +q, +x, +vx, +hb, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, False{}) == True{} : Bool}}
      K.and.l(Ev.Eval.vals(ds, Bk.Term.Lam{p, f}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), K.and.l(Bool.and(Ev.Eval.vals(ds, Bk.Term.Lam{p, f}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x})), vt))
    case St.Step.split{+h, +q, +r, +a, +b, +vx, +hq, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, False{}) == True{} : Bool}}
      K.and.l(Ev.Eval.vals(ds, Bk.Term.Prj{h}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{})), K.and.l(Bool.and(Ev.Eval.vals(ds, Bk.Term.Prj{h}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}})), vt))
    case St.Step.hit{+k, +h, +m, +q, +hq, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, False{}) == True{} : Bool}}
      K.and.l(Ev.Eval.vals(ds, Bk.Term.Mat{k, h, m}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Bk.Term.Lab{k}, False{})), K.and.l(Bool.and(Ev.Eval.vals(ds, Bk.Term.Mat{k, h, m}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Bk.Term.Lab{k}, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}})), vt))
    case St.Step.miss{+k, +h, +m, +q, +j, +hj, +hq, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, False{}) == True{} : Bool}}
      K.and.l(Ev.Eval.vals(ds, Bk.Term.Mat{k, h, m}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Bk.Term.Lab{j}, False{})), K.and.l(Bool.and(Ev.Eval.vals(ds, Bk.Term.Mat{k, h, m}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Bk.Term.Lab{j}, False{}))), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}})), vt))
    case St.Step.call{+k, +n, +T, +v1, +o, +hh, +hd, +va, w}:
      +hk = {(%Equal.sym(Bk.Term, t, t0, st) : {Ev.Term.head(_) == Bk.Term.Ref{k} : Bk.Term}; hh) : {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}}
      %walk.def(Ev.Book.get(ds, k), n, T, v1, o, Ev.Term.args(t, Nil{}), hd, (%hk : {Ev.Eval.waits(Ev.Eval.callWalk.head(ds, _, Ev.Term.args(t, Nil{}))) == True{} : Bool}; call.waits(t, ds, k, hk, v))) : {False{} == _ : Bool}
      Equal.sym(Bool, Ev.Eval.waits(Ev.Eval.walk(v1, Nil{}, Ev.Term.args(t, Nil{}))), False{}, (%Equal.sym(List<&2, Ev.Arg>, Ev.Term.args(t, Nil{}), Ev.Term.args(t0, Nil{}), (%st : {Ev.Term.args(t, Nil{}) == Ev.Term.args(_, Nil{}) : List<&2, Ev.Arg>}; {==})) : {Ev.Eval.waits(Ev.Eval.walk(v1, Nil{}, _)) == False{} : Bool}; walk.stops(v1, Nil{}, Ev.Term.args(t0, Nil{}), u, w, v1, Nil{}, Ev.Term.args(t, Nil{}), {==}, {==}, (%st : {Ev.Term.args(t, Nil{}) == Ev.Term.args(_, Nil{}) : List<&2, Ev.Arg>}; {==}))))
    case St.Step.let_v{+q, +v1, +w, +f, +hq, s, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, v1, f}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Let{q, v1, f}, False{}) == True{} : Bool}}
      vt
    case St.Step.unlet{+q, +v1, +f, +vv, +hf, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, v1, f}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Let{q, v1, f}, False{}) == True{} : Bool}}
      vt
    case St.Step.tup_a{+q, +a, +c, +b, +hq, s, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a, b}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{}) == True{} : Bool}}
      value.stuck(ds, a, c, s, a, {==}, or.arg(q, Ev.Eval.vals(ds, a, False{}), hq, K.and.l(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, a, False{})), Ev.Eval.vals(ds, b, False{}), vt)))
    case St.Step.tup_b{+q, +a, +b, +c, +va, s, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a, b}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{}) == True{} : Bool}}
      value.stuck(ds, b, c, s, b, {==}, K.and.r(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, a, False{})), Ev.Eval.vals(ds, b, False{}), vt))
    case St.Step.rwt{+e, +c, +P, +f, s, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{e, P, f}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Rwt{e, P, f}, False{}) == True{} : Bool}}
      vt
    case St.Step.cast{+P, +f, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, False{}) == True{} : Bool}}
      vt
    case St.Step.min_a{+a, +c, +b, s, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a, b}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Min{a, b}, False{}) == True{} : Bool}}
      vt
    case St.Step.min_b{+a, +b, +c, +va, s, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a, b}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Min{a, b}, False{}) == True{} : Bool}}
      vt
    case St.Step.meet{+i, +j, +p, +q, +hi, +hj, +et, +eu}:
      +vt = {(%Equal.trans(Bk.Term, t, t0, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, st, et) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; v) : {Ev.Eval.vals(ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, False{}) == True{} : Bool}}
      vt
