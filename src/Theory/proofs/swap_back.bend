import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../live.bend as Lv
import ../swaps.bend as Sw
import ./run_value.bend as VL
import ./swap_keeps.bend as SK
import ./swap_walk.bend as SW
import ./swap_vals.bend as SV

# From the term to the swapped one
# ================================

# Data has the same form in both terms
# ------------------------------------

# a call of a def has no other form than a spine
def no_call(-G: Type, +xs: List<&2, Ev.Arg>, +k: List<&2, Word(8n)>, -s: Bk.Term, -X: Bk.Term, es: {s == Ev.Term.spine(xs, Bk.Term.Ref{k}) : Bk.Term}, ex: {s == X : Bk.Term}, h: {Nat.is_eq(SK.kind(Ev.Term.head(X)), SK.kind(Bk.Term.Ref{k})) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(SK.kind(Ev.Term.head(X)), SK.kind(Bk.Term.Ref{k})), False{}, (%ex : {True{} == Nat.is_eq(SK.kind(Ev.Term.head(_)), SK.kind(Bk.Term.Ref{k})) : Bool}; %Equal.sym(Bk.Term, s, Ev.Term.spine(xs, Bk.Term.Ref{k}), es) : {True{} == Nat.is_eq(SK.kind(Ev.Term.head(_)), SK.kind(Bk.Term.Ref{k})) : Bool}; %Equal.sym(Bk.Term, Ev.Term.head(Ev.Term.spine(xs, Bk.Term.Ref{k})), Bk.Term.Ref{k}, SV.head_spine(xs, Bk.Term.Ref{k})) : {True{} == Nat.is_eq(SK.kind(_), SK.kind(Bk.Term.Ref{k})) : Bool}; {==}), h))

type Paired<-rs: List<&2, Sw.Rule>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -t: Bk.Term> is Data:
  Paired{a2: Bk.Term, b2: Bk.Term, e: {t == Bk.Term.Tup{q, a2, b2} : Bk.Term}, sa: Sw.Swap<rs, a, a2>, sb: Sw.Swap<rs, b, b2>}

def tup_q(t: Bk.Term, d: Bk.Quan) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}: q
    case _: d

def tup_a(t: Bk.Term, d: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}: a
    case _: d

def tup_b(t: Bk.Term, d: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}: b
    case _: d

def lab_k(t: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}: k
    case _: d

type SwapData<-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term> is Data:
  SwapData.rule{k1: List<&2, Word(8n)>, xs: List<&2, Ev.Arg>, et: {s == Ev.Term.spine(xs, Bk.Term.Ref{k1}) : Bk.Term}}
  SwapData.type{a0: Bk.Term, ha: {Sw.Term.is_type(a0) == True{} : Bool}, et: {s == a0 : Bk.Term}}
  SwapData.tup{q: Bk.Quan, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, sa: Sw.Swap<rs, a, a2>, sb: Sw.Swap<rs, b, b2>, et: {s == Bk.Term.Tup{q, a, b} : Bk.Term}, eu: {t == Bk.Term.Tup{q, a2, b2} : Bk.Term}}
  SwapData.lab{k: List<&2, Word(8n)>, et: {s == Bk.Term.Lab{k} : Bk.Term}, eu: {t == Bk.Term.Lab{k} : Bk.Term}}
  SwapData.rfl{et: {s == Bk.Term.Rfl{} : Bk.Term}, eu: {t == Bk.Term.Rfl{} : Bk.Term}}
  SwapData.other{u: Bk.Term, et: {s == u : Bk.Term}, nt: {Nat.is_eq(SK.kind(u), 10n) == False{} : Bool}, nl: {Nat.is_eq(SK.kind(u), 13n) == False{} : Bool}, nr: {Nat.is_eq(SK.kind(u), 17n) == False{} : Bool}}

def swap_data(-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term, w: Sw.Swap<rs, s, t>) -> SwapData<rs, s, t>:
  match w:
    case Sw.Swap.rule{_, _, +k1, _, _, _, _, _, +xs, _, _, +et, _}: SwapData.rule{k1, xs, et}
    case Sw.Swap.type{+a0, _, +ha, _, +et, _}: SwapData.type{a0, ha, et}
    case Sw.Swap.tup{+uq, +ua, +ua2, +ub, +ub2, +usa, +usb, +et, +eu}: SwapData.tup{uq, ua, ua2, ub, ub2, usa, usb, et, eu}
    case Sw.Swap.lab{+uk, +et, +eu}: SwapData.lab{uk, et, eu}
    case Sw.Swap.rfl{+et, +eu}: SwapData.rfl{et, eu}
    case Sw.Swap.var{+ui, +et, _}: SwapData.other{Bk.Term.Var{ui}, et, {==}, {==}, {==}}
    case Sw.Swap.ref{+uk, +et, _}: SwapData.other{Bk.Term.Ref{uk}, et, {==}, {==}, {==}}
    case Sw.Swap.efq{+et, _}: SwapData.other{Bk.Term.Efq{}, et, {==}, {==}, {==}}
    case Sw.Swap.ann{+ux, _, +uT, _, _, +et, _}: SwapData.other{Bk.Term.Ann{ux, uT}, et, {==}, {==}, {==}}
    case Sw.Swap.lett{+uq, +uv, _, +uf, _, _, _, +et, _}: SwapData.other{Bk.Term.Let{uq, uv, uf}, et, {==}, {==}, {==}}
    case Sw.Swap.min{+ua, _, +ub, _, _, _, +et, _}: SwapData.other{Bk.Term.Min{ua, ub}, et, {==}, {==}, {==}}
    case Sw.Swap.lam{+uq, +uf, _, _, +et, _}: SwapData.other{Bk.Term.Lam{uq, uf}, et, {==}, {==}, {==}}
    case Sw.Swap.app{+uq, +uf, _, +ux, _, _, _, +et, _}: SwapData.other{Bk.Term.App{uq, uf, ux}, et, {==}, {==}, {==}}
    case Sw.Swap.prj{+uh, _, _, +et, _}: SwapData.other{Bk.Term.Prj{uh}, et, {==}, {==}, {==}}
    case Sw.Swap.mat{+uk, +uh, _, +um, _, _, _, +et, _}: SwapData.other{Bk.Term.Mat{uk, uh, um}, et, {==}, {==}, {==}}
    case Sw.Swap.rwt{+ue, _, +uP, _, +uf, _, _, _, +et, _}: SwapData.other{Bk.Term.Rwt{ue, uP, uf}, et, {==}, {==}, {==}}

def tup.at(-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term, d: SwapData<rs, s, t>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ex: {s == Bk.Term.Tup{q, a, b} : Bk.Term}) -> Paired<rs, q, a, b, t>:
  match d:
    case SwapData.rule{+k1, +xs, +et}: no_call(Paired<rs, q, a, b, t>, xs, k1, s, Bk.Term.Tup{q, a, b}, et, ex, {==})
    case SwapData.type{+a0, +ha, +et}: K.ff(Paired<rs, q, a, b, t>, (%ex : {Sw.Term.is_type(_) == True{} : Bool}; %Equal.sym(Bk.Term, s, a0, et) : {Sw.Term.is_type(_) == True{} : Bool}; ha))
    case SwapData.tup{+uq, +ua, +ua2, +ub, +ub2, +usa, +usb, +et, +eu}:
      +e0 = {(%et : {_ == Bk.Term.Tup{q, a, b} : Bk.Term}; ex) : {Bk.Term.Tup{uq, ua, ub} == Bk.Term.Tup{q, a, b} : Bk.Term}}
      %e0 : Paired<rs, tup_q(_, q), tup_a(_, a), tup_b(_, b), t>
      Paired{ua2, ub2, eu, usa, usb}
    case SwapData.lab{+uk, +et, _}: SK.apart(Paired<rs, q, a, b, t>, s, Bk.Term.Lab{uk}, Bk.Term.Tup{q, a, b}, et, ex, {==}, {==})
    case SwapData.rfl{+et, _}: SK.apart(Paired<rs, q, a, b, t>, s, Bk.Term.Rfl{}, Bk.Term.Tup{q, a, b}, et, ex, {==}, {==})
    case SwapData.other{+u, +et, +nt, _, _}: SK.apart(Paired<rs, q, a, b, t>, s, u, Bk.Term.Tup{q, a, b}, et, ex, nt, {==})

def tup(-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term, w: Sw.Swap<rs, s, t>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ex: {s == Bk.Term.Tup{q, a, b} : Bk.Term}) -> Paired<rs, q, a, b, t>:
  tup.at(rs, s, t, swap_data(rs, s, t, w), q, a, b, ex)

def lab.at(-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term, d: SwapData<rs, s, t>, +k: List<&2, Word(8n)>, +ex: {s == Bk.Term.Lab{k} : Bk.Term}) -> {t == Bk.Term.Lab{k} : Bk.Term}:
  match d:
    case SwapData.rule{+k1, +xs, +et}: no_call({t == Bk.Term.Lab{k} : Bk.Term}, xs, k1, s, Bk.Term.Lab{k}, et, ex, {==})
    case SwapData.type{+a0, +ha, +et}: K.ff({t == Bk.Term.Lab{k} : Bk.Term}, (%ex : {Sw.Term.is_type(_) == True{} : Bool}; %Equal.sym(Bk.Term, s, a0, et) : {Sw.Term.is_type(_) == True{} : Bool}; ha))
    case SwapData.tup{+uq, +ua, _, +ub, _, _, _, +et, _}: SK.apart({t == Bk.Term.Lab{k} : Bk.Term}, s, Bk.Term.Tup{uq, ua, ub}, Bk.Term.Lab{k}, et, ex, {==}, {==})
    case SwapData.lab{+uk, +et, +eu}:
      +e0 = {(%et : {_ == Bk.Term.Lab{k} : Bk.Term}; ex) : {Bk.Term.Lab{uk} == Bk.Term.Lab{k} : Bk.Term}}
      %e0 : {t == Bk.Term.Lab{lab_k(_, k)} : Bk.Term}
      eu
    case SwapData.rfl{+et, _}: SK.apart({t == Bk.Term.Lab{k} : Bk.Term}, s, Bk.Term.Rfl{}, Bk.Term.Lab{k}, et, ex, {==}, {==})
    case SwapData.other{+u, +et, _, +nl, _}: SK.apart({t == Bk.Term.Lab{k} : Bk.Term}, s, u, Bk.Term.Lab{k}, et, ex, nl, {==})

def lab(-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term, w: Sw.Swap<rs, s, t>, +k: List<&2, Word(8n)>, +ex: {s == Bk.Term.Lab{k} : Bk.Term}) -> {t == Bk.Term.Lab{k} : Bk.Term}:
  lab.at(rs, s, t, swap_data(rs, s, t, w), k, ex)

def rfl.at(-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term, d: SwapData<rs, s, t>, +ex: {s == Bk.Term.Rfl{} : Bk.Term}) -> {t == Bk.Term.Rfl{} : Bk.Term}:
  match d:
    case SwapData.rule{+k1, +xs, +et}: no_call({t == Bk.Term.Rfl{} : Bk.Term}, xs, k1, s, Bk.Term.Rfl{}, et, ex, {==})
    case SwapData.type{+a0, +ha, +et}: K.ff({t == Bk.Term.Rfl{} : Bk.Term}, (%ex : {Sw.Term.is_type(_) == True{} : Bool}; %Equal.sym(Bk.Term, s, a0, et) : {Sw.Term.is_type(_) == True{} : Bool}; ha))
    case SwapData.tup{+uq, +ua, _, +ub, _, _, _, +et, _}: SK.apart({t == Bk.Term.Rfl{} : Bk.Term}, s, Bk.Term.Tup{uq, ua, ub}, Bk.Term.Rfl{}, et, ex, {==}, {==})
    case SwapData.lab{+uk, +et, _}: SK.apart({t == Bk.Term.Rfl{} : Bk.Term}, s, Bk.Term.Lab{uk}, Bk.Term.Rfl{}, et, ex, {==}, {==})
    case SwapData.rfl{_, +eu}: eu
    case SwapData.other{+u, +et, _, _, +nr}: SK.apart({t == Bk.Term.Rfl{} : Bk.Term}, s, u, Bk.Term.Rfl{}, et, ex, nr, {==})

def rfl(-rs: List<&2, Sw.Rule>, -s: Bk.Term, -t: Bk.Term, w: Sw.Swap<rs, s, t>, +z: Unit, +ex: {s == Bk.Term.Rfl{} : Bk.Term}) -> {t == Bk.Term.Rfl{} : Bk.Term}:
  rfl.at(rs, s, t, swap_data(rs, s, t, w), ex)

def data.part(q: Bk.Quan, -rs: List<&2, Sw.Rule>, +a: Bk.Term, +a2: Bk.Term, w: Sw.Swap<rs, a, a2>, h: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a)) == True{} : Bool}, f: @z: Bk.Term -> @s: Sw.Swap<rs, a, z> -> @h: {Ev.Term.is_data(a) == True{} : Bool} -> {Ev.Term.is_data(z) == True{} : Bool}) -> {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a2)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: f(a2, w, h)
    case Bk.Quan.Q2{}: f(a2, w, h)

def data.pair(-rs: List<&2, Sw.Rule>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -x2: Bk.Term, y: Paired<rs, q, a, b, x2>, +h: {Ev.Term.is_data(Bk.Term.Tup{q, a, b}) == True{} : Bool}, fa: @z: Bk.Term -> @s: Sw.Swap<rs, a, z> -> @h: {Ev.Term.is_data(a) == True{} : Bool} -> {Ev.Term.is_data(z) == True{} : Bool}, fb: @z: Bk.Term -> @s: Sw.Swap<rs, b, z> -> @h: {Ev.Term.is_data(b) == True{} : Bool} -> {Ev.Term.is_data(z) == True{} : Bool}) -> {Ev.Term.is_data(x2) == True{} : Bool}:
  match y:
    case Paired{+a2, +b2, +e, sa, sb}: (%Equal.sym(Bk.Term, x2, Bk.Term.Tup{q, a2, b2}, e) : {Ev.Term.is_data(_) == True{} : Bool}; K.and.i(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a2)), Ev.Term.is_data(b2), data.part(q, rs, a, a2, sa, K.and.l(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a)), Ev.Term.is_data(b), h), fa), fb(b2, sb, K.and.r(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a)), Ev.Term.is_data(b), h))))

# data goes to data
def data.goal(z: Bk.Term, b: Bool) -> Type:
  @-rs0: List<&2, Sw.Rule> -> @-x20: Bk.Term -> Sw.Swap<rs0, z, x20> -> {b == True{} : Bool} -> {Ev.Term.is_data(x20) == True{} : Bool}

def data.on_pair(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  iha: data.goal(a, Ev.Term.is_data(a)), ihb: data.goal(b, Ev.Term.is_data(b))) ->
  data.goal(Bk.Term.Tup{q, a, b}, Ev.Term.is_data(Bk.Term.Tup{q, a, b})):
  rs0 => x20 => w0 => h0 => data.pair(rs0, q, a, b, x20, tup(rs0, Bk.Term.Tup{q, a, b}, x20, w0, q, a, b, {==}), h0, (z2 => sa => ha => iha(rs0, z2, sa, ha)), (z2 => sb => hb => ihb(rs0, z2, sb, hb)))

def data.on_other(+z: Bk.Term) -> data.goal(z, False{}):
  rs0 => x20 => _ => h0 => K.ff({Ev.Term.is_data(x20) == True{} : Bool}, h0)

def data.on_lab(+k: List<&2, Word(8n)>) -> data.goal(Bk.Term.Lab{k}, True{}):
  rs0 => x20 => w0 => _ => (%Equal.sym(Bk.Term, x20, Bk.Term.Lab{k}, lab(rs0, Bk.Term.Lab{k}, x20, w0, k, {==})) : {Ev.Term.is_data(_) == True{} : Bool}; {==})

def data.on_rfl(u: Unit) -> data.goal(Bk.Term.Rfl{}, True{}):
  rs0 => x20 => w0 => _ => (%Equal.sym(Bk.Term, x20, Bk.Term.Rfl{}, rfl(rs0, Bk.Term.Rfl{}, x20, w0, Unit{}, {==})) : {Ev.Term.is_data(_) == True{} : Bool}; {==})

def data(-rs: List<&2, Sw.Rule>, x: Bk.Term, -x2: Bk.Term, w: Sw.Swap<rs, x, x2>, h: {Ev.Term.is_data(x) == True{} : Bool}) -> {Ev.Term.is_data(x2) == True{} : Bool}:
  Vt.term.data_ind(~Bool, ~Ev.Term.is_data, ~Vt.term.no_data, ~data.goal,
    ~data.on_other,
    ~{==},
    ~data.on_pair,
    ~data.on_lab,
    ~data.on_rfl, x)(rs, x2, w, h)

def fits(-rs: List<&2, Sw.Rule>, q: Bk.Quan, +x: Bk.Term, -x2: Bk.Term, w: Sw.Swap<rs, x, x2>, h: {Ev.Quan.fits(q, x) == True{} : Bool}) -> {Ev.Quan.fits(q, x2) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: data(rs, x, x2, w, h)

def binds(-rs: List<&2, Sw.Rule>, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, -x2: Bk.Term, w: Sw.Swap<rs, x, x2>, +h: {Ev.Quan.binds(p, q, x) == True{} : Bool}) -> {Ev.Quan.binds(p, q, x2) == True{} : Bool}:
  K.and.i(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x2), K.and.l(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x), h), fits(rs, p, x, x2, w, K.and.r(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x), h)))

# Walks
# -----

def Vars(-rs: List<&2, Sw.Rule>, e: List<&2, Bk.Term>, e2: List<&2, Bk.Term>) -> Data:
  match e e2:
    case Nil{} Nil{}: Unit
    case Con{+x, rest} Con{+x2, rest2}: K.P2(Sw.Swap<rs, x, x2>, Vars(rs, rest, rest2))
    case Nil{} Con{_, _}: Empty
    case Con{_, _} Nil{}: Empty

def Args(-rs: List<&2, Sw.Rule>, xs: List<&2, Ev.Arg>, xs2: List<&2, Ev.Arg>) -> Data:
  match xs xs2:
    case Nil{} Nil{}: Unit
    case Con{Ev.Arg{+q, +x}, rest} Con{Ev.Arg{+p, +x2}, rest2}: K.P2({q == p : Bk.Quan}, K.P2(Sw.Swap<rs, x, x2>, Args(rs, rest, rest2)))
    case Nil{} Con{_, _}: Empty
    case Con{_, _} Nil{}: Empty

def var_at(-rs: List<&2, Sw.Rule>, e: List<&2, Bk.Term>, e2: List<&2, Bk.Term>, v: Nat, r: Vars(rs, e, e2)) -> Sw.Swap<rs, Ev.Env.sub(e, v), Ev.Env.sub(e2, v)>:
  match e e2 v:
    case Nil{} Nil{} +v: Sw.Swap.var{v, {==}, {==}}
    case Nil{} Con{+y, +more} +v: Empty.absurd(Sw.Swap<rs, Ev.Env.sub(Nil{}, v), Ev.Env.sub(Con{y, more}, v)>, r)
    case Con{+y, +more} Nil{} +v: Empty.absurd(Sw.Swap<rs, Ev.Env.sub(Con{y, more}, v), Ev.Env.sub(Nil{}, v)>, r)
    case Con{+x, _} Con{+x2, _} 0n:
      (s, _) = r
      s
    case Con{_, rest} Con{_, rest2} 1n+i:
      (_, s) = r
      var_at(rs, rest, rest2, i, s)

def args_of(-rs: List<&2, Sw.Rule>, xs: List<&2, Ev.Arg>, xs2: List<&2, Ev.Arg>, r: SW.Passes(rs, xs, xs2)) -> Args(rs, xs, xs2):
  match xs xs2:
    case Nil{} Nil{}: Unit{}
    case Nil{} Con{Ev.Arg{+p, +y}, +more}: Empty.absurd(Args(rs, Nil{}, Con{Ev.Arg{p, y}, more}), r)
    case Con{Ev.Arg{+p, +y}, +more} Nil{}: Empty.absurd(Args(rs, Con{Ev.Arg{p, y}, more}, Nil{}), r)
    case Con{Ev.Arg{+q, +x}, rest} Con{Ev.Arg{+p, +x2}, rest2}:
      (e, r1) = r
      (ps, r2) = r1
      (s, _) = ps
      (e, (s, args_of(rs, rest, rest2, r2)))

def if_is(b: Bool, -m: Maybe<Maybe<Bk.Term>>, h: {VL.Walk.is(Ev.Eval.walk.if(b, m)) == True{} : Bool}) -> {b == True{} : Bool} & {VL.Walk.is(m) == True{} : Bool}:
  match b:
    case True{}: ({==}, h)
    case False{}: K.ff({False{} == True{} : Bool} & {VL.Walk.is(m) == True{} : Bool}, h)

def lam_is(-rs: List<&2, Sw.Rule>, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, +x2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, +sx: Sw.Swap<rs, x, x2>, g: {Ev.Quan.binds(p, q, x) == True{} : Bool} & {VL.Walk.is(Ev.Eval.walk(f, Con{x, e}, rest)) == True{} : Bool}, rec: @h: {VL.Walk.is(Ev.Eval.walk(f, Con{x, e}, rest)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(f2, Con{x2, e2}, rest2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Lam{p, f2}, e2, Con{Ev.Arg{q, x2}, rest2})) == True{} : Bool}:
  (hb, h) = g
  VL.walk_if(Ev.Quan.binds(p, q, x2), Ev.Eval.walk(f2, Con{x2, e2}, rest2), binds(rs, p, q, x, x2, sx, hb), rec(h))

def lam_at(-rs: List<&2, Sw.Rule>, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, ar: Args(rs, xs, xs2), h: {VL.Walk.is(Ev.Eval.walk(Bk.Term.Lam{p, f}, e, xs)) == True{} : Bool}, rec: @+x: Bk.Term -> @+x2: Bk.Term -> @+rest: List<&2, Ev.Arg> -> @+rest2: List<&2, Ev.Arg> -> @sx: Sw.Swap<rs, x, x2> -> @ar: Args(rs, rest, rest2) -> @h: {VL.Walk.is(Ev.Eval.walk(f, Con{x, e}, rest)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(f2, Con{x2, e2}, rest2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Lam{p, f2}, e2, xs2)) == True{} : Bool}:
  match xs xs2:
    case Nil{} Nil{}: {==}
    case Nil{} Con{Ev.Arg{+p9, +y}, +more}: Empty.absurd({VL.Walk.is(Ev.Eval.walk(Bk.Term.Lam{p, f2}, e2, Con{Ev.Arg{p9, y}, more})) == True{} : Bool}, ar)
    case Con{Ev.Arg{+p9, +y}, +more} Nil{}: Empty.absurd({VL.Walk.is(Ev.Eval.walk(Bk.Term.Lam{p, f2}, e2, Nil{})) == True{} : Bool}, ar)
    case Con{Ev.Arg{+q, +x}, +rest} Con{Ev.Arg{+q2, +x2}, +rest2}:
      (+eq, a1) = ar
      (+sx, a2) = a1
      %eq : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Lam{p, f2}, e2, Con{Ev.Arg{_, x2}, rest2})) == True{} : Bool}
      lam_is(rs, p, f, f2, e, e2, q, x, x2, rest, rest2, sx, if_is(Ev.Quan.binds(p, q, x), Ev.Eval.walk(f, Con{x, e}, rest), h), rec(x, x2, rest, rest2, sx, a2))

def prj_is(-rs: List<&2, Sw.Rule>, +g: Bk.Term, +g2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -x2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, y: Paired<rs, r, a, b, x2>, ar: Args(rs, rest, rest2), z: {Ev.Quan.live(q) == True{} : Bool} & {VL.Walk.is(Ev.Eval.walk(g, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}})) == True{} : Bool}, rec: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(g, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(g2, e2, xs2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{q, x2}, rest2})) == True{} : Bool}:
  match y:
    case Paired{+a2, +b2, +ex, sa, sb}:
      (hq, h) = z
      %Equal.sym(Bk.Term, x2, Bk.Term.Tup{r, a2, b2}, ex) : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{q, _}, rest2})) == True{} : Bool}
      VL.walk_if(Ev.Quan.live(q), Ev.Eval.walk(g2, e2, Con{Ev.Arg{Ev.Quan.fld(r, q), a2}, Con{Ev.Arg{q, b2}, rest2}}), hq, rec(Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, Con{Ev.Arg{Ev.Quan.fld(r, q), a2}, Con{Ev.Arg{q, b2}, rest2}}, ({==}, (sa, ({==}, (sb, ar)))), h))

def prj_at.tup(-rs: List<&2, Sw.Rule>, +g: Bk.Term, +g2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q: Bk.Quan, +q2: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +x2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, ar0: Args(rs, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, Con{Ev.Arg{q2, x2}, rest2}), h0: {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest})) == True{} : Bool}, rec: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(g, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(g2, e2, xs2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{q2, x2}, rest2})) == True{} : Bool}:
  (+eq, a1) = ar0
  (sx, a2) = a1
  %eq : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{_, x2}, rest2})) == True{} : Bool}
  prj_is(rs, g, g2, e, e2, q, r, a, b, x2, rest, rest2, tup(rs, Bk.Term.Tup{r, a, b}, x2, sx, r, a, b, {==}), a2, if_is(Ev.Quan.live(q), Ev.Eval.walk(g, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}), h0), rec)

def prj_at(-rs: List<&2, Sw.Rule>, +g: Bk.Term, +g2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, ar: Args(rs, xs, xs2), h: {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g}, e, xs)) == True{} : Bool}, rec: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(g, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(g2, e2, xs2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, xs2)) == True{} : Bool}:
  match xs xs2:
    case Nil{} Nil{}: {==}
    case Nil{} Con{Ev.Arg{+p9, +y}, +more}: Empty.absurd({VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{p9, y}, more})) == True{} : Bool}, ar)
    case Con{Ev.Arg{+p9, +y}, +more} Nil{}: Empty.absurd({VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Nil{})) == True{} : Bool}, ar)
    case Con{Ev.Arg{+q, x}, +rest} Con{Ev.Arg{+q2, +x2}, +rest2}:
      Vt.term.at.f(10n, Bool, x,
        z => VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{Ev.Arg{q, z}, rest})),
        _ => False{},
        z => b => (Args(rs, Con{Ev.Arg{q, z}, rest}, Con{Ev.Arg{q2, x2}, rest2}) -> {b == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{q2, x2}, rest2})) == True{} : Bool}),
        +_ => _ => h0 => K.ff({VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{q2, x2}, rest2})) == True{} : Bool}, h0),
        {==},
        +r => +a => +b => ar0 => h0 => prj_at.tup(rs, g, g2, e, e2, q, q2, r, a, b, x2, rest, rest2, ar0, h0, rec))(ar, h)

def pick_is(b: Bool, -rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +g: Bk.Term, +g2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, ar: Args(rs, rest, rest2), h: {VL.Walk.is(Ev.Eval.walk.pick(b, Ev.Eval.walk(g, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}))) == True{} : Bool}, rh: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(g, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(g2, e2, xs2)) == True{} : Bool}, rm: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(m, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(m2, e2, xs2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk.pick(b, Ev.Eval.walk(g2, e2, rest2), Ev.Eval.walk(m2, e2, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest2}))) == True{} : Bool}:
  match b:
    case True{}: rh(rest, rest2, ar, h)
    case False{}: rm(Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest2}, ({==}, (Sw.Swap.lab{j, {==}, {==}}, ar)), h)

def mat_is(-rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +g: Bk.Term, +g2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q: Bk.Quan, +j: List<&2, Word(8n)>, -x2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, +ex: {x2 == Bk.Term.Lab{j} : Bk.Term}, ar: Args(rs, rest, rest2), z: {Ev.Quan.live(q) == True{} : Bool} & {VL.Walk.is(Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(g, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}))) == True{} : Bool}, rh: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(g, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(g2, e2, xs2)) == True{} : Bool}, rm: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(m, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(m2, e2, xs2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{q, x2}, rest2})) == True{} : Bool}:
  (hq, h) = z
  %Equal.sym(Bk.Term, x2, Bk.Term.Lab{j}, ex) : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{q, _}, rest2})) == True{} : Bool}
  VL.walk_if(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(g2, e2, rest2), Ev.Eval.walk(m2, e2, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest2})), hq, pick_is(Sd.Name.is_eq(j, k), rs, k, g, g2, m, m2, e, e2, q, j, rest, rest2, ar, h, rh, rm))

def mat_at.lab(-rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +g: Bk.Term, +g2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q: Bk.Quan, +q2: Bk.Quan, +j: List<&2, Word(8n)>, +x2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, ar0: Args(rs, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, Con{Ev.Arg{q2, x2}, rest2}), h0: {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})) == True{} : Bool}, rh: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(g, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(g2, e2, xs2)) == True{} : Bool}, rm: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(m, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(m2, e2, xs2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{q2, x2}, rest2})) == True{} : Bool}:
  (+eq, a1) = ar0
  (sx, a2) = a1
  %eq : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{_, x2}, rest2})) == True{} : Bool}
  mat_is(rs, k, g, g2, m, m2, e, e2, q, j, x2, rest, rest2, lab(rs, Bk.Term.Lab{j}, x2, sx, j, {==}), a2, if_is(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(g, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})), h0), rh, rm)

def mat_at(-rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +g: Bk.Term, +g2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, ar: Args(rs, xs, xs2), h: {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, xs)) == True{} : Bool}, rh: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(g, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(g2, e2, xs2)) == True{} : Bool}, rm: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Args(rs, xs, xs2) -> @h: {VL.Walk.is(Ev.Eval.walk(m, e, xs)) == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(m2, e2, xs2)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, xs2)) == True{} : Bool}:
  match xs xs2:
    case Nil{} Nil{}: {==}
    case Nil{} Con{Ev.Arg{+p9, +y}, +more}: Empty.absurd({VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{p9, y}, more})) == True{} : Bool}, ar)
    case Con{Ev.Arg{+p9, +y}, +more} Nil{}: Empty.absurd({VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Nil{})) == True{} : Bool}, ar)
    case Con{Ev.Arg{+q, x}, +rest} Con{Ev.Arg{+q2, +x2}, +rest2}:
      Vt.term.at.f(13n, Bool, x,
        z => VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Con{Ev.Arg{q, z}, rest})),
        _ => False{},
        z => b => (Args(rs, Con{Ev.Arg{q, z}, rest}, Con{Ev.Arg{q2, x2}, rest2}) -> {b == True{} : Bool} -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{q2, x2}, rest2})) == True{} : Bool}),
        +_ => _ => h0 => K.ff({VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{q2, x2}, rest2})) == True{} : Bool}, h0),
        {==},
        +j => ar0 => h0 => mat_at.lab(rs, k, g, g2, m, m2, e, e2, q, q2, j, x2, rest, rest2, ar0, h0, rh, rm))(ar, h)

def efq_at(-rs: List<&2, Sw.Rule>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, xs: List<&2, Ev.Arg>, xs2: List<&2, Ev.Arg>, ar: Args(rs, xs, xs2), h: {VL.Walk.is(Ev.Eval.walk(Bk.Term.Efq{}, e, xs)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(Bk.Term.Efq{}, e2, xs2)) == True{} : Bool}:
  match xs xs2:
    case Nil{} Nil{}: {==}
    case Nil{} Con{Ev.Arg{+p9, +y}, +more}: Empty.absurd({VL.Walk.is(Ev.Eval.walk(Bk.Term.Efq{}, e2, Con{Ev.Arg{p9, y}, more})) == True{} : Bool}, ar)
    case Con{Ev.Arg{+p9, +y}, +more} Nil{}: Empty.absurd({VL.Walk.is(Ev.Eval.walk(Bk.Term.Efq{}, e2, Nil{})) == True{} : Bool}, ar)
    case Con{Ev.Arg{+q, +x}, +rest} Con{Ev.Arg{+q2, +x2}, +rest2}: K.ff({VL.Walk.is(Ev.Eval.walk(Bk.Term.Efq{}, e2, Con{Ev.Arg{q2, x2}, rest2})) == True{} : Bool}, h)

def app_is(-b: Bool, -m: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, hb: {b == True{} : Bool}, h: {VL.Walk.is(Ev.Eval.walk.app(b, m, u)) == True{} : Bool}) -> {VL.Walk.is(m) == True{} : Bool}:
  (%hb : {VL.Walk.is(Ev.Eval.walk.app(_, m, u)) == True{} : Bool}; h)

# where the walk of the tree goes, that of the swapped tree does
def walk_is(-rs: List<&2, Sw.Rule>, -b0: Bk.Term, -c0: Bk.Term, w: Sw.Tree<rs, b0, c0>, +b: Bk.Term, +e0: {b0 == b : Bk.Term}, +b2: Bk.Term, +e1: {c0 == b2 : Bk.Term}, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, +er: Vars(rs, e, e2), +ar: Args(rs, xs, xs2), +h: {VL.Walk.is(Ev.Eval.walk(b, e, xs)) == True{} : Bool}) -> {VL.Walk.is(Ev.Eval.walk(b2, e2, xs2)) == True{} : Bool}:
  match w:
    case Sw.Tree.leaf{+ht, +hu, _}: (%Equal.sym(Maybe<Maybe<Bk.Term>>, Ev.Eval.walk(b2, e2, xs2), Some{Some{Ev.Term.spine(xs2, Ev.Term.subst(b2, e2, 0n))}}, SW.leaf_walk(b2, e2, xs2, (%e1 : {Lv.Term.node(_) == False{} : Bool}; hu))) : {VL.Walk.is(_) == True{} : Bool}; {==})
    case Sw.Tree.lam{+p, +f, +f2, sf, +et, +eu}:
      +tb = {Equal.trans(Bk.Term, b, b0, Bk.Term.Lam{p, f}, Equal.sym(Bk.Term, b0, b, e0), et) : {b == Bk.Term.Lam{p, f} : Bk.Term}}
      +tb2 = {Equal.trans(Bk.Term, b2, c0, Bk.Term.Lam{p, f2}, Equal.sym(Bk.Term, c0, b2, e1), eu) : {b2 == Bk.Term.Lam{p, f2} : Bk.Term}}
      +h1 = {(%tb : {VL.Walk.is(Ev.Eval.walk(_, e, xs)) == True{} : Bool}; h) : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Lam{p, f}, e, xs)) == True{} : Bool}}
      %Equal.sym(Bk.Term, b2, Bk.Term.Lam{p, f2}, tb2) : {VL.Walk.is(Ev.Eval.walk(_, e2, xs2)) == True{} : Bool}
      lam_at(rs, p, f, f2, e, e2, xs, xs2, ar, h1, (x => x2 => rest => rest2 => sx => ar1 => h2 => walk_is(rs, f, f2, sf, f, {==}, f2, {==}, Con{x, e}, Con{x2, e2}, rest, rest2, (sx, er), ar1, h2)))
    case Sw.Tree.prj{+g, +g2, sg, +et, +eu}:
      +tb = {Equal.trans(Bk.Term, b, b0, Bk.Term.Prj{g}, Equal.sym(Bk.Term, b0, b, e0), et) : {b == Bk.Term.Prj{g} : Bk.Term}}
      +tb2 = {Equal.trans(Bk.Term, b2, c0, Bk.Term.Prj{g2}, Equal.sym(Bk.Term, c0, b2, e1), eu) : {b2 == Bk.Term.Prj{g2} : Bk.Term}}
      +h1 = {(%tb : {VL.Walk.is(Ev.Eval.walk(_, e, xs)) == True{} : Bool}; h) : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Prj{g}, e, xs)) == True{} : Bool}}
      %Equal.sym(Bk.Term, b2, Bk.Term.Prj{g2}, tb2) : {VL.Walk.is(Ev.Eval.walk(_, e2, xs2)) == True{} : Bool}
      prj_at(rs, g, g2, e, e2, xs, xs2, ar, h1, (xs1 => xs3 => ar1 => h2 => walk_is(rs, g, g2, sg, g, {==}, g2, {==}, e, e2, xs1, xs3, er, ar1, h2)))
    case Sw.Tree.mat{+k, +g, +g2, +m, +m2, sg, sm, +et, +eu}:
      +tb = {Equal.trans(Bk.Term, b, b0, Bk.Term.Mat{k, g, m}, Equal.sym(Bk.Term, b0, b, e0), et) : {b == Bk.Term.Mat{k, g, m} : Bk.Term}}
      +tb2 = {Equal.trans(Bk.Term, b2, c0, Bk.Term.Mat{k, g2, m2}, Equal.sym(Bk.Term, c0, b2, e1), eu) : {b2 == Bk.Term.Mat{k, g2, m2} : Bk.Term}}
      +h1 = {(%tb : {VL.Walk.is(Ev.Eval.walk(_, e, xs)) == True{} : Bool}; h) : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, xs)) == True{} : Bool}}
      %Equal.sym(Bk.Term, b2, Bk.Term.Mat{k, g2, m2}, tb2) : {VL.Walk.is(Ev.Eval.walk(_, e2, xs2)) == True{} : Bool}
      mat_at(rs, k, g, g2, m, m2, e, e2, xs, xs2, ar, h1, (xs1 => xs3 => ar1 => h2 => walk_is(rs, g, g2, sg, g, {==}, g2, {==}, e, e2, xs1, xs3, er, ar1, h2)), (xs1 => xs3 => ar1 => h2 => walk_is(rs, m, m2, sm, m, {==}, m2, {==}, e, e2, xs1, xs3, er, ar1, h2)))
    case Sw.Tree.efq{+et, +eu}:
      +tb = {Equal.trans(Bk.Term, b, b0, Bk.Term.Efq{}, Equal.sym(Bk.Term, b0, b, e0), et) : {b == Bk.Term.Efq{} : Bk.Term}}
      +tb2 = {Equal.trans(Bk.Term, b2, c0, Bk.Term.Efq{}, Equal.sym(Bk.Term, c0, b2, e1), eu) : {b2 == Bk.Term.Efq{} : Bk.Term}}
      +h1 = {(%tb : {VL.Walk.is(Ev.Eval.walk(_, e, xs)) == True{} : Bool}; h) : {VL.Walk.is(Ev.Eval.walk(Bk.Term.Efq{}, e, xs)) == True{} : Bool}}
      %Equal.sym(Bk.Term, b2, Bk.Term.Efq{}, tb2) : {VL.Walk.is(Ev.Eval.walk(_, e2, xs2)) == True{} : Bool}
      efq_at(rs, e, e2, xs, xs2, ar, h1)
    case Sw.Tree.app{+q, +f, +f2, +v, sf, +ht, +hu, +et, +eu}:
      +tb = {Equal.trans(Bk.Term, b, b0, Bk.Term.App{q, f, Bk.Term.Var{v}}, Equal.sym(Bk.Term, b0, b, e0), et) : {b == Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}}
      +tb2 = {Equal.trans(Bk.Term, b2, c0, Bk.Term.App{q, f2, Bk.Term.Var{v}}, Equal.sym(Bk.Term, c0, b2, e1), eu) : {b2 == Bk.Term.App{q, f2, Bk.Term.Var{v}} : Bk.Term}}
      +h1 = {(%tb : {VL.Walk.is(Ev.Eval.walk(_, e, xs)) == True{} : Bool}; h) : {VL.Walk.is(Ev.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, xs)) == True{} : Bool}}
      %Equal.sym(Bk.Term, b2, Bk.Term.App{q, f2, Bk.Term.Var{v}}, tb2) : {VL.Walk.is(Ev.Eval.walk(_, e2, xs2)) == True{} : Bool}
      VL.go_app(Ev.Term.takes(Ev.Term.head(f2)), Ev.Eval.walk(f2, e2, Con{Ev.Arg{q, Ev.Env.sub(e2, v)}, xs2}), Ev.Term.spine(xs2, Ev.Term.subst(Bk.Term.App{q, f2, Bk.Term.Var{v}}, e2, 0n)), walk_is(rs, f, f2, sf, f, {==}, f2, {==}, e, e2, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}, Con{Ev.Arg{q, Ev.Env.sub(e2, v)}, xs2}, er, ({==}, (var_at(rs, e, e2, v, er), ar)), app_is(Ev.Term.takes(Ev.Term.head(f)), Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}), Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), (%et : {Lv.Term.node(_) == True{} : Bool}; ht), h1)))
