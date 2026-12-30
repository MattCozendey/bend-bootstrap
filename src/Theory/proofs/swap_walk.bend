import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../swaps.bend as Sw
import ./run_live_alive.bend as A
import ./run_live.bend as RL
import ./swap_subst.bend as SS

# Both books take the same way through a case tree
# ================================================

# What a walk may see of an argument
# ----------------------------------

# D, when a part of the quantity q is live
def When(q: Bk.Quan, D: Data) -> Data:
  match q:
    case Bk.Quan.Q0{}: Unit
    case Bk.Quan.Q1{}: D
    case Bk.Quan.Q2{}: D

def Flag(b: Bool, D: Data) -> Data:
  match b:
    case True{}: D
    case False{}: Unit

# x has the live data of the value u: its pairs, labels and Rfl
def Seen(-rs: List<&2, Sw.Rule>, u: Bk.Term, -x: Bk.Term) -> Data:
  match u:
    case Bk.Term.Tup{+q, +a2, +b2}: Sigma<&2, &2, Bk.Term, a => Sigma<&2, &2, Bk.Term, b => K.P2({x == Bk.Term.Tup{q, a, b} : Bk.Term}, K.P2(Sw.Swap<rs, a, a2>, K.P2(When(q, Seen(rs, a2, a)), K.P2(Sw.Swap<rs, b, b2>, Seen(rs, b2, b)))))>>
    case Bk.Term.Lab{+z0}: {x == Bk.Term.Lab{z0} : Bk.Term}
    case Bk.Term.Rfl{}: {x == Bk.Term.Rfl{} : Bk.Term}
    case _: Unit

# the argument x, at q, goes to x2, and both are closed
def Pass(-rs: List<&2, Sw.Rule>, q: Bk.Quan, -x: Bk.Term, x2: Bk.Term) -> Data:
  K.P2(Sw.Swap<rs, x, x2>, K.P2({Th.Term.is_closed(x, 0n) == True{} : Bool}, K.P2({Th.Term.is_closed(x2, 0n) == True{} : Bool}, When(q, Seen(rs, x2, x)))))

def Passes(-rs: List<&2, Sw.Rule>, xs: List<&2, Ev.Arg>, xs2: List<&2, Ev.Arg>) -> Data:
  match xs xs2:
    case Nil{} Nil{}: Unit
    case Con{Ev.Arg{+q, +x}, rest} Con{Ev.Arg{+p, +x2}, rest2}: K.P2({q == p : Bk.Quan}, K.P2(Pass(rs, q, x, x2), Passes(rs, rest, rest2)))
    case Nil{} Con{_, _}: Empty
    case Con{_, _} Nil{}: Empty

# the variables that the flags G allow
def Binds(-rs: List<&2, Sw.Rule>, e: List<&2, Bk.Term>, e2: List<&2, Bk.Term>, G: List<&2, Bool>) -> Data:
  match e e2 G:
    case Nil{} Nil{} _: Unit
    case Con{+x, rest} Con{+x2, rest2} Con{b, more}: K.P2(Sw.Swap<rs, x, x2>, K.P2({Th.Term.is_closed(x, 0n) == True{} : Bool}, K.P2({Th.Term.is_closed(x2, 0n) == True{} : Bool}, K.P2(Flag(b, Seen(rs, x2, x)), Binds(rs, rest, rest2, more)))))
    case Con{_, _} Con{_, _} Nil{}: Empty
    case Nil{} Con{_, _} _: Empty
    case Con{_, _} Nil{} _: Empty

def when_flag(q: Bk.Quan, b: Bool, -D: Data, h: {A.Quan.when(q, b) == True{} : Bool}, f: Flag(b, D)) -> When(q, D):
  match q b:
    case Bk.Quan.Q0{} _: Unit{}
    case Bk.Quan.Q1{} True{}: f
    case Bk.Quan.Q2{} True{}: f
    case Bk.Quan.Q1{} False{}: K.ff(When(Bk.Quan.Q1{}, D), h)
    case Bk.Quan.Q2{} False{}: K.ff(When(Bk.Quan.Q2{}, D), h)

def when_live(q: Bk.Quan, -D: Data, h: {Ev.Quan.live(q) == True{} : Bool}, w: When(q, D)) -> D:
  match q:
    case Bk.Quan.Q0{}: K.ff(D, h)
    case Bk.Quan.Q1{}: w
    case Bk.Quan.Q2{}: w

def when_in(q: Bk.Quan, -D: Data, d: D) -> When(q, D):
  match q:
    case Bk.Quan.Q0{}: Unit{}
    case Bk.Quan.Q1{}: d
    case Bk.Quan.Q2{}: d

def flag_in(b: Bool, q: Bk.Quan, -D: Data, h: {b == Ev.Quan.live(q) : Bool}, w: When(q, D)) -> Flag(b, D):
  match b q:
    case False{} _: Unit{}
    case True{} Bk.Quan.Q0{}: K.ft(Flag(True{}, D), h)
    case True{} Bk.Quan.Q1{}: w
    case True{} Bk.Quan.Q2{}: w

def when_fld(r: Bk.Quan, q: Bk.Quan, -D: Data, h: {Ev.Quan.live(q) == True{} : Bool}, w: When(r, D)) -> When(Ev.Quan.fld(r, q), D):
  match r:
    case Bk.Quan.Q0{}: Unit{}
    case Bk.Quan.Q1{}: when_in(q, D, w)
    case Bk.Quan.Q2{}: w

def bind_at(-rs: List<&2, Sw.Rule>, e: List<&2, Bk.Term>, e2: List<&2, Bk.Term>, G: List<&2, Bool>, v: Nat, q: Bk.Quan, r: Binds(rs, e, e2, G), hv: {Nat.is_lt(v, List.length(&2, Bk.Term, e)) == True{} : Bool}, al: {A.Quan.when(q, A.Flags.at(G, v)) == True{} : Bool}) -> Pass(rs, q, Ev.Env.sub(e, v), Ev.Env.sub(e2, v)):
  match e e2 G v:
    case Nil{} Nil{} _ +v: K.lt.zero(Pass(rs, q, Ev.Env.sub(Nil{}, v), Ev.Env.sub(Nil{}, v)), v, hv)
    case Nil{} Con{+y, +more} _ +v: Empty.absurd(Pass(rs, q, Ev.Env.sub(Nil{}, v), Ev.Env.sub(Con{y, more}, v)), r)
    case Con{+y, +more} Nil{} _ +v: Empty.absurd(Pass(rs, q, Ev.Env.sub(Con{y, more}, v), Ev.Env.sub(Nil{}, v)), r)
    case Con{+y, +more} Con{+y2, +more2} Nil{} +v: Empty.absurd(Pass(rs, q, Ev.Env.sub(Con{y, more}, v), Ev.Env.sub(Con{y2, more2}, v)), r)
    case Con{+x, _} Con{+x2, _} Con{+b, _} 0n:
      (s, (c, (c2, (f, _)))) = r
      (s, (c, (c2, when_flag(q, b, Seen(rs, x2, x), al, f))))
    case Con{_, rest} Con{_, rest2} Con{_, more} 1n+i:
      (_, (_, (_, (_, r4)))) = r
      bind_at(rs, rest, rest2, more, i, q, r4, hv, al)

def binds_envs(-rs: List<&2, Sw.Rule>, e: List<&2, Bk.Term>, e2: List<&2, Bk.Term>, G: List<&2, Bool>, r: Binds(rs, e, e2, G)) -> SS.Envs(rs, e, e2):
  match e e2 G:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{+y, +more} _: Empty.absurd(SS.Envs(rs, Nil{}, Con{y, more}), r)
    case Con{+y, +more} Nil{} _: Empty.absurd(SS.Envs(rs, Con{y, more}, Nil{}), r)
    case Con{+y, +more} Con{+y2, +more2} Nil{}: Empty.absurd(SS.Envs(rs, Con{y, more}, Con{y2, more2}), r)
    case Con{+x, rest} Con{+x2, rest2} Con{_, more}:
      (s, (c, (c2, (_, r4)))) = r
      (s, (c, (c2, binds_envs(rs, rest, rest2, more, r4))))

def spine_swap(-rs: List<&2, Sw.Rule>, xs: List<&2, Ev.Arg>, xs2: List<&2, Ev.Arg>, +f: Bk.Term, +f2: Bk.Term, s: Sw.Swap<rs, f, f2>, r: Passes(rs, xs, xs2)) -> Sw.Swap<rs, Ev.Term.spine(xs, f), Ev.Term.spine(xs2, f2)>:
  match xs xs2:
    case Nil{} Nil{}: s
    case Nil{} Con{+y, +more}: Empty.absurd(Sw.Swap<rs, f, Ev.Term.spine(Con{y, more}, f2)>, r)
    case Con{+y, +more} Nil{}: Empty.absurd(Sw.Swap<rs, Ev.Term.spine(Con{y, more}, f), f2>, r)
    case Con{Ev.Arg{+q, +x}, +rest} Con{Ev.Arg{+p, +x2}, +rest2}:
      (e, ((sx, _), r2)) = r
      %e : Sw.Swap<rs, Ev.Term.spine(rest, Bk.Term.App{q, f, x}), Ev.Term.spine(rest2, Bk.Term.App{_, f2, x2})>
      spine_swap(rs, rest, rest2, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x2}, Sw.Swap.app{q, f, f2, x, x2, s, sx, {==}, {==}}, r2)

# Data stays
# ----------

def data_part(q: Bk.Quan, -m: Bool, -n: Bool, -D: Data, h: {Bool.or(Bool.not(Ev.Quan.live(q)), m) == True{} : Bool}, w: When(q, D), f: D -> {m == True{} : Bool} -> {n == True{} : Bool}) -> {Bool.or(Bool.not(Ev.Quan.live(q)), n) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: f(w, h)
    case Bk.Quan.Q2{}: f(w, h)

def seen_data.tup(-rs0: List<&2, Sw.Rule>, +q: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term, -x0: Bk.Term, s0: Seen(rs0, Bk.Term.Tup{q, a2, b2}, x0), +hh: {Ev.Term.is_data(Bk.Term.Tup{q, a2, b2}) == True{} : Bool},
    iha: @-rs1: List<&2, Sw.Rule> -> @-x1: Bk.Term -> Seen(rs1, a2, x1) -> {Ev.Term.is_data(a2) == True{} : Bool} -> {Ev.Term.is_data(x1) == True{} : Bool},
    ihb: @-rs1: List<&2, Sw.Rule> -> @-x1: Bk.Term -> Seen(rs1, b2, x1) -> {Ev.Term.is_data(b2) == True{} : Bool} -> {Ev.Term.is_data(x1) == True{} : Bool}) -> {Ev.Term.is_data(x0) == True{} : Bool}:
  (+a, (+b, (ex, (_, (wa, (_, sb)))))) = s0
  (%Equal.sym(Bk.Term, x0, Bk.Term.Tup{q, a, b}, ex) : {Ev.Term.is_data(_) == True{} : Bool};
  K.and.i(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a)), Ev.Term.is_data(b),
    data_part(q, Ev.Term.is_data(a2), Ev.Term.is_data(a), Seen(rs0, a2, a), K.and.l(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a2)), Ev.Term.is_data(b2), hh), wa, (sa => ha => iha(rs0, a, sa, ha))),
    ihb(rs0, b, sb, K.and.r(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a2)), Ev.Term.is_data(b2), hh))))

def seen_data.goal(z: Bk.Term, b: Bool) -> Type:
  @-rs0: List<&2, Sw.Rule> -> @-x0: Bk.Term -> Seen(rs0, z, x0) -> {b == True{} : Bool} -> {Ev.Term.is_data(x0) == True{} : Bool}

def seen_data.on_pair(+q: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term,
  iha: seen_data.goal(a2, Ev.Term.is_data(a2)), ihb: seen_data.goal(b2, Ev.Term.is_data(b2))) ->
  seen_data.goal(Bk.Term.Tup{q, a2, b2}, Ev.Term.is_data(Bk.Term.Tup{q, a2, b2})):
  rs0 => x0 => s0 => hh => seen_data.tup(rs0, q, a2, b2, x0, s0, hh, iha, ihb)

def seen_data.on_other(+z: Bk.Term) -> seen_data.goal(z, False{}):
  rs0 => x0 => _ => h0 => K.ff({Ev.Term.is_data(x0) == True{} : Bool}, h0)

def seen_data.on_lab(+z0: List<&2, Word(8n)>) -> seen_data.goal(Bk.Term.Lab{z0}, True{}):
  rs0 => x0 => s0 => _ => (%Equal.sym(Bk.Term, x0, Bk.Term.Lab{z0}, s0) : {Ev.Term.is_data(_) == True{} : Bool}; {==})

def seen_data.on_rfl(u: Unit) -> seen_data.goal(Bk.Term.Rfl{}, True{}):
  rs0 => x0 => s0 => _ => (%Equal.sym(Bk.Term, x0, Bk.Term.Rfl{}, s0) : {Ev.Term.is_data(_) == True{} : Bool}; {==})

def seen_data(-rs: List<&2, Sw.Rule>, u: Bk.Term, -x: Bk.Term, s: Seen(rs, u, x), h: {Ev.Term.is_data(u) == True{} : Bool}) -> {Ev.Term.is_data(x) == True{} : Bool}:
  Vt.term.data_ind(~Bool, ~Ev.Term.is_data, ~Vt.term.no_data, ~seen_data.goal,
    ~seen_data.on_other,
    ~{==},
    ~seen_data.on_pair,
    ~seen_data.on_lab,
    ~seen_data.on_rfl, u)(rs, x, s, h)

def fits_same(-rs: List<&2, Sw.Rule>, q: Bk.Quan, -x: Bk.Term, +x2: Bk.Term, w: When(q, Seen(rs, x2, x)), h: {Ev.Quan.fits(q, x2) == True{} : Bool}) -> {Ev.Quan.fits(q, x) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: seen_data(rs, x2, x, w, h)

def binds_same(-rs: List<&2, Sw.Rule>, p: Bk.Quan, q: Bk.Quan, -x: Bk.Term, +x2: Bk.Term, w: When(q, Seen(rs, x2, x)), h: {Ev.Quan.binds(p, q, x2) == True{} : Bool}) -> {Ev.Quan.binds(p, q, x) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: h
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: h
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: h
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: K.ff({False{} == True{} : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: seen_data(rs, x2, x, w, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: seen_data(rs, x2, x, w, h)

# Walks
# -----

# the walk m waits, or has a leaf, as r2 does, and the leaves go to each other
type Walked<-rs: List<&2, Sw.Rule>, -m: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Bk.Term>> is Data:
  Walked.more{e: {m == Some{None{}} : Maybe<Maybe<Bk.Term>>}, er: {r2 == None{} : Maybe<Bk.Term>}}
  Walked.leaf{u: Bk.Term, u2: Bk.Term, e: {m == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, er: {r2 == Some{u2} : Maybe<Bk.Term>}, s: Sw.Swap<rs, u, u2>}

def Went(m: Maybe<Maybe<Bk.Term>>, d: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match m:
    case Some{r}: r
    case None{}: d

def went_inj(-a: Maybe<Bk.Term>, -b: Maybe<Bk.Term>, h: {Some{a} == Some{b} : Maybe<Maybe<Bk.Term>>}) -> {b == a : Maybe<Bk.Term>}:
  (%h : {Went(_, a) == a : Maybe<Bk.Term>}; {==})

def Is.none(m: Maybe<Maybe<Bk.Term>>) -> Type:
  match m:
    case Some{_}: Empty
    case None{}: Unit

def none_some(-G: Type, -b: Maybe<Bk.Term>, h: {None{} == Some{b} : Maybe<Maybe<Bk.Term>>}) -> G:
  Empty.absurd(G, (%h : Is.none(_); Unit{}))

def waits(-rs: List<&2, Sw.Rule>, -r2: Maybe<Bk.Term>, h: {Some{None{}} == Some{r2} : Maybe<Maybe<Bk.Term>>}) -> Walked<rs, Some{None{}}, r2>:
  Walked.more{{==}, went_inj(None{}, r2, h)}

def if_split(b: Bool, -m: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Bk.Term>, h: {Ev.Eval.walk.if(b, m) == Some{r2} : Maybe<Maybe<Bk.Term>>}) -> {b == True{} : Bool} & {m == Some{r2} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}: ({==}, h)
    case False{}: none_some({False{} == True{} : Bool} & {m == Some{r2} : Maybe<Maybe<Bk.Term>>}, r2, h)

def if_walked(-rs: List<&2, Sw.Rule>, -b: Bool, -m: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Bk.Term>, hb: {b == True{} : Bool}, x: Walked<rs, m, r2>) -> Walked<rs, Ev.Eval.walk.if(b, m), r2>:
  (%Equal.sym(Bool, b, True{}, hb) : Walked<rs, Ev.Eval.walk.if(_, m), r2>; x)

def leaf_app(-b: Bool, -m: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, h: {b == False{} : Bool}) -> {Ev.Eval.walk.app(b, m, u) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  (%Equal.sym(Bool, b, False{}, h) : {Ev.Eval.walk.app(_, m, u) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}; {==})

# a walk ends at a leaf
def leaf_walk(t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, h: {Lv.Term.node(t) == False{} : Bool}) -> {Ev.Eval.walk(t, e, xs) == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n))}} : Maybe<Maybe<Bk.Term>>}:
  Vt.term.at.walk(Maybe<Maybe<Bk.Term>>, t,
    z => Ev.Eval.walk(z, e, xs), z => Some{Some{Ev.Term.spine(xs, Ev.Term.subst(z, e, 0n))}},
    z => m => ({Lv.Term.node(z) == False{} : Bool} -> {m == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(z, e, 0n))}} : Maybe<Maybe<Bk.Term>>}),
    +z => _ => {==}, {==},
    +z0 => +z1 => h0 => K.ft({Ev.Eval.walk(Bk.Term.Lam{z0, z1}, e, xs) == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, 0n))}} : Maybe<Maybe<Bk.Term>>}, h0),
    +q => +f => +x => Vt.term.at.f(0n, Maybe<Maybe<Bk.Term>>, x,
      y => Ev.Eval.walk(Bk.Term.App{q, f, y}, e, xs), y => Some{Some{Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, y}, e, 0n))}},
      y => m => ({Lv.Term.node(Bk.Term.App{q, f, y}) == False{} : Bool} -> {m == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, y}, e, 0n))}} : Maybe<Maybe<Bk.Term>>}),
      +y => _ => {==}, {==},
      +v => h0 => leaf_app(Ev.Term.takes(Ev.Term.head(f)), Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}), Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), h0)),
    +z0 => h0 => K.ft({Ev.Eval.walk(Bk.Term.Prj{z0}, e, xs) == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Prj{z0}, e, 0n))}} : Maybe<Maybe<Bk.Term>>}, h0),
    +z0 => +z1 => +z2 => h0 => K.ft({Ev.Eval.walk(Bk.Term.Mat{z0, z1, z2}, e, xs) == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, 0n))}} : Maybe<Maybe<Bk.Term>>}, h0),
    h0 => K.ft({Ev.Eval.walk(Bk.Term.Efq{}, e, xs) == Some{Some{Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Efq{}, e, 0n))}} : Maybe<Maybe<Bk.Term>>}, h0))(h)

def at_leaf(-rs: List<&2, Sw.Rule>, +b: Bk.Term, +b2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, ht: {Lv.Term.node(b) == False{} : Bool}, hu: {Lv.Term.node(b2) == False{} : Bool}, s: Sw.Swap<rs, Ev.Term.subst(b, e, 0n), Ev.Term.subst(b2, e2, 0n)>, ar: Passes(rs, xs, xs2), h: {Ev.Eval.walk(b2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>}) -> Walked<rs, Ev.Eval.walk(b, e, xs), r2>:
  Walked.leaf{Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(xs2, Ev.Term.subst(b2, e2, 0n)), leaf_walk(b, e, xs, ht),
    went_inj(Some{Ev.Term.spine(xs2, Ev.Term.subst(b2, e2, 0n))}, r2, (%leaf_walk(b2, e2, xs2, hu) : {_ == Some{r2} : Maybe<Maybe<Bk.Term>>}; h)), spine_swap(rs, xs, xs2, Ev.Term.subst(b, e, 0n), Ev.Term.subst(b2, e2, 0n), s, ar)}

def lam_same(-rs: List<&2, Sw.Rule>, +p: Bk.Quan, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +G: List<&2, Bool>, +x: Bk.Term, +x2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, +er: Binds(rs, e, e2, G), +px: Pass(rs, q, x, x2), ar: Passes(rs, rest, rest2),
    g: {Ev.Quan.binds(p, q, x2) == True{} : Bool} & {Ev.Eval.walk(f2, Con{x2, e2}, rest2) == Some{r2} : Maybe<Maybe<Bk.Term>>},
    rec: @er: Binds(rs, Con{x, e}, Con{x2, e2}, Con{Ev.Quan.live(p), G}) -> @ar: Passes(rs, rest, rest2) -> @h: {Ev.Eval.walk(f2, Con{x2, e2}, rest2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(f, Con{x, e}, rest), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Lam{p, f}, e, Con{Ev.Arg{q, x}, rest}), r2>:
  (+s, (+c, (+c2, +w))) = px
  (+hb, h) = g
  +hx = {binds_same(rs, p, q, x, x2, w, hb) : {Ev.Quan.binds(p, q, x) == True{} : Bool}}
  if_walked(rs, Ev.Quan.binds(p, q, x), Ev.Eval.walk(f, Con{x, e}, rest), r2, hx, rec((s, (c, (c2, (flag_in(Ev.Quan.live(p), q, Seen(rs, x2, x), RL.binds.live(p, q, x, hx), w), er)))), ar, h))

def at_lam(-rs: List<&2, Sw.Rule>, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +G: List<&2, Bool>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, +er: Binds(rs, e, e2, G), ar: Passes(rs, xs, xs2), h: {Ev.Eval.walk(Bk.Term.Lam{p, f2}, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>},
    rec: @+x: Bk.Term -> @+x2: Bk.Term -> @+rest: List<&2, Ev.Arg> -> @+rest2: List<&2, Ev.Arg> -> @er: Binds(rs, Con{x, e}, Con{x2, e2}, Con{Ev.Quan.live(p), G}) -> @ar: Passes(rs, rest, rest2) -> @h: {Ev.Eval.walk(f2, Con{x2, e2}, rest2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(f, Con{x, e}, rest), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Lam{p, f}, e, xs), r2>:
  match xs xs2:
    case Nil{} Nil{}: waits(rs, r2, h)
    case Nil{} Con{+y, +more}: Empty.absurd(Walked<rs, Ev.Eval.walk(Bk.Term.Lam{p, f}, e, Nil{}), r2>, ar)
    case Con{+y, +more} Nil{}: Empty.absurd(Walked<rs, Ev.Eval.walk(Bk.Term.Lam{p, f}, e, Con{y, more}), r2>, ar)
    case Con{Ev.Arg{+q, +x}, +rest} Con{Ev.Arg{+q2, +x2}, +rest2}:
      (+eq, (px, a2)) = ar
      lam_same(rs, p, q, f, f2, e, e2, G, x, x2, rest, rest2, r2, er, px, a2, if_split(Ev.Quan.binds(p, q, x2), Ev.Eval.walk(f2, Con{x2, e2}, rest2), r2, (%Equal.sym(Bk.Quan, q, q2, eq) : {Ev.Eval.walk(Bk.Term.Lam{p, f2}, e2, Con{Ev.Arg{_, x2}, rest2}) == Some{r2} : Maybe<Maybe<Bk.Term>>}; h)), rec(x, x2, rest, rest2))

def prj_pair(-rs: List<&2, Sw.Rule>, +g: Bk.Term, +g2: Bk.Term, +q: Bk.Quan, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +x: Bk.Term, +r: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, +cx2: {Th.Term.is_closed(Bk.Term.Tup{r, a2, b2}, 0n) == True{} : Bool}, se: Seen(rs, Bk.Term.Tup{r, a2, b2}, x), ar: Passes(rs, rest, rest2), +hq: {Ev.Quan.live(q) == True{} : Bool}, h: {Ev.Eval.walk(g2, e2, Con{Ev.Arg{Ev.Quan.fld(r, q), a2}, Con{Ev.Arg{q, b2}, rest2}}) == Some{r2} : Maybe<Maybe<Bk.Term>>},
    rec: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(g2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(g, e, xs), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{Ev.Arg{q, x}, rest}), r2>:
  (+a, (+b, (+ex, (sa, (wa, (sb, wb)))))) = se
  (%Equal.sym(Bk.Term, x, Bk.Term.Tup{r, a, b}, ex) : Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{Ev.Arg{q, _}, rest}), r2>;
  +ct = {(%ex : {Th.Term.is_closed(_, 0n) == True{} : Bool}; cx) : {Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)) == True{} : Bool}};
  if_walked(rs, Ev.Quan.live(q), Ev.Eval.walk(g, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}), r2, hq, rec(Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, Con{Ev.Arg{Ev.Quan.fld(r, q), a2}, Con{Ev.Arg{q, b2}, rest2}},
    ({==}, ((sa, (K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), ct), (K.and.l(Th.Term.is_closed(a2, 0n), Th.Term.is_closed(b2, 0n), cx2), when_fld(r, q, Seen(rs, a2, a), hq, wa)))),
      ({==}, ((sb, (K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), ct), (K.and.r(Th.Term.is_closed(a2, 0n), Th.Term.is_closed(b2, 0n), cx2), when_in(q, Seen(rs, b2, b), wb)))), ar)))), h)))

def prj_same(-rs: List<&2, Sw.Rule>, +g: Bk.Term, +g2: Bk.Term, +q: Bk.Quan, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +x: Bk.Term, +r: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, +cx2: {Th.Term.is_closed(Bk.Term.Tup{r, a2, b2}, 0n) == True{} : Bool}, w: When(q, Seen(rs, Bk.Term.Tup{r, a2, b2}, x)), ar: Passes(rs, rest, rest2),
    j: {Ev.Quan.live(q) == True{} : Bool} & {Ev.Eval.walk(g2, e2, Con{Ev.Arg{Ev.Quan.fld(r, q), a2}, Con{Ev.Arg{q, b2}, rest2}}) == Some{r2} : Maybe<Maybe<Bk.Term>>},
    rec: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(g2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(g, e, xs), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{Ev.Arg{q, x}, rest}), r2>:
  (+hq, h) = j
  prj_pair(rs, g, g2, q, e, e2, x, r, a2, b2, rest, rest2, r2, cx, cx2, when_live(q, Seen(rs, Bk.Term.Tup{r, a2, b2}, x), hq, w), ar, hq, h, rec)

def at_prj.tup(-rs: List<&2, Sw.Rule>, +g: Bk.Term, +g2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q: Bk.Quan, +q2: Bk.Quan, +x: Bk.Term, +r: Bk.Quan, +a2: Bk.Term, +b2: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, ar0: Passes(rs, Con{Ev.Arg{q, x}, rest}, Con{Ev.Arg{q2, Bk.Term.Tup{r, a2, b2}}, rest2}), h0: {Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{q2, Bk.Term.Tup{r, a2, b2}}, rest2}) == Some{r2} : Maybe<Maybe<Bk.Term>>},
    rec: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(g2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(g, e, xs), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{Ev.Arg{q, x}, rest}), r2>:
  (+eq, ((_, (cx, (cx2, w))), a2_)) = ar0
  prj_same(rs, g, g2, q, e, e2, x, r, a2, b2, rest, rest2, r2, cx, cx2, w, a2_, if_split(Ev.Quan.live(q), Ev.Eval.walk(g2, e2, Con{Ev.Arg{Ev.Quan.fld(r, q), a2}, Con{Ev.Arg{q, b2}, rest2}}), r2, (%Equal.sym(Bk.Quan, q, q2, eq) : {Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{_, Bk.Term.Tup{r, a2, b2}}, rest2}) == Some{r2} : Maybe<Maybe<Bk.Term>>}; h0)), rec)

def at_prj(-rs: List<&2, Sw.Rule>, +g: Bk.Term, +g2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, ar: Passes(rs, xs, xs2), h: {Ev.Eval.walk(Bk.Term.Prj{g2}, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>},
    rec: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(g2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(g, e, xs), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, xs), r2>:
  match xs xs2:
    case Nil{} Nil{}: waits(rs, r2, h)
    case Nil{} Con{+y, +more}: Empty.absurd(Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, Nil{}), r2>, ar)
    case Con{+y, +more} Nil{}: Empty.absurd(Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{y, more}), r2>, ar)
    case Con{Ev.Arg{+q, +x}, +rest} Con{Ev.Arg{+q2, x2}, +rest2}:
      Vt.term.at.f(10n, Maybe<Maybe<Bk.Term>>, x2, z => Ev.Eval.walk(Bk.Term.Prj{g2}, e2, Con{Ev.Arg{q2, z}, rest2}), _ => None{},
        z => m => (Passes(rs, Con{Ev.Arg{q, x}, rest}, Con{Ev.Arg{q2, z}, rest2}) -> {m == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{Ev.Arg{q, x}, rest}), r2>),
        +_ => _ => h0 => none_some(Walked<rs, Ev.Eval.walk(Bk.Term.Prj{g}, e, Con{Ev.Arg{q, x}, rest}), r2>, r2, h0), {==},
        +r => +a2 => +b2 => ar0 => h0 => at_prj.tup(rs, g, g2, e, e2, q, q2, x, r, a2, b2, rest, rest2, r2, ar0, h0, rec))(ar, h)

def pick_same(b: Bool, -rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +g: Bk.Term, +g2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, w: When(q, Seen(rs, Bk.Term.Lab{j}, Bk.Term.Lab{j})), ar: Passes(rs, rest, rest2),
    h: {Ev.Eval.walk.pick(b, Ev.Eval.walk(g2, e2, rest2), Ev.Eval.walk(m2, e2, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest2})) == Some{r2} : Maybe<Maybe<Bk.Term>>}, rh: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(g2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(g, e, xs), r2>, rm: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(m2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(m, e, xs), r2>) -> Walked<rs, Ev.Eval.walk.pick(b, Ev.Eval.walk(g, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})), r2>:
  match b:
    case True{}: rh(rest, rest2, ar, h)
    case False{}: rm(Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest2}, ({==}, ((Sw.Swap.lab{j, {==}, {==}}, ({==}, ({==}, w))), ar)), h)

def mat_same(-rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +g: Bk.Term, +g2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +x: Bk.Term, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, w: When(q, Seen(rs, Bk.Term.Lab{j}, x)), ar: Passes(rs, rest, rest2),
    d: {Ev.Quan.live(q) == True{} : Bool} & {Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(g2, e2, rest2), Ev.Eval.walk(m2, e2, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest2})) == Some{r2} : Maybe<Maybe<Bk.Term>>}, rh: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(g2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(g, e, xs), r2>, rm: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(m2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(m, e, xs), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Con{Ev.Arg{q, x}, rest}), r2>:
  (+hq, h) = d
  (%Equal.sym(Bk.Term, x, Bk.Term.Lab{j}, when_live(q, Seen(rs, Bk.Term.Lab{j}, x), hq, w)) : Walked<rs, Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Con{Ev.Arg{q, _}, rest}), r2>;
  if_walked(rs, Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(g, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})), r2, hq,
    pick_same(Sd.Name.is_eq(j, k), rs, k, g, g2, m, m2, q, j, e, e2, rest, rest2, r2, when_in(q, Seen(rs, Bk.Term.Lab{j}, Bk.Term.Lab{j}), {==}), ar, h, rh, rm)))

def at_mat.lab(-rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +g: Bk.Term, +g2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q: Bk.Quan, +q2: Bk.Quan, +x: Bk.Term, +j: List<&2, Word(8n)>, +rest: List<&2, Ev.Arg>, +rest2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, ar0: Passes(rs, Con{Ev.Arg{q, x}, rest}, Con{Ev.Arg{q2, Bk.Term.Lab{j}}, rest2}), h0: {Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{q2, Bk.Term.Lab{j}}, rest2}) == Some{r2} : Maybe<Maybe<Bk.Term>>}, rh: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(g2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(g, e, xs), r2>, rm: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(m2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(m, e, xs), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Con{Ev.Arg{q, x}, rest}), r2>:
  (+eq, ((_, (_, (_, w))), ar2)) = ar0
  mat_same(rs, k, g, g2, m, m2, q, j, e, e2, x, rest, rest2, r2, w, ar2, if_split(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(g2, e2, rest2), Ev.Eval.walk(m2, e2, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest2})), r2, (%Equal.sym(Bk.Quan, q, q2, eq) : {Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{_, Bk.Term.Lab{j}}, rest2}) == Some{r2} : Maybe<Maybe<Bk.Term>>}; h0)), rh, rm)

def at_mat(-rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +g: Bk.Term, +g2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, ar: Passes(rs, xs, xs2), h: {Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>}, rh: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(g2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(g, e, xs), r2>, rm: @+xs: List<&2, Ev.Arg> -> @+xs2: List<&2, Ev.Arg> -> @ar: Passes(rs, xs, xs2) -> @h: {Ev.Eval.walk(m2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(m, e, xs), r2>) -> Walked<rs, Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, xs), r2>:
  match xs xs2:
    case Nil{} Nil{}: waits(rs, r2, h)
    case Nil{} Con{+y, +more}: Empty.absurd(Walked<rs, Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Nil{}), r2>, ar)
    case Con{+y, +more} Nil{}: Empty.absurd(Walked<rs, Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Con{y, more}), r2>, ar)
    case Con{Ev.Arg{+q, +x}, +rest} Con{Ev.Arg{+q2, x2}, +rest2}:
      Vt.term.at.f(13n, Maybe<Maybe<Bk.Term>>, x2, z => Ev.Eval.walk(Bk.Term.Mat{k, g2, m2}, e2, Con{Ev.Arg{q2, z}, rest2}), _ => None{},
        z => m0 => (Passes(rs, Con{Ev.Arg{q, x}, rest}, Con{Ev.Arg{q2, z}, rest2}) -> {m0 == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Con{Ev.Arg{q, x}, rest}), r2>),
        +_ => _ => h0 => none_some(Walked<rs, Ev.Eval.walk(Bk.Term.Mat{k, g, m}, e, Con{Ev.Arg{q, x}, rest}), r2>, r2, h0), {==},
        +j => ar0 => h0 => at_mat.lab(rs, k, g, g2, m, m2, e, e2, q, q2, x, j, rest, rest2, r2, ar0, h0, rh, rm))(ar, h)

def at_efq(-rs: List<&2, Sw.Rule>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, xs: List<&2, Ev.Arg>, xs2: List<&2, Ev.Arg>, -r2: Maybe<Bk.Term>, ar: Passes(rs, xs, xs2), h: {Ev.Eval.walk(Bk.Term.Efq{}, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>}) -> Walked<rs, Ev.Eval.walk(Bk.Term.Efq{}, e, xs), r2>:
  match xs xs2:
    case Nil{} Nil{}: waits(rs, r2, h)
    case Nil{} Con{Ev.Arg{+q, +y}, +more}: Empty.absurd(Walked<rs, Ev.Eval.walk(Bk.Term.Efq{}, e, Nil{}), r2>, ar)
    case Con{Ev.Arg{+q, +y}, +more} Nil{}: Empty.absurd(Walked<rs, Ev.Eval.walk(Bk.Term.Efq{}, e, Con{Ev.Arg{q, y}, more}), r2>, ar)
    case Con{+y, +more} Con{+y2, +more2}: none_some(Walked<rs, Ev.Eval.walk(Bk.Term.Efq{}, e, Con{y, more}), r2>, r2, h)

def app_walk(-b: Bool, -m: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -r2: Maybe<Bk.Term>, hb: {b == True{} : Bool}, h: {Ev.Eval.walk.app(b, m, u) == Some{r2} : Maybe<Maybe<Bk.Term>>}) -> {m == Some{r2} : Maybe<Maybe<Bk.Term>>}:
  (%hb : {Ev.Eval.walk.app(_, m, u) == Some{r2} : Maybe<Maybe<Bk.Term>>}; h)

def at_app(-rs: List<&2, Sw.Rule>, -b: Bool, -m: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -r2: Maybe<Bk.Term>, hb: {b == True{} : Bool}, x: Walked<rs, m, r2>) -> Walked<rs, Ev.Eval.walk.app(b, m, u), r2>:
  (%Equal.sym(Bool, b, True{}, hb) : Walked<rs, Ev.Eval.walk.app(_, m, u), r2>; x)

def walk_same.at(-rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, -b0: Bk.Term, -c0: Bk.Term, +b: Bk.Term, +e0: {b0 == b : Bk.Term}, +b2: Bk.Term, +e1: {c0 == b2 : Bk.Term}, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, +G: List<&2, Bool>, -r2: Maybe<Bk.Term>, +ct: {Th.Term.is_closed(b, List.length(&2, Bk.Term, e)) == True{} : Bool}, +al: {A.Term.alive(b, ds, G) == True{} : Bool}, +h: {Ev.Eval.walk(b2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>}, +X: Bk.Term, +Y: Bk.Term, +et: {b0 == X : Bk.Term}, +eu: {c0 == Y : Bk.Term},
    f: @+ct1: {Th.Term.is_closed(X, List.length(&2, Bk.Term, e)) == True{} : Bool} -> @+al1: {A.Term.alive(X, ds, G) == True{} : Bool} -> @+h1: {Ev.Eval.walk(Y, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>} -> Walked<rs, Ev.Eval.walk(X, e, xs), r2>) -> Walked<rs, Ev.Eval.walk(b, e, xs), r2>:
  +tb = {Equal.trans(Bk.Term, b, b0, X, Equal.sym(Bk.Term, b0, b, e0), et) : {b == X : Bk.Term}}
  +tb2 = {Equal.trans(Bk.Term, b2, c0, Y, Equal.sym(Bk.Term, c0, b2, e1), eu) : {b2 == Y : Bk.Term}}
  (%Equal.sym(Bk.Term, b, X, tb) : Walked<rs, Ev.Eval.walk(_, e, xs), r2>; f((%tb : {Th.Term.is_closed(_, List.length(&2, Bk.Term, e)) == True{} : Bool}; ct), (%tb : {A.Term.alive(_, ds, G) == True{} : Bool}; al), (%tb2 : {Ev.Eval.walk(_, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>}; h)))

# with related arguments and variables, the walk of the swapped tree is that of the tree
def walk_same(+rs: List<&2, Sw.Rule>, +rc: {SS.Rules.closed(rs) == True{} : Bool}, +ds: List<&2, Bk.Def>, -b0: Bk.Term, -c0: Bk.Term, w: Sw.Tree<rs, b0, c0>, +b: Bk.Term, +e0: {b0 == b : Bk.Term}, +b2: Bk.Term, +e1: {c0 == b2 : Bk.Term}, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +xs2: List<&2, Ev.Arg>, +G: List<&2, Bool>, -r2: Maybe<Bk.Term>, +er: Binds(rs, e, e2, G), +ar: Passes(rs, xs, xs2), +ct: {Th.Term.is_closed(b, List.length(&2, Bk.Term, e)) == True{} : Bool}, +al: {A.Term.alive(b, ds, G) == True{} : Bool}, +h: {Ev.Eval.walk(b2, e2, xs2) == Some{r2} : Maybe<Maybe<Bk.Term>>}) -> Walked<rs, Ev.Eval.walk(b, e, xs), r2>:
  match w:
    case Sw.Tree.leaf{+ht, +hu, +s}: at_leaf(rs, b, b2, e, e2, xs, xs2, r2, (%e0 : {Lv.Term.node(_) == False{} : Bool}; ht), (%e1 : {Lv.Term.node(_) == False{} : Bool}; hu), SS.swap.subst(rs, b, b2, (%e0 : Sw.Swap<rs, _, b2>; %e1 : Sw.Swap<rs, b0, _>; s), e, e2, 0n, binds_envs(rs, e, e2, G, er), rc), ar, h)
    case Sw.Tree.lam{+p, +f, +f2, sf, +et, +eu}: walk_same.at(rs, ds, b0, c0, b, e0, b2, e1, e, e2, xs, xs2, G, r2, ct, al, h, Bk.Term.Lam{p, f}, Bk.Term.Lam{p, f2}, et, eu, ct1 => al1 => h1 => at_lam(rs, p, f, f2, e, e2, G, xs, xs2, r2, er, ar, h1, (x => x2 => rest => rest2 => er1 => ar1 => h2 => walk_same(rs, rc, ds, f, f2, sf, f, {==}, f2, {==}, Con{x, e}, Con{x2, e2}, rest, rest2, Con{Ev.Quan.live(p), G}, r2, er1, ar1, ct1, RL.body.alive(p, f, ds, G, K.and.l(Lv.Quan.allows(p, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, G}), al1), K.and.r(Lv.Quan.allows(p, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, G}), al1)), h2))))
    case Sw.Tree.prj{+g, +g2, sg, +et, +eu}: walk_same.at(rs, ds, b0, c0, b, e0, b2, e1, e, e2, xs, xs2, G, r2, ct, al, h, Bk.Term.Prj{g}, Bk.Term.Prj{g2}, et, eu, ct1 => al1 => h1 => at_prj(rs, g, g2, e, e2, xs, xs2, r2, ar, h1, (xs1 => xs3 => ar1 => h2 => walk_same(rs, rc, ds, g, g2, sg, g, {==}, g2, {==}, e, e2, xs1, xs3, G, r2, er, ar1, ct1, al1, h2))))
    case Sw.Tree.mat{+k, +g, +g2, +m, +m2, sg, sm, +et, +eu}: walk_same.at(rs, ds, b0, c0, b, e0, b2, e1, e, e2, xs, xs2, G, r2, ct, al, h, Bk.Term.Mat{k, g, m}, Bk.Term.Mat{k, g2, m2}, et, eu, ct1 => al1 => h1 => at_mat(rs, k, g, g2, m, m2, e, e2, xs, xs2, r2, ar, h1, (xs1 => xs3 => ar1 => h2 => walk_same(rs, rc, ds, g, g2, sg, g, {==}, g2, {==}, e, e2, xs1, xs3, G, r2, er, ar1, K.and.l(Th.Term.is_closed(g, List.length(&2, Bk.Term, e)), Th.Term.is_closed(m, List.length(&2, Bk.Term, e)), ct1), K.and.l(A.Term.alive(g, ds, G), A.Term.alive(m, ds, G), al1), h2)), (xs1 => xs3 => ar1 => h2 => walk_same(rs, rc, ds, m, m2, sm, m, {==}, m2, {==}, e, e2, xs1, xs3, G, r2, er, ar1, K.and.r(Th.Term.is_closed(g, List.length(&2, Bk.Term, e)), Th.Term.is_closed(m, List.length(&2, Bk.Term, e)), ct1), K.and.r(A.Term.alive(g, ds, G), A.Term.alive(m, ds, G), al1), h2))))
    case Sw.Tree.efq{+et, +eu}: walk_same.at(rs, ds, b0, c0, b, e0, b2, e1, e, e2, xs, xs2, G, r2, ct, al, h, Bk.Term.Efq{}, Bk.Term.Efq{}, et, eu, _ => _ => h1 => at_efq(rs, e, e2, xs, xs2, r2, ar, h1))
    case Sw.Tree.app{+q, +f, +f2, +v, sf, +ht, +hu, +et, +eu}: walk_same.at(rs, ds, b0, c0, b, e0, b2, e1, e, e2, xs, xs2, G, r2, ct, al, h, Bk.Term.App{q, f, Bk.Term.Var{v}}, Bk.Term.App{q, f2, Bk.Term.Var{v}}, et, eu, ct1 => al1 => h1 => at_app(rs, Ev.Term.takes(Ev.Term.head(f)), Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}), Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), r2, (%et : {Lv.Term.node(_) == True{} : Bool}; ht), walk_same(rs, rc, ds, f, f2, sf, f, {==}, f2, {==}, e, e2, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}, Con{Ev.Arg{q, Ev.Env.sub(e2, v)}, xs2}, G, r2, er, ({==}, (bind_at(rs, e, e2, G, v, q, er, K.and.r(Th.Term.is_closed(f, List.length(&2, Bk.Term, e)), Nat.is_lt(v, List.length(&2, Bk.Term, e)), ct1), K.and.r(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v)), al1)), ar)), K.and.l(Th.Term.is_closed(f, List.length(&2, Bk.Term, e)), Nat.is_lt(v, List.length(&2, Bk.Term, e)), ct1), K.and.l(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v)), al1), app_walk(Ev.Term.takes(Ev.Term.head(f2)), Ev.Eval.walk(f2, e2, Con{Ev.Arg{q, Ev.Env.sub(e2, v)}, xs2}), Ev.Term.spine(xs2, Ev.Term.subst(Bk.Term.App{q, f2, Bk.Term.Var{v}}, e2, 0n)), r2, (%eu : {Lv.Term.node(_) == True{} : Bool}; hu), h1))))
