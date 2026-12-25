import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../../Solver/spec.bend as Sv
import ../rewrites.bend as Rw
import ../ends.bend as En
import ./typed_data.bend as TD
import ./run_live_steps.bend as St
import ./run_live.bend as RL
import ./run_type_conv.bend as RC
import ./run_ends.bend as RE
import ./run_rewrite.bend as RW
import ./swap_subst.bend as SS
import ./swap_rule.bend as SR
import ./swap_moves.bend as SM
import ./swap_walk.bend as SW
import ./swap_vals.bend as SV
import ./swap_step.bend as SP
import ./swap_back.bend as SB
import ./swap_ends.bend as SE

# Runs of swapped terms
# =====================
#
# Claim.same_end and Claim.same_run.

# The run of the swapped term
# ---------------------------

# s moves to a term that goes to u
type Followed<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -s: Bk.Term, -u: Bk.Term> is Data:
  Followed{s2: Bk.Term, m: SM.Moves<ds, s, s2>, g: {RL.Term.good(s2, ds) == True{} : Bool}, w: Sw.Swap<rs, s2, u>, g2: {RL.Term.good(u, es) == True{} : Bool}}

def follow.then(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -s: Bk.Term, +s1: Bk.Term, -u: Bk.Term, m: SM.Moves<ds, s, s1>, x: Followed<ds, rs, es, s1, u>) -> Followed<ds, rs, es, s, u>:
  match x:
    case Followed{+s2, m2, g, w, g2}:
      Followed{s2, SM.then(ds, s, s1, s2, m, m2), g, w, g2}

def follow.on(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -s: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, -v: Bk.Term, -u: Bk.Term, x: SP.Stepped<ds, rs, s, v>, rec: @+s1: Bk.Term -> @w: Sw.Swap<rs, s1, v> -> @p: TD.TypedD<ds, Nil{}, s1, T> -> @g: {RL.Term.good(s1, ds) == True{} : Bool} -> Followed<ds, rs, es, s1, u>) -> Followed<ds, rs, es, s, u>:
  match x:
    case SP.Stepped{+s1, +m, g, w}:
      follow.then(ds, rs, es, s, s1, u, m, rec(s1, w, SM.moves_type(ds, book, s, s1, m, T, p), g))

def follow.at(m: Maybe<Bk.Term>, +n: Nat, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, -s: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, -u: Bk.Term, st: @+v: Bk.Term -> @e: {m == Some{v} : Maybe<Bk.Term>} -> SP.Stepped<ds, rs, s, v>, kp: @+v: Bk.Term -> @e: {m == Some{v} : Maybe<Bk.Term>} -> {RL.Term.good(v, es) == True{} : Bool}, h: {Ev.Eval.run(n, es, m) == Some{u} : Maybe<Bk.Term>},
    rec: @+v: Bk.Term -> @g2: {RL.Term.good(v, es) == True{} : Bool} -> @h: {Ev.Eval.run(n, es, Some{v}) == Some{u} : Maybe<Bk.Term>} -> @+s1: Bk.Term -> @w: Sw.Swap<rs, s1, v> -> @p: TD.TypedD<ds, Nil{}, s1, T> -> @g: {RL.Term.good(s1, ds) == True{} : Bool} -> Followed<ds, rs, es, s1, u>) -> Followed<ds, rs, es, s, u>:
  match m:
    case None{}:
      RW.run_none(n, es, u, Followed<ds, rs, es, s, u>, h)
    case Some{+v}:
      follow.on(ds, book, rs, es, s, T, p, v, u, st(v, {==}), rec(v, kp(v, {==}), h))

# s follows the run of t to u
def follow(n: Nat, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +live2: {Cl.Book.is_live(es) == True{} : Bool}, +t: Bk.Term, +g2: {RL.Term.good(t, es) == True{} : Bool}, -u: Bk.Term, h: {Ev.Eval.run(n, es, Some{t}) == Some{u} : Maybe<Bk.Term>}, +s: Bk.Term, +T: Bk.Term, +w: Sw.Swap<rs, s, t>, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}) -> Followed<ds, rs, es, s, u>:
  match n:
    case 0n:
      +e = {Equal.cong(Maybe<Bk.Term>, Bk.Term, m => RW.Got(m, t), Some{t}, Some{u}, h) : {t == u : Bk.Term}}
      %e : Followed<ds, rs, es, s, _>
      Followed{s, SM.Moves.done{{==}}, g, w, g2}
    case 1n++m:
      follow.at(Ev.Eval.step(es, t), m, ds, book, rs, es, s, T, p, u,
        (v => e => SP.step(ds, book, live, short, rs, hold, es, defs, rc, t, v, St.step_rel(es, t, v, e), t, {==}, s, T, w, p, g, RL.good.c(t, es, g2))),
        (v => e => RL.step.keeps(es, live2, t, v, St.step_rel(es, t, v, e), t, {==}, g2)), h,
        (v => gv => hv => s1 => w1 => p1 => g1 => follow(m, ds, book, live, short, rs, hold, es, defs, rc, live2, v, gv, u, hv, s1, T, w1, p1, g1)))

# a run keeps a term good
def good.at(m: Maybe<Bk.Term>, +n: Nat, +ds: List<&2, Bk.Def>, -u: Bk.Term, kp: @+v: Bk.Term -> @e: {m == Some{v} : Maybe<Bk.Term>} -> {RL.Term.good(v, ds) == True{} : Bool}, h: {Ev.Eval.run(n, ds, m) == Some{u} : Maybe<Bk.Term>}, rec: @+v: Bk.Term -> @g: {RL.Term.good(v, ds) == True{} : Bool} -> @h: {Ev.Eval.run(n, ds, Some{v}) == Some{u} : Maybe<Bk.Term>} -> {RL.Term.good(u, ds) == True{} : Bool}) -> {RL.Term.good(u, ds) == True{} : Bool}:
  match m:
    case None{}:
      RW.run_none(n, ds, u, {RL.Term.good(u, ds) == True{} : Bool}, h)
    case Some{+v}:
      rec(v, kp(v, {==}), h)

def good(n: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +g: {RL.Term.good(t, ds) == True{} : Bool}, -u: Bk.Term, h: {Ev.Eval.run(n, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}) -> {RL.Term.good(u, ds) == True{} : Bool}:
  match n:
    case 0n:
      +e = {Equal.cong(Maybe<Bk.Term>, Bk.Term, m => RW.Got(m, t), Some{t}, Some{u}, h) : {t == u : Bk.Term}}
      %e : {RL.Term.good(_, ds) == True{} : Bool}
      g
    case 1n++m:
      good.at(Ev.Eval.step(ds, t), m, ds, u, (v => e => RL.step.keeps(ds, live, t, v, St.step_rel(ds, t, v, e), t, {==}, g)), h, (v => gv => hv => good(m, ds, live, v, gv, u, hv)))

# Plain terms
# -----------

def or.r(a: Bool, b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def tup_eq(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -c: Bk.Term, -d: Bk.Term, ea: {a == c : Bk.Term}, eb: {b == d : Bk.Term}) -> {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{q, c, d} : Bk.Term}:
  %ea : {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{q, _, d} : Bk.Term}
  %eb : {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{q, a, _} : Bk.Term}
  {==}

# a plain term is a value of any book
def plain_vals(+ds: List<&2, Bk.Def>, u: Bk.Term, h: {Sv.Term.is_plain(u) == True{} : Bool}) -> {Ev.Eval.vals(ds, u, False{}) == True{} : Bool}:
  match u:
    case Bk.Term.Var{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Var{z0}, False{}) == True{} : Bool}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Ref{z0}, False{}) == True{} : Bool}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Ann{z0, z1}, False{}) == True{} : Bool}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Let{z0, z1, z2}, False{}) == True{} : Bool}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Typ{z0}, False{}) == True{} : Bool}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Min{z0, z1}, False{}) == True{} : Bool}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.All{z0, z1, z2}, False{}) == True{} : Bool}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Lam{z0, z1}, False{}) == True{} : Bool}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, False{}) == True{} : Bool}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Sig{z0, z1, z2}, False{}) == True{} : Bool}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      +h1 = h
      K.and.i(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, False{})), Ev.Eval.vals(ds, z2, False{}), or.r(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, False{}), plain_vals(ds, z1, K.and.r(Ev.Quan.live(z0), Sv.Term.is_plain(z1), K.and.l(Bool.and(Ev.Quan.live(z0), Sv.Term.is_plain(z1)), Sv.Term.is_plain(z2), h1)))), plain_vals(ds, z2, K.and.r(Bool.and(Ev.Quan.live(z0), Sv.Term.is_plain(z1)), Sv.Term.is_plain(z2), h1)))
    case Bk.Term.Prj{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Prj{z0}, False{}) == True{} : Bool}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Enu{z0}, False{}) == True{} : Bool}, h)
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Mat{z0, z1, z2}, False{}) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Efq{}, False{}) == True{} : Bool}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Eql{z0, z1, z2}, False{}) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(ds, Bk.Term.Rwt{z0, z1, z2}, False{}) == True{} : Bool}, h)

def plain_to.tup(-rs: List<&2, Sw.Rule>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -t: Bk.Term, y: SB.Paired<rs, q, a, b, t>, fa: @+a2: Bk.Term -> @s: Sw.Swap<rs, a, a2> -> {a2 == a : Bk.Term}, fb: @+b2: Bk.Term -> @s: Sw.Swap<rs, b, b2> -> {b2 == b : Bk.Term}) -> {t == Bk.Term.Tup{q, a, b} : Bk.Term}:
  match y:
    case SB.Paired{+a2, +b2, +e, sa, sb}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a2, b2}, e) : {_ == Bk.Term.Tup{q, a, b} : Bk.Term}
      tup_eq(q, a2, b2, a, b, fa(a2, sa), fb(b2, sb))

# a plain term goes only to itself
def plain_to(-rs: List<&2, Sw.Rule>, u: Bk.Term, -t: Bk.Term, w: Sw.Swap<rs, u, t>, h: {Sv.Term.is_plain(u) == True{} : Bool}) -> {t == u : Bk.Term}:
  match u:
    case Bk.Term.Var{+z0}:
      K.ff({t == Bk.Term.Var{z0} : Bk.Term}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({t == Bk.Term.Ref{z0} : Bk.Term}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({t == Bk.Term.Ann{z0, z1} : Bk.Term}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({t == Bk.Term.Let{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({t == Bk.Term.Typ{z0} : Bk.Term}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({t == Bk.Term.Min{z0, z1} : Bk.Term}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({t == Bk.Term.All{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({t == Bk.Term.Lam{z0, z1} : Bk.Term}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({t == Bk.Term.App{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({t == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      +h1 = h
      plain_to.tup(rs, z0, z1, z2, t, SB.tup(rs, Bk.Term.Tup{z0, z1, z2}, t, w, z0, z1, z2, {==}), (a2 => sa => plain_to(rs, z1, a2, sa, K.and.r(Ev.Quan.live(z0), Sv.Term.is_plain(z1), K.and.l(Bool.and(Ev.Quan.live(z0), Sv.Term.is_plain(z1)), Sv.Term.is_plain(z2), h1)))), (b2 => sb => plain_to(rs, z2, b2, sb, K.and.r(Bool.and(Ev.Quan.live(z0), Sv.Term.is_plain(z1)), Sv.Term.is_plain(z2), h1))))
    case Bk.Term.Prj{+z0}:
      K.ff({t == Bk.Term.Prj{z0} : Bk.Term}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({t == Bk.Term.Enu{z0} : Bk.Term}, h)
    case Bk.Term.Lab{+z0}:
      SB.lab(rs, Bk.Term.Lab{z0}, t, w, z0, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({t == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ff({t == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({t == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      SB.rfl(rs, Bk.Term.Rfl{}, t, w, Unit{}, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({t == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, h)

def seen_live(q: Bk.Quan, -rs: List<&2, Sw.Rule>, -u: Bk.Term, -x: Bk.Term, h: {Ev.Quan.live(q) == True{} : Bool}, w: SW.When(q, SW.Seen(rs, u, x))) -> SW.Seen(rs, u, x):
  match q:
    case Bk.Quan.Q0{}:
      K.ff(SW.Seen(rs, u, x), h)
    case Bk.Quan.Q1{}:
      w
    case Bk.Quan.Q2{}:
      w

# what shows a plain term is that term
def plain_of(-rs: List<&2, Sw.Rule>, u: Bk.Term, -y: Bk.Term, r: SW.Seen(rs, u, y), h: {Sv.Term.is_plain(u) == True{} : Bool}) -> {y == u : Bk.Term}:
  match u:
    case Bk.Term.Var{+z0}:
      K.ff({y == Bk.Term.Var{z0} : Bk.Term}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({y == Bk.Term.Ref{z0} : Bk.Term}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({y == Bk.Term.Ann{z0, z1} : Bk.Term}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({y == Bk.Term.Let{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({y == Bk.Term.Typ{z0} : Bk.Term}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({y == Bk.Term.Min{z0, z1} : Bk.Term}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({y == Bk.Term.All{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({y == Bk.Term.Lam{z0, z1} : Bk.Term}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({y == Bk.Term.App{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({y == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+a, r1) = r
      (+b, r2) = r1
      (+e, r3) = r2
      (_, r4) = r3
      (wa, r5) = r4
      (_, sb) = r5
      +h1 = h
      %Equal.sym(Bk.Term, y, Bk.Term.Tup{z0, a, b}, e) : {_ == Bk.Term.Tup{z0, z1, z2} : Bk.Term}
      tup_eq(z0, a, b, z1, z2, plain_of(rs, z1, a, seen_live(z0, rs, z1, a, K.and.l(Ev.Quan.live(z0), Sv.Term.is_plain(z1), K.and.l(Bool.and(Ev.Quan.live(z0), Sv.Term.is_plain(z1)), Sv.Term.is_plain(z2), h1)), wa), K.and.r(Ev.Quan.live(z0), Sv.Term.is_plain(z1), K.and.l(Bool.and(Ev.Quan.live(z0), Sv.Term.is_plain(z1)), Sv.Term.is_plain(z2), h1))), plain_of(rs, z2, b, sb, K.and.r(Bool.and(Ev.Quan.live(z0), Sv.Term.is_plain(z1)), Sv.Term.is_plain(z2), h1)))
    case Bk.Term.Prj{+z0}:
      K.ff({y == Bk.Term.Prj{z0} : Bk.Term}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({y == Bk.Term.Enu{z0} : Bk.Term}, h)
    case Bk.Term.Lab{+z0}:
      r
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({y == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ff({y == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({y == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      r
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({y == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, h)

# Both runs
# ---------

# the value y of ds stands for the value u of es, and t converts with it
type Met<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t: Bk.Term, -u: Bk.Term> is Data:
  Met{y: Bk.Term, c: TD.ConvD<ds, t, y>, p: TD.TypedD<ds, Nil{}, y, T>, g: {RL.Term.good(y, ds) == True{} : Bool}, v: {Ev.Eval.vals(ds, y, False{}) == True{} : Bool}, w: Sw.Swap<rs, y, u>, r: SW.Seen(rs, u, y), g2: {RL.Term.good(u, es) == True{} : Bool}, v2: {Ev.Eval.vals(es, u, False{}) == True{} : Bool}}

def met.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, +T: Bk.Term, -t: Bk.Term, -u: Bk.Term, +s: Bk.Term, +c: TD.ConvD<ds, t, s>, +p: TD.TypedD<ds, Nil{}, s, T>, g2: {RL.Term.good(u, es) == True{} : Bool}, v2: {Ev.Eval.vals(es, u, False{}) == True{} : Bool}, x: SV.Settled<ds, rs, s, u, False{}>) -> Met<ds, rs, es, T, t, u>:
  match x:
    case SV.Settled{+y, +m, g, w, v, r}:
      Met{y, RC.conv(ds, t, s, y, c, SM.moves_conv(ds, s, y, m, s, {==})), SM.moves_type(ds, book, s, y, m, T, p), g, v, w, r, g2, v2}

def met.at(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +T: Bk.Term, -t: Bk.Term, +u: Bk.Term, +s: Bk.Term, +c: TD.ConvD<ds, t, s>, +p: TD.TypedD<ds, Nil{}, s, T>, vf: @+s: Bk.Term -> @+w: Sw.Swap<rs, s, u> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @+c: {Th.Term.is_closed(u, 0n) == True{} : Bool} -> {Ev.Eval.vals(es, u, False{}) == True{} : Bool}, x: Followed<ds, rs, es, s, u>) -> Met<ds, rs, es, T, t, u>:
  match x:
    case Followed{+s2, +m, +g, +w, +g2}:
      +p2 = {SM.moves_type(ds, book, s, s2, m, T, p) : TD.TypedD<ds, Nil{}, s2, T>}
      +cu = {RL.good.c(u, es, g2) : {Th.Term.is_closed(u, 0n) == True{} : Bool}}
      +v2 = {vf(s2, w, p2, g, cu) : {Ev.Eval.vals(es, u, False{}) == True{} : Bool}}
      met.of(ds, book, rs, es, T, t, u, s2, RC.conv(ds, t, s, s2, c, SM.moves_conv(ds, s, s2, m, s, {==})), p2, g2, v2, SV.settle(ds, book, live, short, rs, hold, es, defs, rc, s2, u, w, s2, {==}, u, {==}, False{}, T, p2, g, cu, v2))

def met(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +live2: {Cl.Book.is_live(es) == True{} : Bool}, +T: Bk.Term, -t: Bk.Term, +t2: Bk.Term, +u: Bk.Term, same: Sw.Same<ds, rs, es, T, t, t2>, +n: Nat, h: {Ev.Eval.steps(n, es, t2) == Some{u} : Maybe<Bk.Term>}, vf: @+s: Bk.Term -> @+w: Sw.Swap<rs, s, u> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @+c: {Th.Term.is_closed(u, 0n) == True{} : Bool} -> {Ev.Eval.vals(es, u, False{}) == True{} : Bool}) -> Met<ds, rs, es, T, t, u>:
  match same:
    case Sw.Same{+s, c, _, +ps, _, ls, l2, w}:
      met.at(ds, book, live, short, rs, hold, es, defs, rc, T, t, u, s, c, ps, vf, follow(n, ds, book, live, short, rs, hold, es, defs, rc, live2, t2, RL.live.good(es, t2, l2), u, h, s, T, w, ps, RL.live.good(ds, s, ls)))

# the run of the swapped term ends, at a value
type Both<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t: Bk.Term, -t2: Bk.Term> is Data:
  Both{n: Nat, u: Bk.Term, e: {Ev.Eval.steps(n, es, t2) == Some{u} : Maybe<Bk.Term>}, x: Met<ds, rs, es, T, t, u>}

def both.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +live2: {Cl.Book.is_live(es) == True{} : Bool}, +T: Bk.Term, -t: Bk.Term, +t2: Bk.Term, same: Sw.Same<ds, rs, es, T, t, t2>, x: RW.End(es, t2)) -> Both<ds, rs, es, T, t, t2>:
  match x:
    case (+n, y):
      match y:
        case (+u, z):
          match z:
            case (+e, +h):
              Both{n, u, e, met(ds, book, live, short, rs, hold, es, defs, rc, live2, T, t, t2, u, same, n, e, (s => w => p => g => c => SE.value(ds, book, live, short, rs, hold, es, defs, rc, u, s, T, w, p, g, c, h)))}

def same_live(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t: Bk.Term, -t2: Bk.Term, x: Sw.Same<ds, rs, es, T, t, t2>) -> {Cl.Term.is_live(es, t2) == True{} : Bool}:
  match x:
    case Sw.Same{_, _, _, _, _, _, l2, _}:
      l2

def both(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, -t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>) -> Both<ds, rs, es, T, t, t2>:
  match book:
    case Sw.Swapped{+typed, +live, +short, +hold, +defs, +live2, short2}:
      both.of(ds, typed, live, short, rs, hold, es, defs, SR.rules_closed(ds, rs, hold), live2, T, t, t2, same, RE.halts()(es, live2, short2, t2, same_live(ds, rs, es, T, t, t2, same)))

# the run of t ends, at a value
def ended(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, -t2: Bk.Term, same: Sw.Same<ds, rs, es, T, t, t2>) -> RW.Ended<ds, t, T>:
  match book same:
    case Sw.Swapped{+typed, +live, +short, _, _, _, _} Sw.Same{_, _, pt, _, +lt, _, _, _}:
      RW.ended(ds, typed, live, t, T, pt, lt, RE.halts()(ds, live, short, t, lt))

# One result
# ----------

def book_typed(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, book: Sw.Swapped<ds, rs, es>) -> Cl.Defs.Typed(ds, ds):
  match book:
    case Sw.Swapped{typed, _, _, _, _, _, _}:
      typed

def book_live(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, book: Sw.Swapped<ds, rs, es>) -> {Cl.Book.is_live(ds) == True{} : Bool}:
  match book:
    case Sw.Swapped{_, live, _, _, _, _, _}:
      live

def same_ran(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, -t2: Bk.Term, same: Sw.Same<ds, rs, es, T, t, t2>, -u: Bk.Term, +n: Nat, h: {Ev.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}) -> RW.Ran<ds, t, u, T>:
  match same:
    case Sw.Same{_, _, pt, _, lt, _, _, _}:
      RW.ran(n, ds, book_typed(ds, rs, es, book), book_live(ds, rs, es, book), t, u, T, pt, lt, h)

# from the slow book to the fast one
def to(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}, r: RW.Ran<ds, t, u, T>, x: Both<ds, rs, es, T, t, t2>) -> Rw.Runs(es, t2, u):
  match r x:
    case RW.Ran{+cu, +pu} Both{+n, +u2, +e, Met{+y, +c, +p, _, +v, +w, _, _, _}}:
      +ey = {RW.canon(u, ds, book_typed(ds, rs, es, book), book_live(ds, rs, es, book), plain)(y, T, pu, p, v, RC.conv(ds, y, t, u, TD.ConvD.sym(ds, t, y, c), cu)) : {y == u : Bk.Term}}
      (n, (%plain_to(rs, u, u2, (%ey : Sw.Swap<rs, _, u2>; w), plain) : {Ev.Eval.steps(n, es, t2) == Some{_} : Maybe<Bk.Term>}; e))

# from the fast book to the slow one
def back.at(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}, x: Met<ds, rs, es, T, t, u>, y: RW.Ended<ds, t, T>) -> Rw.Runs(ds, t, u):
  match x y:
    case Met{+z, +c, +p, _, _, _, +r, _, _} RW.Ended{+n, +w, +e, +cw, +pw, +vw}:
      +ez = {plain_of(rs, u, z, r, plain) : {z == u : Bk.Term}}
      +ew = {RW.canon(u, ds, book_typed(ds, rs, es, book), book_live(ds, rs, es, book), plain)(w, T, (%ez : TD.TypedD<ds, Nil{}, _, T>; p), pw, vw, RC.conv(ds, w, t, u, TD.ConvD.sym(ds, t, w, cw), (%ez : TD.ConvD<ds, t, _>; c))) : {w == u : Bk.Term}}
      (n, (%ew : {Ev.Eval.steps(n, ds, t) == Some{_} : Maybe<Bk.Term>}; e))

def back.met(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, -t: Bk.Term, +t2: Bk.Term, same: Sw.Same<ds, rs, es, T, t, t2>, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}, +n: Nat, h: {Ev.Eval.steps(n, es, t2) == Some{u} : Maybe<Bk.Term>}) -> Met<ds, rs, es, T, t, u>:
  match book:
    case Sw.Swapped{+typed, +live, +short, +hold, +defs, +live2, _}:
      met(ds, typed, live, short, rs, hold, es, defs, SR.rules_closed(ds, rs, hold), live2, T, t, t2, u, same, n, h, (s => w => p => g => c => plain_vals(es, u, plain)))

def back(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}, r: Rw.Runs(es, t2, u)) -> Rw.Runs(ds, t, u):
  match r:
    case (+n, h):
      back.at(ds, rs, es, book, T, t, u, plain, back.met(ds, rs, es, book, T, t, t2, same, u, plain, n, h), ended(ds, rs, es, book, T, t, t2, same))

def forth(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +T: Bk.Term, +t: Bk.Term, +t2: Bk.Term, +same: Sw.Same<ds, rs, es, T, t, t2>, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}, r: Rw.Runs(ds, t, u)) -> Rw.Runs(es, t2, u):
  match r:
    case (+n, h):
      to(ds, rs, es, book, T, t, t2, u, plain, same_ran(ds, rs, es, book, T, t, t2, same, u, n, h), both(ds, rs, es, book, T, t, t2, same))

# Claim.same_run
def same_run() -> Sw.Claim.same_run():
  +ds => +rs => +es => +book => +T => +t => +t2 => +same => +u => +plain =>
    ((r => forth(ds, rs, es, book, T, t, t2, same, u, plain, r)), (r => back(ds, rs, es, book, T, t, t2, same, u, plain, r)))

# Both ends
# ---------

def end.at(+ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, -T: Bk.Term, +t: Bk.Term, -t2: Bk.Term, +lt: {Cl.Term.is_live(ds, t) == True{} : Bool}, x: Both<ds, rs, es, T, t, t2>, y: RW.Ended<ds, t, T>) -> Sigma<Bk.Term, u => Sigma<Bk.Term, u2 => Sigma<Sw.Ends<ds, t, u>, _ => Sigma<Sw.Ends<es, t2, u2>, _ => Sw.Same<ds, rs, es, T, u, u2>>>>>:
  match x y:
    case Both{+n2, +u2, e2, Met{+z, c, p, g, _, sw, _, g2, v2}} RW.Ended{+n, +w, +e, cw, pw, vw}:
      (w, (u2, (Sw.Ends{n, e, vw}, (Sw.Ends{n2, e2, v2},
        Sw.Same{z, RC.conv(ds, w, t, z, TD.ConvD.sym(ds, t, w, cw), c), pw, p, RL.good.live(ds, w, good(n, ds, live, t, RL.live.good(ds, t, lt), w, e)), RL.good.live(ds, z, g), RL.good.live(es, u2, g2), sw}))))

def slow_live(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t: Bk.Term, -t2: Bk.Term, x: Sw.Same<ds, rs, es, T, t, t2>) -> {Cl.Term.is_live(ds, t) == True{} : Bool}:
  match x:
    case Sw.Same{_, _, _, _, lt, _, _, _}:
      lt

# Claim.same_end
def same_end() -> Sw.Claim.same_end():
  +ds => +rs => +es => +book => +T => +t => +t2 => +same =>
    end.at(ds, rs, es, book_live(ds, rs, es, book), T, t, t2, slow_live(ds, rs, es, T, t, t2, same), both(ds, rs, es, book, T, t, t2, same), ended(ds, rs, es, book, T, t, t2, same))
