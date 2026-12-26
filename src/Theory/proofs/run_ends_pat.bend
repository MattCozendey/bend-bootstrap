import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ./run_ends_below.bend as B

# How an argument compares to a column
# ====================================
#
# Lean: pat_below. Pat.walk is cmp, fields and visit of the kernel in one def, so this is one
# induction on it. Shown says what each answer of the three means in a run.

# what the answer w shows of x, against the piece at the path. fields never gives gt, and only
# visit gives a Bool
def Shown(mode: Lv.Walk, w: Lv.Walked, -ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -x: Bk.Term) -> Data:
  match mode w:
    case Lv.Walk.cmp{} Lv.Walked.cmp{GT{}}:
      Unit
    case Lv.Walk.cmp{} Lv.Walked.cmp{LT{}}:
      B.Below<ds, xs, j, path, x, 1n>
    case Lv.Walk.cmp{} Lv.Walked.cmp{EQ{}}:
      B.Below<ds, xs, j, path, x, 0n>
    case Lv.Walk.cmp{} _:
      Empty
    case Lv.Walk.fields{} Lv.Walked.cmp{o}:
      B.Below<ds, xs, j, path, x, B.Cmp.gap(o)>
    case Lv.Walk.fields{} Lv.Walked.bad{_}:
      Unit
    case Lv.Walk.fields{} Lv.Walked.bool{_}:
      Empty
    case Lv.Walk.visit{_} Lv.Walked.bool{True{}}:
      B.Below<ds, xs, j, path, x, 0n>
    case Lv.Walk.visit{_} Lv.Walked.bool{False{}}:
      Unit
    case Lv.Walk.visit{_} _:
      Empty

# The piece itself
# ----------------

# x is the piece as the case tree saw it
def at.below(x: Bk.Term, +ds: List<&2, Bk.Def>, +bs: List<&2, Bk.Def>, -self: Nat, -cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, s: Z.Seen(ts, e, G, xs), t: Z.Hits(hits, xs), v: {B.Maybe.vals(Z.Args.term(xs, j), ds) == True{} : Bool}, a: {A.Term.alive(x, bs, Sb.Flags.under(d, G)) == True{} : Bool}, +h: {Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, x) == True{} : Bool}) -> B.Below<ds, xs, j, path, Ev.Term.subst(x, e, d), 0n>:
  match x:
    case Bk.Term.Var{+z0}:
      +f = {B.seen.var(ts, e, G, d, z0, xs, j, path, h, s) : B.Found(A.Flags.at(G, Nat.sub(z0, d)), xs, j, path, Ev.Term.subst(Bk.Term.Var{z0}, e, d))}
      +w = Ev.Term.subst(Bk.Term.Var{z0}, e, d)
      B.below.piece(ds, xs, j, path, w,
        B.found.on(A.Flags.at(G, Nat.sub(z0, d)), xs, j, path, w, Sb.under.at(d, z0, G, B.under.lt(d, z0, ts, j, path, h), a), f),
        B.found.closed(A.Flags.at(G, Nat.sub(z0, d)), xs, j, path, w, f), B.piece.vals(path, xs, j, ds, v))
    case Bk.Term.Lab{+z0}:
      B.below.piece(ds, xs, j, path, Bk.Term.Lab{z0}, B.hits.at(hits, xs, j, path, z0, h, t), {==}, B.piece.vals(path, xs, j, ds, v))
    case Bk.Term.Ref{+z0}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Ref{z0}, e, d), 0n>, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, d), 0n>, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, d), 0n>, h)
    case Bk.Term.Typ{+z0}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Typ{z0}, e, d), 0n>, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Min{z0, z1}, e, d), 0n>, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, d), 0n>, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, d), 0n>, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.App{z0, z1, z2}, e, d), 0n>, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, d), 0n>, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, d), 0n>, h)
    case Bk.Term.Prj{+z0}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Prj{z0}, e, d), 0n>, h)
    case Bk.Term.Enu{+z0}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Enu{z0}, e, d), 0n>, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, d), 0n>, h)
    case Bk.Term.Efq{}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Efq{}, e, d), 0n>, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, d), 0n>, h)
    case Bk.Term.Rfl{}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Rfl{}, e, d), 0n>, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(B.Below<ds, xs, j, path, Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, d), 0n>, h)

# a term that the case tree saw is closed
def at.closed(x: Bk.Term, -bs: List<&2, Bk.Def>, -self: Nat, -cols: List<&2, Bool>, -hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, -xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, s: Z.Seen(ts, e, G, xs), +h: {Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, x) == True{} : Bool}) -> {Th.Term.is_closed(Ev.Term.subst(x, e, d), 0n) == True{} : Bool}:
  match x:
    case Bk.Term.Var{+z0}:
      B.found.closed(A.Flags.at(G, Nat.sub(z0, d)), xs, j, path, Ev.Term.subst(Bk.Term.Var{z0}, e, d), B.seen.var(ts, e, G, d, z0, xs, j, path, h, s))
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Ref{z0}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Typ{z0}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Min{z0, z1}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.App{z0, z1, z2}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Prj{z0}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Enu{z0}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Efq{}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Rfl{}, e, d), 0n) == True{} : Bool}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Th.Term.is_closed(Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, d), 0n) == True{} : Bool}, h)

# The answers put together
# ------------------------

def join.fields(b: Bool, -w: Lv.Walked, -ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -x: Bk.Term, eb: {b == b : Bool}, f: @y: {b == True{} : Bool} -> B.Below<ds, xs, j, path, x, 0n>, g: Shown(Lv.Walk.fields{}, w, ds, xs, j, path, x)) -> Shown(Lv.Walk.fields{}, Lv.Pat.walk.fields(b, u => w), ds, xs, j, path, x):
  match b:
    case True{}:
      f(eb)
    case False{}:
      g

def join.cmp(w: Lv.Walked, -v: List<&2, Bool> -> Lv.Walked, -ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -x: Bk.Term, f: Shown(Lv.Walk.fields{}, w, ds, xs, j, path, x), g: @bad: List<&2, Bool> -> Shown(Lv.Walk.cmp{}, Lv.Pat.walk.visited(v(bad)), ds, xs, j, path, x)) -> Shown(Lv.Walk.cmp{}, Lv.Pat.walk.cmp(w, v), ds, xs, j, path, x):
  match w:
    case Lv.Walked.cmp{LT{}}:
      f
    case Lv.Walked.cmp{EQ{}}:
      f
    case Lv.Walked.cmp{GT{}}:
      Unit{}
    case Lv.Walked.bad{bad}:
      g(bad)
    case Lv.Walked.bool{_}:
      Empty.absurd(Unit, f)

# what visit gives on the second part of a pattern
def join.visited(w: Lv.Walked, -bad: List<&2, Bool>, -ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term, f: Shown(Lv.Walk.visit{bad}, w, ds, xs, j, Con{True{}, path}, x)) -> Shown(Lv.Walk.cmp{}, Lv.Pat.walk.visited(w), ds, xs, j, path, x):
  match w:
    case Lv.Walked.bool{True{}}:
      B.below.up(True{}, ds, xs, j, path, x, 0n, f)
    case Lv.Walked.bool{False{}}:
      Unit{}
    case Lv.Walked.cmp{_}:
      Unit{}
    case Lv.Walked.bad{_}:
      Unit{}

def join.rest(w: Lv.Walked, -bad: List<&2, Bool>, -ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term, f: Shown(Lv.Walk.visit{bad}, w, ds, xs, j, Con{True{}, path}, x)) -> Shown(Lv.Walk.visit{bad}, w, ds, xs, j, path, x):
  match w:
    case Lv.Walked.bool{True{}}:
      B.below.weak(ds, xs, j, path, x, B.below.up(True{}, ds, xs, j, path, x, 0n, f))
    case Lv.Walked.bool{False{}}:
      Unit{}
    case Lv.Walked.cmp{_}:
      f
    case Lv.Walked.bad{_}:
      f

def join.found(w: Lv.Walked, +r: Lv.Walked, +bad: List<&2, Bool>, -ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term, f: Shown(Lv.Walk.cmp{}, w, ds, xs, j, Con{False{}, path}, x), g: Shown(Lv.Walk.visit{bad}, r, ds, xs, j, Con{True{}, path}, x)) -> Shown(Lv.Walk.visit{bad}, Lv.Pat.walk.found(w, u => r), ds, xs, j, path, x):
  match w:
    case Lv.Walked.cmp{LT{}}:
      B.below.weak(ds, xs, j, path, x, B.below.up(False{}, ds, xs, j, path, x, 0n, B.below.weak(ds, xs, j, Con{False{}, path}, x, f)))
    case Lv.Walked.cmp{EQ{}}:
      B.below.weak(ds, xs, j, path, x, B.below.up(False{}, ds, xs, j, path, x, 0n, f))
    case Lv.Walked.cmp{GT{}}:
      join.rest(r, bad, ds, xs, j, path, x, g)
    case Lv.Walked.bad{_}:
      join.rest(r, bad, ds, xs, j, path, x, g)
    case Lv.Walked.bool{_}:
      join.rest(r, bad, ds, xs, j, path, x, g)

def join.visit(b: Bool, +w: Lv.Walked, +r: Lv.Walked, +bad: List<&2, Bool>, -ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term, f: Shown(Lv.Walk.cmp{}, w, ds, xs, j, Con{False{}, path}, x), g: Shown(Lv.Walk.visit{bad}, r, ds, xs, j, Con{True{}, path}, x)) -> Shown(Lv.Walk.visit{bad}, Lv.Pat.walk.visit(b, u => w, u => r), ds, xs, j, path, x):
  match b:
    case True{}:
      join.rest(r, bad, ds, xs, j, path, x, g)
    case False{}:
      join.found(w, r, bad, ds, xs, j, path, x, f, g)

def join.then(w: Lv.Walked, +o: Cmp, +q: Bk.Quan, +ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +xa: Bk.Term, +xb: Bk.Term, dead: {Bool.or(Ev.Quan.live(q), Cmp.is_eq(o)) == True{} : Bool}, ng: {Cmp.is_gt(o) == False{} : Bool}, f: B.First(ds, xs, j, path, q, xa, B.Cmp.gap(o)), g: Shown(Lv.Walk.fields{}, w, ds, xs, j, Con{True{}, path}, xb)) -> Shown(Lv.Walk.fields{}, Lv.Pat.walk.then(o, w), ds, xs, j, path, Bk.Term.Tup{q, xa, xb}):
  match w g:
    case Lv.Walked.cmp{+r} B.Below{+y, +at, +vb, +cb, +lb}:
      B.tup.at(Z.Args.piece(xs, j, path), q, o, ds, xs, j, path, xa, xb, r, y, dead, ng, {==}, at, vb, cb, lb, f)
    case Lv.Walked.bad{_} _:
      Unit{}
    case Lv.Walked.bool{_} g:
      g

def first.of(q: Bk.Quan, -ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -xa: Bk.Term, -k: Nat, hq: {Ev.Quan.live(q) == True{} : Bool}, f: B.Below<ds, xs, j, Con{False{}, path}, xa, k>) -> B.First(ds, xs, j, path, q, xa, k):
  match q:
    case Bk.Quan.Q0{}:
      K.ff({Th.Term.is_closed(xa, 0n) == True{} : Bool}, hq)
    case Bk.Quan.Q1{}:
      f
    case Bk.Quan.Q2{}:
      f

def first.dead(q: Bk.Quan, -ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -xa: Bk.Term, -k: Nat, hq: {Ev.Quan.live(q) == False{} : Bool}, f: {Th.Term.is_closed(xa, 0n) == True{} : Bool}) -> B.First(ds, xs, j, path, q, xa, k):
  match q:
    case Bk.Quan.Q0{}:
      f
    case Bk.Quan.Q1{}:
      K.ft(B.Below<ds, xs, j, Con{False{}, path}, xa, k>, hq)
    case Bk.Quan.Q2{}:
      K.ft(B.Below<ds, xs, j, Con{False{}, path}, xa, k>, hq)

def when.on(q: Bk.Quan, -b: Bool, hq: {Ev.Quan.live(q) == True{} : Bool}, h: {A.Quan.when(q, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({b == True{} : Bool}, hq)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def or.live(-a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def join.live(w0: Lv.Walked, +w: Lv.Walked, +q: Bk.Quan, +ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +xa: Bk.Term, +xb: Bk.Term, +hq: {Ev.Quan.live(q) == True{} : Bool}, f: Shown(Lv.Walk.cmp{}, w0, ds, xs, j, Con{False{}, path}, xa), g: Shown(Lv.Walk.fields{}, w, ds, xs, j, Con{True{}, path}, xb)) -> Shown(Lv.Walk.fields{}, Lv.Pat.walk.pair(w0, Con{False{}, path}, o => Lv.Pat.walk.then(o, w)), ds, xs, j, path, Bk.Term.Tup{q, xa, xb}):
  match w0:
    case Lv.Walked.cmp{LT{}}:
      join.then(w, LT{}, q, ds, xs, j, path, xa, xb, or.live(Ev.Quan.live(q), False{}, hq), {==}, first.of(q, ds, xs, j, path, xa, 1n, hq, f), g)
    case Lv.Walked.cmp{EQ{}}:
      join.then(w, EQ{}, q, ds, xs, j, path, xa, xb, or.live(Ev.Quan.live(q), True{}, hq), {==}, first.of(q, ds, xs, j, path, xa, 0n, hq, f), g)
    case Lv.Walked.cmp{GT{}}:
      Unit{}
    case Lv.Walked.bad{_}:
      Unit{}
    case Lv.Walked.bool{+c}:
      Empty.absurd(Shown(Lv.Walk.fields{}, Lv.Pat.walk.pair(Lv.Walked.bool{c}, Con{False{}, path}, o => Lv.Pat.walk.then(o, w)), ds, xs, j, path, Bk.Term.Tup{q, xa, xb}), f)

def join.dead(b: Bool, +w: Lv.Walked, +q: Bk.Quan, +ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +xa: Bk.Term, +xb: Bk.Term, hq: {Ev.Quan.live(q) == False{} : Bool}, eb: {b == b : Bool}, f: @y: {b == True{} : Bool} -> {Th.Term.is_closed(xa, 0n) == True{} : Bool}, g: Shown(Lv.Walk.fields{}, w, ds, xs, j, Con{True{}, path}, xb)) -> Shown(Lv.Walk.fields{}, Lv.Pat.walk.pair(Lv.Walked.bool{b}, Con{False{}, path}, o => Lv.Pat.walk.then(o, w)), ds, xs, j, path, Bk.Term.Tup{q, xa, xb}):
  match b:
    case True{}:
      join.then(w, EQ{}, q, ds, xs, j, path, xa, xb, K.or.t(Ev.Quan.live(q)), {==}, first.dead(q, ds, xs, j, path, xa, 0n, hq, f(eb)), g)
    case False{}:
      Unit{}

def join.pair(l: Bool, +w0: Lv.Walked, +b: Bool, +w: Lv.Walked, +q: Bk.Quan, +ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +xa: Bk.Term, +xb: Bk.Term, hq: {Ev.Quan.live(q) == l : Bool}, f: @y: {Ev.Quan.live(q) == True{} : Bool} -> Shown(Lv.Walk.cmp{}, w0, ds, xs, j, Con{False{}, path}, xa), c: @y: {b == True{} : Bool} -> {Th.Term.is_closed(xa, 0n) == True{} : Bool}, g: Shown(Lv.Walk.fields{}, w, ds, xs, j, Con{True{}, path}, xb)) -> Shown(Lv.Walk.fields{}, Lv.Pat.walk.pair(Lv.Pat.walk.first(l, v => w0, v => b), Con{False{}, path}, o => Lv.Pat.walk.then(o, w)), ds, xs, j, path, Bk.Term.Tup{q, xa, xb}):
  match l:
    case True{}:
      +hh = {hq : {Ev.Quan.live(q) == True{} : Bool}}
      join.live(w0, w, q, ds, xs, j, path, xa, xb, hh, f(hh), g)
    case False{}:
      join.dead(b, w, q, ds, xs, j, path, xa, xb, hq, {==}, c, g)

# The induction
# -------------

def pat_below(+p: Lv.Pat, +step: Nat, +mode: Lv.Walk, +ds: List<&2, Bk.Def>, +bs: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +v: {B.Maybe.vals(Z.Args.term(xs, j), ds) == True{} : Bool}, +a: {A.Term.alive(x, bs, Sb.Flags.under(d, G)) == True{} : Bool}) -> Shown(mode, Lv.Pat.walk(p, step, mode, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, x), ds, xs, j, path, Ev.Term.subst(x, e, d)):
  match p step mode x:
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.cmp{} +x:
      join.cmp(Lv.Pat.walk(Lv.Pat.hole{}, z, Lv.Walk.fields{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, x), bad => Lv.Walked.bool{False{}}, ds, xs, j, path, Ev.Term.subst(x, e, d), pat_below(Lv.Pat.hole{}, z, Lv.Walk.fields{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, x, s, t, v, a), bad => Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.cmp{} _:
      Unit{}
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Var{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Var{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Var{z0}, e, d), {==}, y => at.below(Bk.Term.Var{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Ref{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Ref{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Ref{z0}, e, d), {==}, y => at.below(Bk.Term.Ref{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Ann{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Ann{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Ann{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Let{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Let{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Let{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Typ{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Typ{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Typ{z0}, e, d), {==}, y => at.below(Bk.Term.Typ{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Min{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Min{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Min{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Min{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.All{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.All{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.All{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Lam{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Lam{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Lam{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.App{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.App{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.App{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.App{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Sig{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Sig{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Sig{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Tup{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Tup{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Tup{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Prj{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Prj{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Prj{z0}, e, d), {==}, y => at.below(Bk.Term.Prj{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Enu{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Enu{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Enu{z0}, e, d), {==}, y => at.below(Bk.Term.Enu{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Lab{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Lab{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Lab{z0}, e, d), {==}, y => at.below(Bk.Term.Lab{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Mat{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Mat{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Mat{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Efq{}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Efq{}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Efq{}, e, d), {==}, y => at.below(Bk.Term.Efq{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Eql{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Eql{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Eql{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Rfl{}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Rfl{}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Rfl{}, e, d), {==}, y => at.below(Bk.Term.Rfl{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} Bk.Term.Rwt{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Rwt{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Rwt{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 0n Lv.Walk.visit{+bad} +x:
      Unit{}
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Var{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Var{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Var{z0}, e, d), {==}, y => at.below(Bk.Term.Var{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Ref{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Ref{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Ref{z0}, e, d), {==}, y => at.below(Bk.Term.Ref{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Ann{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Ann{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Ann{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Let{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Let{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Let{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Typ{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Typ{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Typ{z0}, e, d), {==}, y => at.below(Bk.Term.Typ{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Min{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Min{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Min{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Min{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.All{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.All{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.All{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Lam{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Lam{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Lam{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.App{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.App{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.App{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.App{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Sig{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Sig{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Sig{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Tup{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Tup{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Tup{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Prj{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Prj{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Prj{z0}, e, d), {==}, y => at.below(Bk.Term.Prj{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Enu{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Enu{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Enu{z0}, e, d), {==}, y => at.below(Bk.Term.Enu{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Lab{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Lab{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Lab{z0}, e, d), {==}, y => at.below(Bk.Term.Lab{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Mat{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Mat{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Mat{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Efq{}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Efq{}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Efq{}, e, d), {==}, y => at.below(Bk.Term.Efq{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Eql{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Eql{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Eql{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Rfl{}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Rfl{}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Rfl{}, e, d), {==}, y => at.below(Bk.Term.Rfl{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.fields{} Bk.Term.Rwt{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Rwt{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Rwt{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.hole{} 1n+(+z) Lv.Walk.visit{+bad} +x:
      Unit{}
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.cmp{} +x:
      join.cmp(Lv.Pat.walk(Lv.Pat.pair{pa, pb}, z, Lv.Walk.fields{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, x), bad => Lv.Pat.walk(pb, 0n, Lv.Walk.visit{bad}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{True{}, path}, x), ds, xs, j, path, Ev.Term.subst(x, e, d), pat_below(Lv.Pat.pair{pa, pb}, z, Lv.Walk.fields{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, x, s, t, v, a), +bad => join.visited(Lv.Pat.walk(pb, 0n, Lv.Walk.visit{bad}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{True{}, path}, x), bad, ds, xs, j, path, Ev.Term.subst(x, e, d), pat_below(pb, 0n, Lv.Walk.visit{bad}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{True{}, path}, x, s, t, v, a)))
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.cmp{} _:
      Unit{}
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Var{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Var{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Var{z0}, e, d), {==}, y => at.below(Bk.Term.Var{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Ref{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Ref{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Ref{z0}, e, d), {==}, y => at.below(Bk.Term.Ref{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Ann{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Ann{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Ann{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Let{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Let{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Let{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Typ{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Typ{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Typ{z0}, e, d), {==}, y => at.below(Bk.Term.Typ{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Min{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Min{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Min{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Min{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.All{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.All{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.All{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Lam{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Lam{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Lam{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.App{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.App{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.App{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.App{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Sig{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Sig{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Sig{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Tup{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Tup{z0, z1, z2}), Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(z0), v => Lv.Pat.walk(pa, 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, z1), v => Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, z1)), Con{False{}, path}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(pb, 0n, Lv.Walk.fields{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{True{}, path}, z2))), ds, xs, j, path, Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Tup{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y),
        join.pair(Ev.Quan.live(z0), Lv.Pat.walk(pa, 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, z1), Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, z1), Lv.Pat.walk(pb, 0n, Lv.Walk.fields{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{True{}, path}, z2), z0, ds, xs, j, path, Ev.Term.subst(z1, e, d), Ev.Term.subst(z2, e, d), {==}, y => pat_below(pa, 1n, Lv.Walk.cmp{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{False{}, path}, z1, s, t, v, when.on(z0, A.Term.alive(z1, bs, Sb.Flags.under(d, G)), y, K.and.l(A.Quan.when(z0, A.Term.alive(z1, bs, Sb.Flags.under(d, G))), A.Term.alive(z2, bs, Sb.Flags.under(d, G)), a))), y => at.closed(z1, bs, self, cols, hits, ts, e, G, d, xs, j, Con{False{}, path}, s, y), pat_below(pb, 0n, Lv.Walk.fields{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{True{}, path}, z2, s, t, v, K.and.r(A.Quan.when(z0, A.Term.alive(z1, bs, Sb.Flags.under(d, G))), A.Term.alive(z2, bs, Sb.Flags.under(d, G)), a))))
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Prj{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Prj{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Prj{z0}, e, d), {==}, y => at.below(Bk.Term.Prj{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Enu{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Enu{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Enu{z0}, e, d), {==}, y => at.below(Bk.Term.Enu{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Lab{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Lab{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Lab{z0}, e, d), {==}, y => at.below(Bk.Term.Lab{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Mat{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Mat{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Mat{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Efq{}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Efq{}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Efq{}, e, d), {==}, y => at.below(Bk.Term.Efq{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Eql{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Eql{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Eql{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Rfl{}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Rfl{}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Rfl{}, e, d), {==}, y => at.below(Bk.Term.Rfl{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.fields{} Bk.Term.Rwt{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Rwt{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Rwt{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 0n Lv.Walk.visit{+bad} +x:
      join.visit(Lv.Path.is_eq(bad, Con{False{}, path}), Lv.Pat.walk(pa, 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, x), Lv.Pat.walk(pb, 0n, Lv.Walk.visit{bad}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{True{}, path}, x), bad, ds, xs, j, path, Ev.Term.subst(x, e, d), pat_below(pa, 1n, Lv.Walk.cmp{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{False{}, path}, x, s, t, v, a), pat_below(pb, 0n, Lv.Walk.visit{bad}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{True{}, path}, x, s, t, v, a))
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Var{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Var{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Var{z0}, e, d), {==}, y => at.below(Bk.Term.Var{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Ref{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Ref{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Ref{z0}, e, d), {==}, y => at.below(Bk.Term.Ref{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Ann{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Ann{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Ann{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Let{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Let{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Let{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Typ{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Typ{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Typ{z0}, e, d), {==}, y => at.below(Bk.Term.Typ{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Min{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Min{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Min{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Min{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.All{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.All{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.All{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Lam{+z0, +z1}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Lam{z0, z1}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, d), {==}, y => at.below(Bk.Term.Lam{z0, z1}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.App{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.App{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.App{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.App{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Sig{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Sig{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Sig{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Tup{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Tup{z0, z1, z2}), Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(z0), v => Lv.Pat.walk(pa, 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, z1), v => Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, z1)), Con{False{}, path}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(pb, 0n, Lv.Walk.fields{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{True{}, path}, z2))), ds, xs, j, path, Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Tup{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y),
        join.pair(Ev.Quan.live(z0), Lv.Pat.walk(pa, 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, z1), Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, z1), Lv.Pat.walk(pb, 0n, Lv.Walk.fields{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{True{}, path}, z2), z0, ds, xs, j, path, Ev.Term.subst(z1, e, d), Ev.Term.subst(z2, e, d), {==}, y => pat_below(pa, 1n, Lv.Walk.cmp{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{False{}, path}, z1, s, t, v, when.on(z0, A.Term.alive(z1, bs, Sb.Flags.under(d, G)), y, K.and.l(A.Quan.when(z0, A.Term.alive(z1, bs, Sb.Flags.under(d, G))), A.Term.alive(z2, bs, Sb.Flags.under(d, G)), a))), y => at.closed(z1, bs, self, cols, hits, ts, e, G, d, xs, j, Con{False{}, path}, s, y), pat_below(pb, 0n, Lv.Walk.fields{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{True{}, path}, z2, s, t, v, K.and.r(A.Quan.when(z0, A.Term.alive(z1, bs, Sb.Flags.under(d, G))), A.Term.alive(z2, bs, Sb.Flags.under(d, G)), a))))
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Prj{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Prj{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Prj{z0}, e, d), {==}, y => at.below(Bk.Term.Prj{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Enu{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Enu{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Enu{z0}, e, d), {==}, y => at.below(Bk.Term.Enu{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Lab{+z0}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Lab{z0}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Lab{z0}, e, d), {==}, y => at.below(Bk.Term.Lab{z0}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Mat{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Mat{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Mat{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Efq{}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Efq{}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Efq{}, e, d), {==}, y => at.below(Bk.Term.Efq{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Eql{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Eql{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Eql{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Rfl{}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Rfl{}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Rfl{}, e, d), {==}, y => at.below(Bk.Term.Rfl{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.fields{} Bk.Term.Rwt{+z0, +z1, +z2}:
      join.fields(Lv.Guard.at(Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, path, Bk.Term.Rwt{z0, z1, z2}), Lv.Walked.bad{path}, ds, xs, j, path, Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, d), {==}, y => at.below(Bk.Term.Rwt{z0, z1, z2}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, path, s, t, v, a, y), Unit{})
    case Lv.Pat.pair{+pa, +pb} 1n+(+z) Lv.Walk.visit{+bad} +x:
      join.visit(Lv.Path.is_eq(bad, Con{False{}, path}), Lv.Pat.walk(pa, 1n, Lv.Walk.cmp{}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{False{}, path}, x), Lv.Pat.walk(pb, 0n, Lv.Walk.visit{bad}, Lv.Guard{bs, self, cols, Z.Tags.under(d, ts), hits}, j, Con{True{}, path}, x), bad, ds, xs, j, path, Ev.Term.subst(x, e, d), pat_below(pa, 1n, Lv.Walk.cmp{}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{False{}, path}, x, s, t, v, a), pat_below(pb, 0n, Lv.Walk.visit{bad}, ds, bs, self, cols, hits, ts, e, G, d, xs, j, Con{True{}, path}, x, s, t, v, a))
