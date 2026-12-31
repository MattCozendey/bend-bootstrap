# A call is over
# ==============
#
# Written by mkover.py. The one who ran it is done with it. All that he offered for it is closed, and nobody runs it any longer.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./edits.bend as Ed
import ./rest.bend as Re
import ./rest_out.bend as Ro
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./close.bend as Cs
import ./facts.bend as Fc
import ./part_no.bend as Pn
import ./bare_at.bend as Ba
import ./bare_stop.bend as Bs
import ./leave_at.bend as La
import ./leave_stop.bend as Lv
import ./leave_new.bend as Ln

# A call that is not open any longer
# ----------------------------------

type Gone is Data:
  Gone{l: L.Link, c: U32}

def gone.know(q: Gone) -> Data:
  match q:
    case Gone{l, c}:
      {Tc.opn(l, c) == None{} : Maybe<&2, Tc.Opn>}

def gone.goal(q: Gone, +k: U32) -> Data:
  match q:
    case Gone{l, c}:
      Tc.Turn.at(l, l, [c], Nil{}, k)

def gone.each(+q: Gone, +h: gone.know(q), +k: U32) -> gone.goal(q, k):
  match q:
    case Gone{+l, +c}:
      %At.or.false(U32.is_eq(c, k)) : K.P2({Tc.opn(l, k) == Tb.pick(Tc.Opn, _, None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}, K.P2({Tc.has(l, k) == Tc.has(l, k) : Maybe<&2, Tc.Has>}, K.P2(Tc.Few(Tc.Has, Tc.new(l, k), Tc.new(l, k)), Tc.Few(Tc.Val, Tc.val(l, k), Tc.val(l, k)))))
      Tuple{Equal.sym(Maybe<&2, Tc.Opn>, Tb.pick(Tc.Opn, U32.is_eq(c, k), None{}, Tc.opn(l, k)), Tc.opn(l, k), Tc.same.if(Tc.Opn, U32.is_eq(c, k), l, c, k, None{}, Tc.Call.opn, {==}, h)), Tuple{{==}, Tuple{Tc.few.same(Tc.Has, Tc.new(l, k)), Tc.few.same(Tc.Val, Tc.val(l, k))}}}

def turn.gone(+l: L.Link, +c: U32, h: {Tc.opn(l, c) == None{} : Maybe<&2, Tc.Opn>}) -> Tc.Turn(l, l, [c], Nil{}):
  Tuple{{==}, Ev.in(~Gone, ~gone.know, ~gone.goal, ~gone.each, Gone{l, c}, h)}

# Fewer that are not listed
# -------------------------

def count.less(+a: Nat, +b: Nat, +p: Nat, h: Li.Le(Nat.add(a, 1n+p), Nat.add(b, 0n))) -> Li.Le(Nat.add(a, p), Nat.add(b, 0n)):
  Li.le([a, b, p], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}, Tuple{h, Unit{}}, {==})

def rest.less(+l: L.Link, +h: Re.Held, +p: Nat, r: Rs.Rest(l, h, 1n+p, 0n)) -> Rs.Rest(l, h, p, 0n):
  match r:
    case Tuple{Tuple{a, Tuple{b, Tuple{Tuple{c, d}, e}}}, f}:
      Tuple{Tuple{a, Tuple{b, Tuple{Tuple{c, count.less(Re.parts(L.Link.calls(l)), Re.parted(L.Link.calls(l)), p, d)}, e}}}, f}

# The parts are offers of roles
# -----------------------------

def Opn.is_role(m: Maybe<&2, Tc.Opn>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Tc.Opn{_, w, _, _, _}}:
      Bool.not(L.Who.is_same(w, L.Who.out{}))

def Roles(-l: L.Link, +cs: L.Us()) -> Data:
  Ev.Every(k => Cs.So(Tt.so(I.has(cs, k), Opn.is_role(Tc.opn(l, k)))))

def turn.opn(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.at(l, m, cut, done, k)) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  match h:
    case Tuple{a, _}:
      a

def turn.has(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.at(l, m, cut, done, k)) -> {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}:
  match h:
    case Tuple{_, Tuple{b, _}}:
      b

type Role is Data:
  Role{l: L.Link, m: L.Link, c: U32, cs: L.Us()}

def role.know(q: Role) -> Data:
  match q:
    case Role{l, m, c, +cs}:
      K.P2(Roles(l, Con{c, cs}), Ev.Every(k => Tc.Turn.at(l, m, [c], Nil{}, k)))

def role.goal(q: Role, +k: U32) -> Data:
  match q:
    case Role{_, m, _, cs}:
      Cs.So(Tt.so(I.has(cs, k), Opn.is_role(Tc.opn(m, k))))

def role.pick(b: Bool, d: Bool, e: Bool, -m: Maybe<&2, Tc.Opn>, h: Cs.So(Tt.so(d || e, Opn.is_role(m)))) -> Cs.So(Tt.so(e, Opn.is_role(Tb.pick(Tc.Opn, b, None{}, m)))):
  match b d e:
    case _ _ False{}:
      {==}
    case True{} _ True{}:
      {==}
    case False{} True{} True{}:
      h
    case False{} False{} True{}:
      h

def role.each(+q: Role, +hs: role.know(q), +k: U32) -> role.goal(q, k):
  match q hs:
    case Role{+l, +m, +c, +cs} Tuple{+r, +t}:
      %Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(m, k), Tb.pick(Tc.Opn, I.has([c], k), None{}, Tc.opn(l, k)), turn.opn(l, m, [c], Nil{}, k, Ev.out(j => Tc.Turn.at(l, m, [c], Nil{}, j), t, k))) : Cs.So(Tt.so(I.has(cs, k), Opn.is_role(_)))
      role.pick(I.has([c], k), U32.is_eq(c, k), I.has(cs, k), Tc.opn(l, k), Ev.out(j => Cs.So(Tt.so(I.has(Con{c, cs}, j), Opn.is_role(Tc.opn(l, j)))), r, k))

def roles.next(+l: L.Link, +m: L.Link, +c: U32, +cs: L.Us(), +r: Roles(l, Con{c, cs}), t: Tc.Turn(l, m, [c], Nil{})) -> Roles(m, cs):
  match t:
    case Tuple{_, +e}:
      Ev.in(~Role, ~role.know, ~role.goal, ~role.each, Role{l, m, c, cs}, Tuple{r, e})

# the first of them
def role.first(+l: L.Link, +c: U32, +cs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, r: Roles(l, Con{c, cs})) -> Cs.So(Bool.not(L.Who.is_same(w1, L.Who.out{}))):
  Tt.so.get(I.has(Con{c, cs}, c), Bool.not(L.Who.is_same(w1, L.Who.out{})), Fr.has.first(c, I.has(cs, c)),
    (%Tc.ask.at(Tc.Opn, l, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, Tc.Call.opn, hx) : Cs.So(Tt.so(I.has(Con{c, cs}, c), Opn.is_role(_))); Ev.out(k => Cs.So(Tt.so(I.has(Con{c, cs}, k), Opn.is_role(Tc.opn(l, k)))), r, c)))

# One part is closed
# ------------------

def part.gone(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +p: Nat, +hu: {Tc.opn(l, c) == None{} : Maybe<&2, Tc.Opn>}, f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, 1n+p, 0n)) -> Fr.Then(l, l, Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}, p, 0n, [c], Nil{}):
  match f:
    case Tuple{old, r}:
      Tuple{Tuple{Pn.part_no(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, Cs.not.open(l, c, hu)), rest.less(l, St.Mid.h(q), p, r)}, turn.gone(l, c, hu)}

def closed.at(+m: Maybe<&2, L.Call>, l: L.Link, +c: U32) -> L.Link:
  L.Link.close.if(L.Call.is_open(St.read(m)), l, c, St.read(m))

# the two names of a call that is closed, for any call x, so that a checker does not close it to compare them
def at.open(+l: L.Link, +c: U32, +x: L.Call, e: {L.Call.is_open(x) == True{} : Bool}) -> {Cs.closing(l, c, x) == closed.at(Some{x}, l, c) : L.Link}:
  %Equal.sym(Bool, L.Call.is_open(x), True{}, e) : {Cs.closing(l, c, x) == L.Link.close.if(_, l, c, x) : L.Link}
  {==}

def flag.le(b: Bool, +g: Nat, +p: Nat) -> Li.Le(Nat.add(I.one_if(b), p), Nat.add(g, 1n+p)):
  match b:
    case True{}:
      Li.le([g, p], Nil{}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==})
    case False{}:
      Li.le([g, p], Nil{}, Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==})

def part.one(m: Maybe<&2, L.Call>, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +p: Nat, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, +r: Roles(l, Con{c, ps}), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, 1n+p, 0n)) ->
  Fr.Then(l, closed.at(m, l, c), Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}, p, 0n, [c], Nil{}):
  match m:
    case None{}:
      part.gone(l, q, c, zs, ps, p, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : {I.by(L.Call, Tc.Opn, _, Tc.Call.opn) == None{} : Maybe<&2, Tc.Opn>}; {==}), f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      part.gone(l, q, c, zs, ps, p, Tc.ask.at(Tc.Opn, l, c, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, away}, Tc.Call.opn, hx), f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      %at.open(l, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, {==}) : Fr.Then(l, _, Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}, p, 0n, [c], Nil{})
      Cs.close.role(l, q, c, zs, ps, node, w1, t0, under, root, runs, ans, parts, away, 1n+p, p, hx, role.first(l, c, ps, node, w1, t0, under, root, runs, ans, parts, away, hx, r), flag.le(Maybe.is_some(&2, U32, under), I.one_if(Rs.is_listed(under, l, c)), p), f)

# All of them
# -----------

def parts.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +c: U32, +cs: L.Us(), t: Tc.Turn(l, a, [c], Nil{}), g: Fr.Then(a, m, q, Nil{}, p, 0n, Fr.undone(cs), Nil{})) -> Fr.Then(l, m, q, Nil{}, p, 0n, Fr.undone(Con{c, cs}), Nil{}):
  match g:
    case Tuple{f, u}:
      Tuple{f, Tc.turn.then(l, a, m, [c], Nil{}, Fr.undone(cs), Nil{}, t, u)}

def parts.all(cs: L.Us(), +l: L.Link, +q: St.Mid, +zs: L.Us(), +p: Nat, +r: Roles(l, cs), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, cs), Nil{}, Nat.add(St.length(cs), p), 0n)) -> Fr.Then(l, L.Link.close_all(cs, l), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Fr.undone(cs), Nil{}):
  match cs:
    case Nil{}:
      Tuple{f, Tc.turn.same(l)}
    case Con{+c, +rest}:
      +a = {L.Link.close(l, c) : L.Link}
      +n = {Nat.add(St.length(rest), p) : Nat}
      +g = {part.one(I.call(l, c), l, q, c, zs, rest, n, {==}, r, f) : Fr.Then(l, a, Fr.with(q, zs, Nil{}, Nil{}, rest), Nil{}, n, 0n, [c], Nil{})}
      +t = {Fr.then.turn(l, a, Fr.with(q, zs, Nil{}, Nil{}, rest), Nil{}, n, 0n, [c], Nil{}, g) : Tc.Turn(l, a, [c], Nil{})}
      parts.then(l, a, L.Link.close_all(rest, a), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), p, c, rest, t, parts.all(rest, a, q, zs, p, roles.next(l, a, c, rest, r, t), Fr.then.fine(l, a, Fr.with(q, zs, Nil{}, Nil{}, rest), Nil{}, n, 0n, [c], Nil{}, g)))

# Nobody runs it any longer
# -------------------------

# the call c lists nothing any longer
def barred(+q: St.Mid, +c: U32) -> St.Mid:
  St.Mid{St.Mid.d(q), St.Mid.g(q), St.Mid.h(q), St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), Con{c, St.Mid.bs(q)}, St.Mid.ov(q), St.Mid.di(q)}

def first.and(+c: U32, -b: Bool) -> Cs.So((U32.is_eq(c, c) || b) && True{}):
  %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : Cs.So((_ || b) && True{})
  {==}

def leave.at(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, f: St.Fine(l, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Then(l, Fr.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]):
  match f:
    case Tuple{+old, +r}:
      +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}) : L.Link}
      +j = {L.Link.del_work(m, w0, c) : L.Link}
      Tuple{Tuple{La.leave_at(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, Nil{}, Con{c, St.Mid.bs(q)}, St.Mid.ov(q), St.Mid.di(q), h, old, first.and(c, I.has(St.Mid.bs(q), c))),
          Rs.rest.back(j, w0, root, c, St.Mid.h(q), p, 0n, Rs.rest.work(m, w0, c, St.Mid.h(q), p, 0n, Rs.rest.put(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, p, 0n, p, 0n, h, {==}, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, h, r),
            Rs.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, 0n), r)))},
        Tc.turn.then(l, j, L.Link.back(j, w0, root, c), Nil{}, [c], Nil{}, Nil{}, Tc.turn.then(l, m, j, Nil{}, [c], Nil{}, Nil{}, Tc.turn.put(False{}, True{}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, h,
          St.turn.opn(is_open, node, w1, t0, under, root, L.Runs.at{w0}, L.Runs.none{}, ans, ans, parts, away), {==}, {==}, Tc.val.runs(is_open, node, w1, t0, under, root, L.Runs.at{w0}, L.Runs.none{}, ans, parts, away)), Tc.turn.work(m, w0, c)), Tc.turn.back(j, w0, root, c))}

def leave.stop(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, f: St.Fine(l, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Then(l, Fr.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]):
  match f:
    case Tuple{+old, +r}:
      +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}) : L.Link}
      +j = {L.Link.del_work(m, w0, c) : L.Link}
      Tuple{Tuple{Lv.leave_stop(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, Nil{}, Con{c, St.Mid.bs(q)}, St.Mid.ov(q), St.Mid.di(q), h, old, first.and(c, I.has(St.Mid.bs(q), c))),
          Rs.rest.back(j, w0, root, c, St.Mid.h(q), p, 0n, Rs.rest.work(m, w0, c, St.Mid.h(q), p, 0n, Rs.rest.put(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, p, 0n, p, 0n, h, {==}, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, h, r),
            Rs.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, 0n), r)))},
        Tc.turn.then(l, j, L.Link.back(j, w0, root, c), Nil{}, [c], Nil{}, Nil{}, Tc.turn.then(l, m, j, Nil{}, [c], Nil{}, Nil{}, Tc.turn.put(False{}, True{}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, h,
          St.turn.opn(is_open, node, w1, t0, under, root, L.Runs.stop{w0}, L.Runs.none{}, ans, ans, parts, away), {==}, {==}, Tc.val.runs(is_open, node, w1, t0, under, root, L.Runs.stop{w0}, L.Runs.none{}, ans, parts, away)), Tc.turn.work(m, w0, c)), Tc.turn.back(j, w0, root, c))}

def leave.new(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, f: St.Fine(l, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Then(l, Fr.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]):
  match f:
    case Tuple{+old, +r}:
      +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}) : L.Link}
      +j = {L.Link.del_work(m, w0, c) : L.Link}
      Tuple{Tuple{Ln.leave_new(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, Nil{}, Con{c, St.Mid.bs(q)}, St.Mid.ov(q), St.Mid.di(q), h, old, first.and(c, I.has(St.Mid.bs(q), c))),
          Rs.rest.back(j, w0, root, c, St.Mid.h(q), p, 0n, Rs.rest.work(m, w0, c, St.Mid.h(q), p, 0n, Rs.rest.put(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, p, 0n, p, 0n, h, {==}, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, h, r),
            Rs.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, 0n), r)))},
        Tc.turn.then(l, j, L.Link.back(j, w0, root, c), Nil{}, [c], Nil{}, Nil{}, Tc.turn.then(l, m, j, Nil{}, [c], Nil{}, Nil{}, Tc.turn.put(False{}, True{}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, h,
          St.turn.opn(is_open, node, w1, t0, under, root, L.Runs.new{w0}, L.Runs.none{}, ans, ans, parts, away), {==}, {==}, Tc.val.runs(is_open, node, w1, t0, under, root, L.Runs.new{w0}, L.Runs.none{}, ans, parts, away)), Tc.turn.work(m, w0, c)), Tc.turn.back(j, w0, root, c))}

# somebody has the call c
def Had(-m: Maybe<&2, L.Call>, -u: Tc.Has) -> Data:
  {I.by(L.Call, Tc.Has, m, Tc.Call.has) == Some{u} : Maybe<&2, Tc.Has>}

def leave.any(m: Maybe<&2, L.Call>, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +p: Nat, +h: {I.call(l, c) == m : Maybe<&2, L.Call>}, -u: Tc.Has, hu: Had(m, u), f: St.Fine(l, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Then(l, Fr.freed(m, l, c), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]):
  match m:
    case None{}:
      K.none.some(Tc.Has, Fr.Then(l, l, Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), u, hu)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.at{+w0}, +ans, +parts, +away}}:
      leave.at(l, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, h, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.stop{+w0}, +ans, +parts, +away}}:
      leave.stop(l, q, c, zs, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, h, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      K.none.some(Tc.Has, Fr.Then(l, l, Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), u, hu)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.new{+w0}, +ans, +parts, +away}}:
      K.none.some(Tc.Has, Fr.Then(l, Fr.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), u, hu)

# The parts
# ---------

def not.out(m: Maybe<&2, L.Call>, h: {I.there(L.Call, m, y => L.Who.is_same(L.Call.from(y), L.Who.out{})) == False{} : Bool}) -> Cs.So(Opn.is_role(I.by(L.Call, Tc.Opn, m, Tc.Call.opn))):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}
    case Some{L.Call{_, w, _, _, _, True{}, _, _, _, _}}:
      %Equal.sym(Bool, L.Who.is_same(w, L.Who.out{}), False{}, h) : Cs.So(Bool.not(_))
      {==}

def so.when(b: Bool, -d: Bool, e: Cs.So(b) -> Cs.So(d)) -> Cs.So(Tt.so(b, d)):
  match b:
    case True{}:
      e({==})
    case False{}:
      {==}

type Parts is Data:
  Parts{l: L.Link, a: L.Link, q: St.Mid, c: U32, zs: L.Us(), x: L.Call}

def parts.know(b: Parts) -> Data:
  match b:
    case Parts{+l, +a, +q, +c, +zs, +x}:
      K.P2(St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}), K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, K.P2(Ks.Fit(Unit, L.Call.parts(x)), Ev.Every(k => Tc.Turn.at(l, a, Nil{}, Nil{}, k)))))

def parts.goal(b: Parts, +k: U32) -> Data:
  match b:
    case Parts{_, +a, _, _, _, +x}:
      Cs.So(Tt.so(I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k), Opn.is_role(Tc.opn(a, k))))

def parts.each(+b: Parts, +hs: parts.know(b), +k: U32) -> parts.goal(b, k):
  match b hs:
    case Parts{+l, +a, +q, +c, +zs, +x} Tuple{+old, Tuple{+hx, Tuple{+hf, +t}}}:
      so.when(I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k), Opn.is_role(Tc.opn(a, k)), e =>
        (%Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(a, k), Tc.opn(l, k), turn.opn(l, a, Nil{}, Nil{}, k, Ev.out(j => Tc.Turn.at(l, a, Nil{}, Nil{}, j), t, k))) : Cs.So(Opn.is_role(_));
          not.out(I.call(l, k), Cs.not.false(I.c.from(l, k, L.Who.out{}), Tt.so.get(I.c.part(l, c, k), Bool.not(I.c.from(l, k, L.Who.out{})),
            Equal.trans(Bool, I.c.part(l, c, k), L.Dict.has(~Unit, L.Call.parts(x), k), True{}, At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), k), hx),
              Equal.trans(Bool, L.Dict.has(~Unit, L.Call.parts(x), k), I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k), True{}, Equal.sym(Bool, I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k), L.Dict.has(~Unit, L.Call.parts(x), k), Ks.keys(~Unit, L.Call.parts(x), k, hf)), e)),
            Fc.facts.role_part(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, L.Who.one{}, 0, k, 0))))))

def fit.parts(-parts: L.Marks(), -away: L.Marks(), h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> Ks.Fit(Unit, parts):
  match h:
    case Tuple{a, _}:
      a

def turn.every(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Tc.Turn(l, m, cut, done)) -> Ev.Every(k => Tc.Turn.at(l, m, cut, done, k)):
  match t:
    case Tuple{_, e}:
      e

# who has the call c still has it
def had.on(-l: L.Link, -m: L.Link, -cut: L.Us(), +c: U32, -u: Tc.Has, t: Tc.Turn(l, m, cut, Nil{}), h: {Tc.has(l, c) == Some{u} : Maybe<&2, Tc.Has>}) -> {Tc.has(m, c) == Some{u} : Maybe<&2, Tc.Has>}:
  Equal.trans(Maybe<&2, Tc.Has>, Tc.has(m, c), Tc.has(l, c), Some{u}, turn.has(l, m, cut, Nil{}, c, Ev.out(j => Tc.Turn.at(l, m, cut, Nil{}, j), turn.every(l, m, cut, Nil{}, t), c)), h)

def over.of(+x: L.Call, +l: L.Link, +c: U32) -> L.Link:
  L.Link.free(L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(x)), L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}))), c)

def over.then(+l: L.Link, +a: L.Link, +m: L.Link, +n: L.Link, +q: St.Mid, -p: Nat, +cut: L.Us(), +c: U32, t: Tc.Turn(l, a, Nil{}, Nil{}), u: Tc.Turn(a, m, cut, Nil{}), g: Fr.Then(m, n, q, Nil{}, p, 0n, Nil{}, [c])) -> Fr.Then(l, n, q, Nil{}, p, 0n, List.append(&2, U32, cut, Nil{}), [c]):
  match g:
    case Tuple{f, v}:
      Tuple{f, Tc.turn.then(l, m, n, List.append(&2, U32, cut, Nil{}), Nil{}, Nil{}, [c], Tc.turn.then(l, a, m, Nil{}, Nil{}, cut, Nil{}, t, u), v)}

def idle(l: L.Link, c: U32) -> Bool:
  I.of(l, c, x => L.Runs.is_none(L.Call.runs(x)))

def idle.unrun(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, +root: Maybe<&2, U32>, e: {L.Runs.is_none(L.Call.runs(y)) == True{} : Bool}) -> {idle(Fr.unrun(l, c, y, w, root), c) == True{} : Bool}:
  +m = {L.Link.put(l, c, y) : L.Link}
  +k = {L.Link.del_work(m, w, c) : L.Link}
  Equal.trans(Bool, idle(L.Link.back(k, w, root, c), c), idle(k, c), True{}, Ed.back.keep(k, w, root, c, c, x => L.Runs.is_none(L.Call.runs(x)), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}),
    Equal.trans(Bool, idle(k, c), idle(m, c), True{}, At.of.to(m, k, c, x => L.Runs.is_none(L.Call.runs(x)), At.set.calls(m, w, L.Side.del_work(L.Link.side(m, w), c))),
      Fr.at.is(m, c, y, x => L.Runs.is_none(L.Call.runs(x)), True{}, St.call.put(l, c, y), e)))

def idle.freed(m: Maybe<&2, L.Call>, +l: L.Link, +c: U32, -u: Tc.Has, hu: Had(m, u)) -> {idle(Fr.freed(m, l, c), c) == True{} : Bool}:
  match m:
    case None{}:
      K.none.some(Tc.Has, {idle(l, c) == True{} : Bool}, u, hu)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.at{+w0}, +ans, +parts, +away}}:
      idle.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, {==})
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.stop{+w0}, +ans, +parts, +away}}:
      idle.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, {==})
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.new{+w0}, +ans, +parts, +away}}:
      idle.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, {==})
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      K.none.some(Tc.Has, {idle(l, c) == True{} : Bool}, u, hu)

def Over(+l: L.Link, +n: L.Link, +q: St.Mid, -p: Nat, -cut: L.Us(), +c: U32) -> Data:
  K.P2(Fr.Then(l, n, q, Nil{}, p, 0n, cut, [c]), Cs.So(idle(n, c)))

def over.is(+l: L.Link, +n: L.Link, +q: St.Mid, -p: Nat, -cut: L.Us(), +c: U32, h: Over(l, n, q, p, cut, c)) -> Fr.Then(l, n, q, Nil{}, p, 0n, cut, [c]):
  match h:
    case Tuple{a, _}:
      a

def over.idle(+l: L.Link, +n: L.Link, +q: St.Mid, -p: Nat, -cut: L.Us(), +c: U32, h: Over(l, n, q, p, cut, c)) -> Cs.So(idle(n, c)):
  match h:
    case Tuple{_, b}:
      b

def over.at(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +hn: Cs.So(I.s.runs(l, w0) || (I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w0) || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))))), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Over(l, over.of(L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, l, c), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c):
  +old = {Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{})}
  +r = {Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : Rs.Rest(l, St.Mid.h(q), p, 0n)}
  +hp = {fit.parts(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, hx, r)) : Ks.Fit(Unit, parts)}
  +a = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +t = {Tc.turn.bare(l, c) : Tc.Turn(l, a, Nil{}, Nil{})}
  +m = {L.Link.close_all(Tr.Tree.keys(~Unit, parts), a) : L.Link}
  +ra = {(%Equal.sym(Nat, St.length(Tr.Tree.keys(~Unit, parts)), W.count(~Unit, parts), St.length.keys(parts)) : Rs.Rest(a, St.Mid.h(q), Nat.add(_, p), 0n);
    Rs.rest.bare(l, c, St.Mid.h(q), node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away, p, 0n, hx, r)) : Rs.Rest(a, St.Mid.h(q), Nat.add(St.length(Tr.Tree.keys(~Unit, parts)), p), 0n)}
  +g = {parts.all(Tr.Tree.keys(~Unit, parts), a, barred(q, c), zs, p, Ev.in(~Parts, ~parts.know, ~parts.goal, ~parts.each, Parts{l, a, q, c, zs, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}}, Tuple{old, Tuple{hx, Tuple{hp, turn.every(l, a, Nil{}, Nil{}, t)}}}),
    Tuple{Ba.bare_at(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, old, hp, hn), ra}) : Fr.Then(a, m, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{})}
  +u = {Fr.then.turn(a, m, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}, g) : Tc.Turn(a, m, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{})}
  +hu = {had.on(a, m, Fr.undone(Tr.Tree.keys(~Unit, parts)), c, Tc.Has{node, w0, root}, u, had.on(l, a, Nil{}, c, Tc.Has{node, w0, root}, t, Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, Tc.Call.has, hx))) : Had(I.call(m, c), Tc.Has{node, w0, root})}
  Tuple{over.then(l, a, m, L.Link.free(m, c), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Fr.undone(Tr.Tree.keys(~Unit, parts)), c, t, u,
      leave.any(I.call(m, c), m, q, c, zs, p, {==}, Tc.Has{node, w0, root}, hu, Fr.then.fine(a, m, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}, g))), idle.freed(I.call(m, c), m, c, Tc.Has{node, w0, root}, hu)}

def over.stop(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +hn: Cs.So(I.s.runs(l, w0) || (I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w0) || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))))), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Over(l, over.of(L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, l, c), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}), c):
  +old = {Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{})}
  +r = {Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : Rs.Rest(l, St.Mid.h(q), p, 0n)}
  +hp = {fit.parts(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, hx, r)) : Ks.Fit(Unit, parts)}
  +a = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +t = {Tc.turn.bare(l, c) : Tc.Turn(l, a, Nil{}, Nil{})}
  +m = {L.Link.close_all(Tr.Tree.keys(~Unit, parts), a) : L.Link}
  +ra = {(%Equal.sym(Nat, St.length(Tr.Tree.keys(~Unit, parts)), W.count(~Unit, parts), St.length.keys(parts)) : Rs.Rest(a, St.Mid.h(q), Nat.add(_, p), 0n);
    Rs.rest.bare(l, c, St.Mid.h(q), node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away, p, 0n, hx, r)) : Rs.Rest(a, St.Mid.h(q), Nat.add(St.length(Tr.Tree.keys(~Unit, parts)), p), 0n)}
  +g = {parts.all(Tr.Tree.keys(~Unit, parts), a, barred(q, c), zs, p, Ev.in(~Parts, ~parts.know, ~parts.goal, ~parts.each, Parts{l, a, q, c, zs, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}}, Tuple{old, Tuple{hx, Tuple{hp, turn.every(l, a, Nil{}, Nil{}, t)}}}),
    Tuple{Bs.bare_stop(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, old, hp, hn), ra}) : Fr.Then(a, m, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{})}
  +u = {Fr.then.turn(a, m, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}, g) : Tc.Turn(a, m, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{})}
  +hu = {had.on(a, m, Fr.undone(Tr.Tree.keys(~Unit, parts)), c, Tc.Has{node, w0, root}, u, had.on(l, a, Nil{}, c, Tc.Has{node, w0, root}, t, Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, Tc.Call.has, hx))) : Had(I.call(m, c), Tc.Has{node, w0, root})}
  Tuple{over.then(l, a, m, L.Link.free(m, c), Fr.with(barred(q, c), Con{c, zs}, Nil{}, Nil{}, Nil{}), p, Fr.undone(Tr.Tree.keys(~Unit, parts)), c, t, u,
      leave.any(I.call(m, c), m, q, c, zs, p, {==}, Tc.Has{node, w0, root}, hu, Fr.then.fine(a, m, Fr.with(barred(q, c), zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{}, g))), idle.freed(I.call(m, c), m, c, Tc.Has{node, w0, root}, hu)}
