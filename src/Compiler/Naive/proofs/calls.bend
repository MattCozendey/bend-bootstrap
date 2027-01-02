# Naive: calls of defs in the middle of a run, and the parts of values
# ====================================================================
#
# turn.bend has the call of a value. Here is the call of a def on related
# arguments, under any frames: it ends with a related value (turn.mid from
# def.start). So a fact of Eval on data, such as the sum of two words, is a fact of
# the machine (def.data).
#
# final.bend is imported only for the fills of the laws of ../spec.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./state.bend as S
import ./enter.bend as En
import ./bytes.bend as By
import ./turn.bend as Tn
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# Arguments
# ---------

# v is the value of the argument t of the quantity q: a dead one is raw
def Part(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -v: Cd.Val, -t: Bk.Term) -> Data:
  Sigma<&2, &2, Gh.G, g => Ki.P2(Ki.Yes(Gh.or.full(q, g)), Ki.P2(Gh.wf(g, ds), Ki.P2({Gh.val(Nv.Sigs.of(ds), g) == v : Cd.Val}, {Gh.tm(g) == t : Bk.Term})))>

# the machine's list vs holds the arguments xs
def Args(+ds: List<&2, Bk.Def>, xs: List<&2, El.Arg>, -vs: Cd.Val) -> Data:
  match xs:
    case Nil{}:
      {vs == Cd.Val.nil{} : Cd.Val}
    case Con{El.Arg{+q, x}, rest}:
      Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, ws => Ki.P2({vs == N.ar(Cd.Quan.is_dead(q), v, ws) : Cd.Val}, Ki.P2(Part(ds, q, v, x), Args(ds, rest, ws)))>>

def len(xs: List<&2, El.Arg>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+len(rest)

# the same arguments as a ghost, the last one first
def AG(+ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -vs: Cd.Val, -t: Bk.Term, -n: Nat) -> Data:
  Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Gh.G, a => Sigma<&2, &2, Gh.G, R => Ki.P2(Gh.wa(Gh.G.arg{q, a, R}, ds), Ki.P2({Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}) == vs : Cd.Val}, Ki.P2({Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k) == t : Bk.Term}, {S.rln(R) == n : Nat})))>>>

def ag(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +ws: Cd.Val, +h: Args(ds, xs, ws), +hw: Gh.wa(Gh.G.arg{q, a, R}, ds), +vs: Cd.Val, ev: {Cd.Val.append(Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), ws) == vs : Cd.Val},
  +t: Bk.Term, et: {El.Term.spine(xs, Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k)) == t : Bk.Term}, +n: Nat, en: {Nat.add(len(xs), S.rln(R)) == n : Nat}) -> AG(ds, k, vs, t, n):
  match xs:
    case Nil{}:
      +sg = Nv.Sigs.of(ds)
      -t1 = Cd.Val.append(Gh.vl(sg, R), Cd.Val.con{N.fl(Cd.Quan.is_dead(q)), Cd.Val.con{Gh.val(sg, a), Cd.Val.nil{}}})
      (q, a, R, hw, (%ev : {Gh.vl(sg, Gh.G.arg{q, a, R}) == _ : Cd.Val}; (%Equal.sym(Cd.Val, ws, Cd.Val.nil{}, h) : {t1 == Cd.Val.append(t1, _) : Cd.Val}; Equal.sym(Cd.Val, Cd.Val.append(t1, Cd.Val.nil{}), t1, En.app.assoc(Gh.vl(sg, R), N.fl(Cd.Quan.is_dead(q)), Gh.val(sg, a), Cd.Val.nil{})))), et, en)
    case Con{El.Arg{+q2, +x2}, +rest}:
      (+v, +ws2, +e, (+g, +hf, +gw, +gv, +gt), hr) = h
      +sg = Nv.Sigs.of(ds)
      +A = {Gh.G.arg{q, a, R} : Gh.G}
      +d = Cd.Quan.is_dead(q2)
      -t2 = Cd.Val.append(Cd.Val.append(Gh.vl(sg, A), N.ar(d, Gh.val(sg, g), Cd.Val.nil{})), ws2)
      ag(rest, ds, k, q2, g, A, ws2, hr, (hf, gw, hw), vs,
        (%ev : {t2 == _ : Cd.Val}; %Equal.trans(Cd.Val, N.ar(d, Gh.val(sg, g), ws2), N.ar(d, v, ws2), ws, Equal.cong(Cd.Val, Cd.Val, z => N.ar(d, z, ws2), Gh.val(sg, g), v, gv), Equal.sym(Cd.Val, ws, N.ar(d, v, ws2), e)) : {t2 == Cd.Val.append(Gh.vl(sg, A), _) : Cd.Val}; En.app.assoc(Gh.vl(sg, A), N.fl(d), Gh.val(sg, g), ws2)),
        t, (%Equal.sym(Bk.Term, Gh.tm(g), x2, gt) : {El.Term.spine(rest, Bk.Term.App{q2, Gh.rt(Gh.xa(A), k), _}) == t : Bk.Term}; et : {El.Term.spine(rest, Gh.rt(Gh.xa(Gh.G.arg{q2, g, A}), k)) == t : Bk.Term}),
        n, (%en : {Nat.add(len(rest), 1n+S.rln(R)) == _ : Nat}; Ki.add.succ(len(rest), S.rln(R))))

# The call of a def
# -----------------

def def.at(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), -vs: Cd.Val, -t: Bk.Term, +n: Nat, hc: S.Few(n, v), +h: AG(ds, k, vs, t, n)) -> Tn.Same(ds, kf, Cd.Step.call(Te.find.code(ds, k), vs, kf), t):
  (+q, +a, +R, +hw, +ev, +et, en) = h
  (S.Cf.dc{k, v, q, a, R, Nil{}}, (hd, hw, (%Equal.sym(Nat, S.rln(R), n, en) : S.Few(_, v); hc : S.Few(S.rln(R), v)), {==}), {==},
    Equal.cong(Cd.Val, Cd.Step, z => Cd.Step.call(Te.find.code(ds, k), z, kf), Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), vs, ev), et)

# Data
# ----

def is.data(xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, x}, rest}:
      By.isd(x) && is.data(rest)

# the arguments xs, as the machine's list
def dl(xs: List<&2, El.Arg>) -> Cd.Val:
  match xs:
    case Nil{}:
      Cd.Val.nil{}
    case Con{El.Arg{q, x}, rest}:
      N.ar(Cd.Quan.is_dead(q), Sp.Val.of(x), dl(rest))

def data.args(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +h: Ki.Yes(is.data(xs))) -> Args(ds, xs, dl(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      (Sp.Val.of(x), dl(rest), {==}, {\{Tuple: +g => \{Tuple: hf => \{Tuple: hw => \{Tuple: ev => et => (g, Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hf), hw, ev, et); \{}}; \{}}; \{}}; \{}} : @+h2: Tn.Of(ds, Sp.Val.of(x), x) -> Part(ds, q, Sp.Val.of(x), x)}(Tn.data(ds, x, Ki.and.l(By.isd(x), is.data(rest), h))), data.args(rest, ds, Ki.and.r(By.isd(x), is.data(rest), h)))

def def.data.of(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cd.Step, +u: Bk.Term, +du: Ki.Yes(By.isd(u)), +G: Nat, h: Sigma<&2, &2, Cd.Val, v => Ki.P2(Tn.To(ds, kf, s, v, G), Tn.Of(ds, v, u))>) -> Tn.To(ds, kf, s, Sp.Val.of(u), G):
  (+v, k, hv) = h
  %{\{Tuple: +g => \{Tuple: _ => \{Tuple: hw => \{Tuple: ev => +et => (+sg = Nv.Sigs.of(ds); (%ev : {_ == Sp.Val.of(u) : Cd.Val}; %et : {Gh.val(sg, g) == Sp.Val.of(_) : Cd.Val}; By.val.data(g, sg, ds, hw, (%Equal.sym(Bk.Term, Gh.tm(g), u, et) : Ki.Yes(By.isd(_)); du : Ki.Yes(By.isd(Gh.tm(g))))))); \{}}; \{}}; \{}}; \{}} : @+h2: Tn.Of(ds, v, u) -> {v == Sp.Val.of(u) : Cd.Val}}(hv) : Tn.To(ds, kf, s, _, G)
  k

# The parts of a value
# --------------------
#
# A session goes on with a part of the last value: the k of its Do{req, k}.
