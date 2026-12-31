# Naive: a frame of a run goes on with types
# ==========================================
#
# The machine runs from a right state (state.bend). Between two of these states it also builds dead values and constants, on frames of its own: Wy is a state
# of any of these kinds. FACT way: when a frame waits in some state of the run, it can go on with a type, or with a list of types when it waits for the
# arguments of a call, and then the run goes on from a right state again. FACT never: such a run is never wrong.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/bools.bend as Bo
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/kinds.bend as Ki
import ../../Code/proofs/step.bend as Cs
import ../../Code/proofs/codes.bend as C
import ../../Code/proofs/nodes.bend as Cn
import ../../Code/proofs/terms.bend as Tm
import ../../Code/proofs/fate.bend as F
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
import ./nodes.bend as N
import ./pick.bend as P
import ./ghost.bend as Gh
import ./raw.bend as Rw
import ./const.bend as Co
import ./state.bend as S
import ./step.bend as St
import ./simf.bend as Sf
import ./simr.bend as Sr
import ./simr2.bend as Sr2
import ./simq.bend as Sq
import ./rawk.bend as Rk
import ./good.bend as G
import ./kept.bend as Kp
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/waits.bend as Wt
import ../../../Shared/proofs/kit.bend as Ktp
import ./kept_frames.bend as Kf
import ./kept_kinds.bend as Kk
import ./const_kind.bend as Kn

def Fms() -> Data:
  List<&2, Cd.Frame>

# States
# ------

# a frame of the code that builds a constant or a dead value
type Ex is Data:
  # the dead value of b runs next, as the second part of a pair
  Ex.run{q: Bk.Quan, b: Bk.Term, es: Gh.G}
  # the second part of a pair, whose first part is a
  Ex.pb{q: Bk.Quan, a: Gh.G}
  # the constant b is next
  Ex.lit{q: Bk.Quan, b: Gh.G}

# the frames below: those of a right state, or a frame that waits for a dead value over them
type Bs is Data:
  Bs.live{fs: List<&2, S.Fr>}
  Bs.dead{f: S.Fr, fs: List<&2, S.Fr>}

type Wy is Data:
  Wy.cf{c: S.Cf}
  Wy.raw{u: Bk.Term, es: Gh.G, xs: List<&2, Ex>, B: Bs}
  Wy.lit{g: Gh.G, E: Cd.Val, xs: List<&2, Ex>, B: Bs}
  Wy.ret{g: Gh.G, xs: List<&2, Ex>, B: Bs}

def Ex.fr(+sg: Nm.Trie<Nv.Sig>, x: Ex) -> Cd.Frame:
  match x:
    case Ex.run{q, b, es}:
      S.kf.x(sg, Cd.Code.pair_b(q), True{}, b, es)
    case Ex.pb{q, a}:
      Cd.Frame{Cd.Code.pair_b(q), P.en1(Gh.val(sg, a))}
    case Ex.lit{q, b}:
      Cd.Frame{Cd.Code.push{Cd.Code.pair_b(q), [Cd.Atom.loc{0n}], Cd.Code.lit{Gh.val(sg, b)}}, Cd.Val.nil{}}

def Bs.fs(+sg: Nm.Trie<Nv.Sig>, B: Bs) -> Fms():
  match B:
    case Bs.live{fs}:
      S.kfs(sg, fs, Nil{})
    case Bs.dead{f, fs}:
      S.kfr(sg, f, S.kfs(sg, fs, Nil{}))

def Exs.fs(+sg: Nm.Trie<Nv.Sig>, xs: List<&2, Ex>, B: Bs) -> Fms():
  match xs:
    case Nil{}:
      Bs.fs(sg, B)
    case Con{x, rest}:
      Con{Ex.fr(sg, x), Exs.fs(sg, rest, B)}

def den(+ds: List<&2, Bk.Def>, w: Wy) -> Cd.Step:
  match w:
    case Wy.cf{c}:
      S.kst(ds, c, Nil{})
    case Wy.raw{u, es, xs, B}:
      S.raw(ds, u, es, Exs.fs(Nv.Sigs.of(ds), xs, B))
    case Wy.lit{g, E, xs, B}:
      N.St(Cd.Code.lit{Gh.val(Nv.Sigs.of(ds), g)}, E, Exs.fs(Nv.Sigs.of(ds), xs, B))
    case Wy.ret{g, xs, B}:
      Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), Exs.fs(Nv.Sigs.of(ds), xs, B))

# the value of the first frame gets to a right state, not inside of a dead part: so it is full
def need(xs: List<&2, Ex>, B: Bs) -> Bool:
  match xs B:
    case Nil{} Bs.live{_}:
      True{}
    case Nil{} Bs.dead{_, _}:
      False{}
    case Con{Ex.run{_, _, _}, rest} B0:
      need(rest, B0)
    case Con{Ex.pb{_, _}, rest} B0:
      need(rest, B0)
    case Con{Ex.lit{q, _}, rest} B0:
      Bool.not(Cd.Quan.is_dead(q)) && need(rest, B0)

def Full(b: Bool, n: Bool) -> Data:
  match n:
    case True{}:
      {b == True{} : Bool}
    case False{}:
      Gh.Tt()

def Const(-g: Gh.G, +ds: List<&2, Bk.Def>) -> Data:
  {Ks.Val.is_const(Gh.val(Nv.Sigs.of(ds), g)) == True{} : Bool}

def ExOk(x: Ex, n: Bool, +ds: List<&2, Bk.Def>) -> Data:
  match x:
    case Ex.run{_, _, es}:
      K.P2({n == False{} : Bool}, Gh.we(es, ds))
    case Ex.pb{q, +a}:
      K.P2(Full(Bool.or(Cd.Quan.is_dead(q), Gh.full(a)), n), Gh.wf(a, ds))
    case Ex.lit{_, +b}:
      K.P2(Full(Gh.full(b), n), K.P2(Const(b, ds), Gh.wf(b, ds)))

def ExsOk(xs: List<&2, Ex>, +B: Bs, +ds: List<&2, Bk.Def>) -> Data:
  match xs:
    case Nil{}:
      Gh.Tt()
    case Con{x, +rest}:
      K.P2(ExOk(x, need(rest, B), ds), ExsOk(rest, B, ds))

def BsOk(B: Bs, +ds: List<&2, Bk.Def>) -> Data:
  match B:
    case Bs.live{fs}:
      S.FsOk(fs, ds)
    case Bs.dead{f, fs}:
      K.P2(S.DdOk(f, ds), S.FsOk(fs, ds))

def Ok(w: Wy, +ds: List<&2, Bk.Def>) -> Data:
  match w:
    case Wy.cf{c}:
      S.Ok(c, ds)
    case Wy.raw{_, es, +xs, +B}:
      K.P2({need(xs, B) == False{} : Bool}, K.P2(Gh.we(es, ds), K.P2(ExsOk(xs, B, ds), BsOk(B, ds))))
    case Wy.lit{+g, _, +xs, +B}:
      K.P2(Full(Gh.full(g), need(xs, B)), K.P2(K.P2(Const(g, ds), Gh.wf(g, ds)), K.P2(ExsOk(xs, B, ds), BsOk(B, ds))))
    case Wy.ret{+g, +xs, +B}:
      K.P2(Full(Gh.full(g), need(xs, B)), K.P2(Gh.wf(g, ds), K.P2(ExsOk(xs, B, ds), BsOk(B, ds))))

# Steps
# -----

# L are frames that wait, and each one can go on
type Ls<-ds: List<&2, Bk.Def>, -L: Fms()> is Data:
  Ls.lf{lf: S.Lf<ds, Nil{}, L>}
  Ls.ex{xs: List<&2, Ex>, B: Bs, hx: ExsOk(xs, B, ds), hb: BsOk(B, ds), e: {L == Exs.fs(Nv.Sigs.of(ds), xs, B) : Fms()}}

# where s goes: to a next state, with no frame that gets a value on the way or only one at the last step. Or it is stuck, or at its end
type Nx<-ds: List<&2, Bk.Def>, -s: Cd.Step> is Data:
  Nx.goes{w: Wy, ok: Ok(w, ds), live: {Kp.is_stuck(den(ds, w)) == False{} : Bool}, h: Ca.Goes(Nv.Book.code(ds), s, den(ds, w))}
  Nx.last{w: Wy, ok: Ok(w, ds), live: {Kp.is_stuck(den(ds, w)) == False{} : Bool}, L: Fms(), lf: Ls<ds, L>, h: Ca.Last(Nv.Book.code(ds), s, den(ds, w), L)}
  Nx.stuck{L: Fms(), lf: Ls<ds, L>, h: Ca.Last(Nv.Book.code(ds), s, Cd.Step.stuck{}, L)}
  Nx.now{e: {s == Cd.Step.stuck{} : Cd.Step}}
  Nx.done{v: Cd.Val, e: {s == Cd.Step.done{v} : Cd.Step}}

def nx.pre(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Cd.Step, h: Ca.Stays(Nv.Book.code(ds), s, t), n: Nx<ds, t>, live: {Kp.is_stuck(t) == False{} : Bool}, go: {F.is_next(t) == True{} : Bool}) -> Nx<ds, s>:
  match n:
    case Nx.goes{+w, ok, lv, g}:
      Nx.goes{w, ok, lv, Ca.stays.goes(Nv.Book.code(ds), s, t, den(ds, w), h, g)}
    case Nx.last{+w, ok, lv, +L, lf, g}:
      Nx.last{w, ok, lv, L, lf, Ca.last.trans(Nv.Book.code(ds), s, t, den(ds, w), L, h, g)}
    case Nx.stuck{+L, lf, g}:
      Nx.stuck{L, lf, Ca.last.trans(Nv.Book.code(ds), s, t, Cd.Step.stuck{}, L, h, g)}
    case Nx.now{e}:
      Kp.stuck.no(Nx<ds, s>, t, e, live)
    case Nx.done{+v, e}:
      K.ff(Nx<ds, s>, (%e : {F.is_next(_) == True{} : Bool}; go))

def ret.live(+ds: List<&2, Bk.Def>, +v: Cd.Val, xs: List<&2, Ex>, B: Bs) -> {Kp.is_stuck(Cd.Step.ret(v, Exs.fs(Nv.Sigs.of(ds), xs, B))) == False{} : Bool}:
  match xs B:
    case Con{x, +rest} +B0:
      Kp.ns.ret(v, Ex.fr(Nv.Sigs.of(ds), x), Exs.fs(Nv.Sigs.of(ds), rest, B0))
    case Nil{} Bs.live{Nil{}}:
      {==}
    case Nil{} Bs.live{Con{+f, +fs}}:
      Kp.ns.fr(f, Nv.Sigs.of(ds), v, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))
    case Nil{} Bs.dead{+f, +fs}:
      Kp.ns.fr(f, Nv.Sigs.of(ds), v, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))

# The code of a constant
# ----------------------

def is_tup(g: Gh.G) -> Bool:
  match g:
    case Gh.G.tup{_, _, _}:
      True{}
    case _:
      False{}

def full.a(q: Bk.Quan, a: Bool, -b: Bool, n: Bool, h: Full(Bool.or(Cd.Quan.is_dead(q), a) && b, n)) -> Full(a, Bool.not(Cd.Quan.is_dead(q)) && n):
  match q n:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} True{}:
      Ca.both.l(a, b, h)
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      Ca.both.l(a, b, h)
    case Bk.Quan.Q2{} False{}:
      {==}

def full.b(q: Bk.Quan, a: Bool, -b: Bool, n: Bool, h: Full(Bool.or(Cd.Quan.is_dead(q), a) && b, n)) -> Full(b, n):
  match n:
    case True{}:
      Ca.both.r(Bool.or(Cd.Quan.is_dead(q), a), b, h)
    case False{}:
      {==}

def full.or(q: Bk.Quan, -a: Bool, n: Bool, h: Full(a, Bool.not(Cd.Quan.is_dead(q)) && n)) -> Full(Bool.or(Cd.Quan.is_dead(q), a), n):
  match q n:
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      h
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      h
    case Bk.Quan.Q2{} False{}:
      {==}

def full.i(a: Bool, b: Bool, n: Bool, h: Full(a, n), g: Full(b, n)) -> Full(a && b, n):
  match n:
    case True{}:
      Ca.both(a, b, h, g)
    case False{}:
      {==}

def full.no(-b: Bool, n: Bool, h: {n == False{} : Bool}) -> Full(b, n):
  match n:
    case True{}:
      K.ft(Full(b, True{}), h)
    case False{}:
      {==}

def leaf(v: Cd.Val, -kd: List<&2, Cd.Def>, -E: Cd.Val, -fs: Fms(), h: {F.is_pair(v) == False{} : Bool}) -> Ca.Last(kd, N.St(Cd.Code.lit{v}, E, fs), Cd.Step.ret(v, fs), fs):
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      K.ft(Ca.Last(kd, N.St(Cd.Code.lit{Cd.Val.tup{q, a, b}}, E, fs), Cd.Step.ret(Cd.Val.tup{q, a, b}, fs), fs), h)
    case Cd.Val.lab{_}:
      (0n, ({==}, ({==}, {==})))
    case Cd.Val.rfl{}:
      (0n, ({==}, ({==}, {==})))
    case Cd.Val.opq{}:
      (0n, ({==}, ({==}, {==})))
    case Cd.Val.fun{_, _, _}:
      (0n, ({==}, ({==}, {==})))
    case Cd.Val.exp{_, _}:
      (0n, ({==}, ({==}, {==})))
    case Cd.Val.pap{_, _, _}:
      (0n, ({==}, ({==}, {==})))
    case Cd.Val.nil{}:
      (0n, ({==}, ({==}, {==})))
    case Cd.Val.con{_, _}:
      (0n, ({==}, ({==}, {==})))

def lit.end(+ds: List<&2, Bk.Def>, +g: Gh.G, +E: Cd.Val, +xs: List<&2, Ex>, +B: Bs, ok: Ok(Wy.lit{g, E, xs, B}, ds), h: {F.is_pair(Gh.val(Nv.Sigs.of(ds), g)) == False{} : Bool}) -> Nx<ds, den(ds, Wy.lit{g, E, xs, B})>:
  (h0, ((_, h1), (+h2, +h3))) = ok
  +L = Exs.fs(Nv.Sigs.of(ds), xs, B)
  Nx.last{Wy.ret{g, xs, B}, (h0, (h1, (h2, h3))), ret.live(ds, Gh.val(Nv.Sigs.of(ds), g), xs, B), L, Ls.ex{xs, B, h2, h3, {==}}, leaf(Gh.val(Nv.Sigs.of(ds), g), Nv.Book.code(ds), E, L, h)}

def lit.nx(g: Gh.G, +ds: List<&2, Bk.Def>, +E: Cd.Val, +xs: List<&2, Ex>, +B: Bs, +ok: Ok(Wy.lit{g, E, xs, B}, ds)) -> Nx<ds, den(ds, Wy.lit{g, E, xs, B})>:
  match g:
    case Gh.G.tup{+q, +a, +b}:
      (+hf, ((+hc, (hwa, +hwb)), (+h2, h3))) = ok
      +va = Gh.val(Nv.Sigs.of(ds), a)
      +vb = Gh.val(Nv.Sigs.of(ds), b)
      +hb = full.b(q, Gh.full(a), Gh.full(b), need(xs, B), hf)
      Nx.goes{Wy.lit{a, Cd.Val.nil{}, Con{Ex.lit{q, b}, xs}, B}, (full.a(q, Gh.full(a), Gh.full(b), need(xs, B), hf), ((Ca.both.l(Ks.Val.is_const(va), Ks.Val.is_const(vb), hc), hwa), (((hb, (Ca.both.r(Ks.Val.is_const(va), Ks.Val.is_const(vb), hc), hwb)), h2), h3))), {==}, (0n, ({==}, {==}))}
    case Gh.G.fun{+u, +es}:
      lit.end(ds, Gh.G.fun{u, es}, E, xs, B, ok, {==})
    case Gh.G.lab{+y0}:
      lit.end(ds, Gh.G.lab{y0}, E, xs, B, ok, {==})
    case Gh.G.rfl{}:
      lit.end(ds, Gh.G.rfl{}, E, xs, B, ok, {==})
    case Gh.G.opq{+y0}:
      lit.end(ds, Gh.G.opq{y0}, E, xs, B, ok, {==})
    case Gh.G.bad{+y0}:
      lit.end(ds, Gh.G.bad{y0}, E, xs, B, ok, {==})
    case Gh.G.ref{+y0, +y1}:
      lit.end(ds, Gh.G.ref{y0, y1}, E, xs, B, ok, {==})
    case Gh.G.par{+y0, +y1, +y2, +y3, +y4}:
      lit.end(ds, Gh.G.par{y0, y1, y2, y3, y4}, E, xs, B, ok, {==})
    case Gh.G.thk{+y0, +y1}:
      lit.end(ds, Gh.G.thk{y0, y1}, E, xs, B, ok, {==})
    case Gh.G.nil{}:
      lit.end(ds, Gh.G.nil{}, E, xs, B, ok, {==})
    case Gh.G.con{+y0, +y1, +y2}:
      lit.end(ds, Gh.G.con{y0, y1, y2}, E, xs, B, ok, {==})
    case Gh.G.arg{+y0, +y1, +y2}:
      lit.end(ds, Gh.G.arg{y0, y1, y2}, E, xs, B, ok, {==})

# The code of a dead value
# ------------------------

# the constant x that the code of the pair of a and b is
def raw.lit(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, -kd: List<&2, Cd.Def>, +fs: Fms(), +x: Cd.Val, +v: Cd.Val, h: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))) == Some{x} : Maybe<&2, Cd.Val>}, hc: {v == x : Cd.Val}) ->
  {N.St(N.rw(Nv.Tup.out(q, oa, ob)), P.en1(P.pick(N.ms(Nv.Tup.out(q, oa, ob)), vs)), fs) == N.St(Cd.Code.lit{v}, P.en1(Cd.Val.nil{}), fs) : Cd.Step}:
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), Some{x}, h) :
        {N.St(N.rw(Nv.Tup.out.of(_, q, sa, ca, ra, sb, cb, rb)), P.en1(P.pick(N.ms(Nv.Tup.out.of(_, q, sa, ca, ra, sb, cb, rb)), vs)), fs) == N.St(Cd.Code.lit{v}, P.en1(Cd.Val.nil{}), fs) : Cd.Step}
      %Equal.sym(Cd.Val, v, x, hc) : {N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), fs) == N.St(Cd.Code.lit{_}, P.en1(Cd.Val.nil{}), fs) : Cd.Step}
      {==}

# its first part runs
def raw.k1(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: Fms(), h: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))) == None{} : Maybe<&2, Cd.Val>}) ->
  K.KR1(kd, N.St(N.rw(Nv.Tup.out(q, oa, ob)), P.en1(P.pick(N.ms(Nv.Tup.out(q, oa, ob)), vs)), fs), N.St(N.rw(oa), P.en1(P.pick(N.ms(oa), vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), S.xc(True{}, ob)), S.xe(ob, vs)}, fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), None{}, h) :
        K.KR1(kd, N.St(N.rw(Nv.Tup.out.of(_, q, sa, ca, ra, sb, cb, rb)), P.en1(P.pick(N.ms(Nv.Tup.out.of(_, q, sa, ca, ra, sb, cb, rb)), vs)), fs), N.St(ra, P.en1(P.pick(sa, vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), rb), P.en1(P.pick(sb, vs))}, fs}))
      P.wait.run2(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), rb), ra, kd, vs, fs)

def raw.tup(c: Maybe<&2, Cd.Val>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +xs: List<&2, Ex>, +B: Bs, +ok: Ok(Wy.raw{Bk.Term.Tup{q, a, b}, es, xs, B}, ds),
  +e: {Nv.Tup.const(q, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))) == c : Maybe<&2, Cd.Val>}) -> Nx<ds, den(ds, Wy.raw{Bk.Term.Tup{q, a, b}, es, xs, B})>:
  match c:
    case Some{+x}:
      (+h0, (+hs, (+h2, +h3))) = ok
      +sg = Nv.Sigs.of(ds)
      +K0 = Exs.fs(sg, xs, B)
      +vs = Gh.val(sg, es)
      +g = {Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)} : Gh.G}
      %Equal.sym(Cd.Step, den(ds, Wy.raw{Bk.Term.Tup{q, a, b}, es, xs, B}), N.St(Cd.Code.lit{Gh.val(sg, g)}, P.en1(Cd.Val.nil{}), K0), raw.lit(q, S.xo(sg, a, es), S.xo(sg, b, es), vs, Nv.Book.code(ds), K0, x, Gh.val(sg, g), e, Sf.cn.eq(q, a, b, ds, es, x, Co.tup.cn(q, a, b, ds, es, x, e)))) : Nx<ds, _>
      lit.nx(g, ds, P.en1(Cd.Val.nil{}), xs, B, (full.no(Gh.full(g), need(xs, B), h0), ((Kn.pair(q, a, b, ds, es, x, e, Sf.cn.eq(q, a, b, ds, es, x, Co.tup.cn(q, a, b, ds, es, x, e))), (Rw.raw.wf(a, ds, es, hs), Rw.raw.wf(b, ds, es, hs))), (h2, h3))))
    case None{}:
      (+h0, (+hs, (+h2, +h3))) = ok
      +sg = Nv.Sigs.of(ds)
      +K0 = Exs.fs(sg, xs, B)
      +vs = Gh.val(sg, es)
      Nx.goes{Wy.raw{a, es, Con{Ex.run{q, b, es}, xs}, B}, (h0, (hs, (((h0, hs), h2), h3))), {==},
        Ca.goes.kr(Nv.Book.code(ds), den(ds, Wy.raw{Bk.Term.Tup{q, a, b}, es, xs, B}), den(ds, Wy.raw{a, es, Con{Ex.run{q, b, es}, xs}, B}), raw.k1(q, S.xo(sg, a, es), S.xo(sg, b, es), vs, Nv.Book.code(ds), K0, e))}

def raw.nt(+u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +xs: List<&2, Ex>, +B: Bs, +ok: Ok(Wy.raw{u, es, xs, B}, ds), h: {Rk.is_tup(u) == False{} : Bool}) -> Nx<ds, den(ds, Wy.raw{u, es, xs, B})>:
  (+h0, (+hs, (+h2, +h3))) = ok
  +L = Exs.fs(Nv.Sigs.of(ds), xs, B)
  +g = Rw.RAW(ds, u, es)
  Nx.last{Wy.ret{g, xs, B}, (full.no(Gh.full(g), need(xs, B), h0), (Rw.raw.wf(u, ds, es, hs), (h2, h3))), ret.live(ds, Gh.val(Nv.Sigs.of(ds), g), xs, B), L, Ls.ex{xs, B, h2, h3, {==}},
    Ca.kv.last(Nv.Book.code(ds), den(ds, Wy.raw{u, es, xs, B}), Gh.val(Nv.Sigs.of(ds), g), L, Rk.raw.l(u, ds, es, L, h))}

def raw.nx(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +xs: List<&2, Ex>, +B: Bs, +ok: Ok(Wy.raw{u, es, xs, B}, ds)) -> Nx<ds, den(ds, Wy.raw{u, es, xs, B})>:
  match u:
    case Bk.Term.Tup{+q, +a, +b}:
      raw.tup(Nv.Tup.const(q, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))), q, a, b, ds, es, xs, B, ok, {==})
    case Bk.Term.Var{+y0}:
      raw.nt(Bk.Term.Var{y0}, ds, es, xs, B, ok, {==})
    case Bk.Term.Ref{+y0}:
      raw.nt(Bk.Term.Ref{y0}, ds, es, xs, B, ok, {==})
    case Bk.Term.Lam{+y0, +y1}:
      raw.nt(Bk.Term.Lam{y0, y1}, ds, es, xs, B, ok, {==})
    case Bk.Term.Prj{+y0}:
      raw.nt(Bk.Term.Prj{y0}, ds, es, xs, B, ok, {==})
    case Bk.Term.Mat{+y0, +y1, +y2}:
      raw.nt(Bk.Term.Mat{y0, y1, y2}, ds, es, xs, B, ok, {==})
    case Bk.Term.Efq{}:
      raw.nt(Bk.Term.Efq{}, ds, es, xs, B, ok, {==})
    case Bk.Term.App{+y0, +y1, +y2}:
      raw.nt(Bk.Term.App{y0, y1, y2}, ds, es, xs, B, ok, {==})
    case Bk.Term.Ann{+y0, +y1}:
      raw.nt(Bk.Term.Ann{y0, y1}, ds, es, xs, B, ok, {==})
    case Bk.Term.Let{+y0, +y1, +y2}:
      raw.nt(Bk.Term.Let{y0, y1, y2}, ds, es, xs, B, ok, {==})
    case Bk.Term.Min{+y0, +y1}:
      raw.nt(Bk.Term.Min{y0, y1}, ds, es, xs, B, ok, {==})
    case Bk.Term.Rwt{+y0, +y1, +y2}:
      raw.nt(Bk.Term.Rwt{y0, y1, y2}, ds, es, xs, B, ok, {==})
    case Bk.Term.Lab{+y0}:
      raw.nt(Bk.Term.Lab{y0}, ds, es, xs, B, ok, {==})
    case Bk.Term.Rfl{}:
      raw.nt(Bk.Term.Rfl{}, ds, es, xs, B, ok, {==})
    case Bk.Term.Typ{+y0}:
      raw.nt(Bk.Term.Typ{y0}, ds, es, xs, B, ok, {==})
    case Bk.Term.All{+y0, +y1, +y2}:
      raw.nt(Bk.Term.All{y0, y1, y2}, ds, es, xs, B, ok, {==})
    case Bk.Term.Sig{+y0, +y1, +y2}:
      raw.nt(Bk.Term.Sig{y0, y1, y2}, ds, es, xs, B, ok, {==})
    case Bk.Term.Enu{+y0}:
      raw.nt(Bk.Term.Enu{y0}, ds, es, xs, B, ok, {==})
    case Bk.Term.Eql{+y0, +y1, +y2}:
      raw.nt(Bk.Term.Eql{y0, y1, y2}, ds, es, xs, B, ok, {==})

# A value and its frame
# ---------------------

def ex.nx(x: Ex, +ds: List<&2, Bk.Def>, +g: Gh.G, +xs: List<&2, Ex>, +B: Bs, +ok: Ok(Wy.ret{g, Con{x, xs}, B}, ds)) -> Nx<ds, den(ds, Wy.ret{g, Con{x, xs}, B})>:
  match x:
    case Ex.run{+q, +b, +es}:
      (_, (+hw, (((+hn, +hs), +h2), +h3))) = ok
      Nx.goes{Wy.raw{b, es, Con{Ex.pb{q, g}, xs}, B}, (hn, (hs, (((full.no(Bool.or(Cd.Quan.is_dead(q), Gh.full(g)), need(xs, B), hn), hw), h2), h3))), {==}, (1n, ({==}, {==}))}
    case Ex.pb{+q, +a}:
      (+hf, (+hw, (((+hn, +ha), +h2), +h3))) = ok
      +g2 = {Gh.G.tup{q, a, g} : Gh.G}
      Nx.last{Wy.ret{g2, xs, B}, (full.i(Bool.or(Cd.Quan.is_dead(q), Gh.full(a)), Gh.full(g), need(xs, B), hn, hf), ((ha, hw), (h2, h3))), ret.live(ds, Gh.val(Nv.Sigs.of(ds), g2), xs, B), Exs.fs(Nv.Sigs.of(ds), xs, B), Ls.ex{xs, B, h2, h3, {==}}, (1n, ({==}, ({==}, {==})))}
    case Ex.lit{+q, +b}:
      (+hf, (+hw, (((+hn, +hb), +h2), +h3))) = ok
      Nx.goes{Wy.lit{b, P.en1(Gh.val(Nv.Sigs.of(ds), g)), Con{Ex.pb{q, g}, xs}, B}, (hn, (hb, (((full.or(q, Gh.full(g), need(xs, B), hf), hw), h2), h3))), {==}, (0n, ({==}, {==}))}

# Right states
# ------------

# the way of a step of the simulation
def mid.nx(+ds: List<&2, Bk.Def>, +s: Cd.Step, -t: Cd.Step, m: S.Mid<ds, Nil{}, s, t>, live: {Kp.is_stuck(s) == False{} : Bool}, goes: @h: Ca.Goes(Nv.Book.code(ds), s, t) -> Nx<ds, s>,
  last: @+L: Fms() -> @lf: S.Lf<ds, Nil{}, L> -> @h: Ca.Last(Nv.Book.code(ds), s, t, L) -> Nx<ds, s>) -> Nx<ds, s>:
  match m:
    case S.Mid.goes{h}:
      goes(h)
    case S.Mid.last{+L, lf, h}:
      last(L, lf, h)
    case S.Mid.raw{S.Raws.of{+u, +es, +f, +fs, hs, ho, hf, h}}:
      nx.pre(ds, s, den(ds, Wy.raw{u, es, Nil{}, Bs.dead{f, fs}}), h, raw.nx(u, ds, es, Nil{}, Bs.dead{f, fs}, ({==}, (hs, ({==}, (ho, hf))))), {==}, {==})
    case S.Mid.now{e}:
      Kp.stuck.no(Nx<ds, s>, s, e, live)
    case S.Mid.lit{+g, +X, +fs, hg, hc, hw, hf, h}:
      nx.pre(ds, s, den(ds, Wy.lit{g, X, Nil{}, Bs.live{fs}}), h, lit.nx(g, ds, X, Nil{}, Bs.live{fs}, (hg, ((hc, hw), ({==}, hf)))), {==}, {==})

def halts.nx(+ds: List<&2, Bk.Def>, +s: Cd.Step, h: Kp.Hp(ds, s), g: Ca.Goes(Nv.Book.code(ds), s, Cd.Step.stuck{})) -> Nx<ds, s>:
  (+gs, (ok, (+j, e))) = h
  (+i, (c, r)) = g
  +L = S.kfs(Nv.Sigs.of(ds), gs, Nil{})
  Nx.stuck{L, Ls.lf{S.Lf.fr{gs, ok, {==}}}, Ca.last.calm(j, 1n+i, Nv.Book.code(ds), s, L, e, c, r)}

def go.nx(b: Bool, +ds: List<&2, Bk.Def>, +s: Cd.Step, +d: S.Cf, +ok: S.Ok(d, ds), l: S.Lands(d, ds, Nil{}, s), m: S.Mid<ds, Nil{}, s, S.kst(ds, d, Nil{})>, +live: {Kp.is_stuck(s) == False{} : Bool}, +e: {Kp.is_stuck(S.kst(ds, d, Nil{})) == b : Bool}) -> Nx<ds, s>:
  match b:
    case False{}:
      mid.nx(ds, s, S.kst(ds, d, Nil{}), m, live, h => Nx.goes{Wy.cf{d}, ok, e, h}, +L => lf => h => Nx.last{Wy.cf{d}, ok, e, L, Ls.lf{lf}, h})
    case True{}:
      +es = {Kp.stuck.of(S.kst(ds, d, Nil{}), e) : {S.kst(ds, d, Nil{}) == Cd.Step.stuck{} : Cd.Step}}
      mid.nx(ds, s, S.kst(ds, d, Nil{}), m, live, h => halts.nx(ds, s, Kp.lands(d, ds, s, ok, e, l), (%es : Ca.Goes(Nv.Book.code(ds), s, _); h)), +L => lf => h => Nx.stuck{L, Ls.lf{lf}, (%es : Ca.Last(Nv.Book.code(ds), s, _, L); h)})

def on.nx(+ds: List<&2, Bk.Def>, +s: Cd.Step, live: {Kp.is_stuck(s) == False{} : Bool}, h: S.Halts<ds, Nil{}, s>, g: Ca.Goes(Nv.Book.code(ds), s, Cd.Step.stuck{})) -> Nx<ds, s>:
  match h:
    case S.Halts.on{+gs, ok, k}:
      halts.nx(ds, s, (gs, (ok, k)), g)
    case S.Halts.now{e}:
      Kp.stuck.no(Nx<ds, s>, s, e, live)

def res.nx(+ds: List<&2, Bk.Def>, +c: S.Cf, r: S.Res<ds, Nil{}, c>, +live: {Kp.is_stuck(S.kst(ds, c, Nil{})) == False{} : Bool}) -> Nx<ds, S.kst(ds, c, Nil{})>:
  match r:
    case S.Res.go{+d, _, +ok, _, _, _, _, l, m}:
      go.nx(Kp.is_stuck(S.kst(ds, d, Nil{})), ds, S.kst(ds, c, Nil{}), d, ok, l, m, live, {==})
    case S.Res.stuck{_, _, _, h, m}:
      mid.nx(ds, S.kst(ds, c, Nil{}), Cd.Step.stuck{}, m, live, g => on.nx(ds, S.kst(ds, c, Nil{}), live, h, g), +L => lf => g => Nx.stuck{L, Ls.lf{lf}, g})
    case S.Res.fin{+g, _, _, e}:
      %Equal.sym(S.Cf, c, S.Cf.ret{g, Nil{}}, e) : Nx<ds, S.kst(ds, _, Nil{})>
      Nx.done{Gh.val(Nv.Sigs.of(ds), g), {==}}

def cf.if(b: Bool, +c: S.Cf, +ds: List<&2, Bk.Def>, +ok: S.Ok(c, ds), +e: {Kp.is_stuck(S.kst(ds, c, Nil{})) == b : Bool}) -> Nx<ds, S.kst(ds, c, Nil{})>:
  match b:
    case True{}:
      Nx.now{Kp.stuck.of(S.kst(ds, c, Nil{}), e)}
    case False{}:
      res.nx(ds, c, St.step(c, ds, Nil{}, ok), e)

def cf.nx(+c: S.Cf, +ds: List<&2, Bk.Def>, +ok: S.Ok(c, ds)) -> Nx<ds, S.kst(ds, c, Nil{})>:
  cf.if(Kp.is_stuck(S.kst(ds, c, Nil{})), c, ds, ok, {==})

# A frame that takes a dead value
# -------------------------------

def dd(+ds: List<&2, Bk.Def>, +f: S.Fr, +g: Gh.G, +fs: List<&2, S.Fr>) -> Data:
  Nx<ds, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfr(Nv.Sigs.of(ds), f, S.kfs(Nv.Sigs.of(ds), fs, Nil{})))>

def dd.res(+f: S.Fr, +ds: List<&2, Bk.Def>, +g: Gh.G, +fs: List<&2, S.Fr>, r: S.Res<ds, Nil{}, S.Cf.ret{g, Con{f, fs}}>) -> dd(ds, f, g, fs):
  res.nx(ds, S.Cf.ret{g, Con{f, fs}}, r, Kp.ns.fr(f, Nv.Sigs.of(ds), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, Nil{})))

def dd.let(+ds: List<&2, Bk.Def>, +f: Bk.Term, +es: Gh.G, +g: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds)) -> dd(ds, S.Fr.let{Bk.Quan.Q0{}, f, es}, g, fs):
  +sg = Nv.Sigs.of(ds)
  +o = Nv.Term.out(sg, f, Con{True{}, Gh.tns(es)}, None{}, None{}, Nil{})
  +X = {Cd.Val.con{P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(sg, es)), Cd.Val.con{Gh.val(sg, g), Cd.Val.nil{}}} : Cd.Val}
  +K0 = S.kfs(sg, fs, Nil{})
  Nx.goes{Wy.cf{S.Cf.ev{f, Gh.G.con{True{}, g, es}, fs}}, (({==}, (hw, hs)), hf), {==},
    Ca.goes.kr(Nv.Book.code(ds), Cd.Step.ret(Gh.val(sg, g), S.kfr(sg, S.Fr.let{Bk.Quan.Q0{}, f, es}, K0)), S.kst(ds, S.Cf.ev{f, Gh.G.con{True{}, g, es}, fs}, Nil{}),
      Sr2.bind.run1(Bk.Quan.Q0{}, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o), Nv.Book.code(ds), X, Gh.val(sg, g), Gh.val(sg, es), Cd.Val.nil{}, K0, {==}, {==}, {==}, {==}, {==}))}

def dd.nx(f: S.Fr, +ds: List<&2, Bk.Def>, +g: Gh.G, +fs: List<&2, S.Fr>, +hw: Gh.wf(g, ds), +ho: S.DdOk(f, ds), +hf: S.FsOk(fs, ds)) -> dd(ds, f, g, fs):
  match f:
    case S.Fr.fun{Bk.Quan.Q0{}, +f0}:
      (h1, h2) = ho
      dd.res(S.Fr.fun{Bk.Quan.Q0{}, f0}, ds, g, fs, Sr.r.fun(ds, Nil{}, g, fs, hw, hf, Bk.Quan.Q0{}, {==}, f0, h1, h2))
    case S.Fr.fun0{Bk.Quan.Q0{}, +k, +v}:
      dd.res(S.Fr.fun0{Bk.Quan.Q0{}, k, v}, ds, g, fs, Sr.r.fun0(ds, Nil{}, g, fs, hw, hf, Bk.Quan.Q0{}, {==}, k, v, ho))
    case S.Fr.sl{+k, +v, +R, Bk.Quan.Q0{}, +rest, +es}:
      (h1, (h2, (h3, h4))) = ho
      dd.res(S.Fr.sl{k, v, R, Bk.Quan.Q0{}, rest, es}, ds, g, fs, Sq.r.sl(ds, Nil{}, g, fs, hw, hf, k, v, R, Bk.Quan.Q0{}, {==}, rest, es, h1, h2, h3, h4))
    case S.Fr.let{Bk.Quan.Q0{}, +f0, +es}:
      dd.let(ds, f0, es, g, fs, ho, hw, hf)
    case S.Fr.tupb{Bk.Quan.Q0{}, +b, +es}:
      dd.res(S.Fr.tupb{Bk.Quan.Q0{}, b, es}, ds, g, fs, Sr.r.tupb(ds, Nil{}, g, fs, hw, hf, Bk.Quan.Q0{}, {==}, b, es, ho))
    case S.Fr.arg{+y0, +y1, +y2}:
      Empty.absurd(dd(ds, S.Fr.arg{y0, y1, y2}, g, fs), ho)
    case S.Fr.fun{Bk.Quan.Q1{}, +y1}:
      Empty.absurd(dd(ds, S.Fr.fun{Bk.Quan.Q1{}, y1}, g, fs), ho)
    case S.Fr.fun{Bk.Quan.Q2{}, +y1}:
      Empty.absurd(dd(ds, S.Fr.fun{Bk.Quan.Q2{}, y1}, g, fs), ho)
    case S.Fr.fun0{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(dd(ds, S.Fr.fun0{Bk.Quan.Q1{}, y1, y2}, g, fs), ho)
    case S.Fr.fun0{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(dd(ds, S.Fr.fun0{Bk.Quan.Q2{}, y1, y2}, g, fs), ho)
    case S.Fr.app{+y0, +y1, +y2, +y3}:
      Empty.absurd(dd(ds, S.Fr.app{y0, y1, y2, y3}, g, fs), ho)
    case S.Fr.sl{+y0, +y1, +y2, Bk.Quan.Q1{}, +y4, +y5}:
      Empty.absurd(dd(ds, S.Fr.sl{y0, y1, y2, Bk.Quan.Q1{}, y4, y5}, g, fs), ho)
    case S.Fr.sl{+y0, +y1, +y2, Bk.Quan.Q2{}, +y4, +y5}:
      Empty.absurd(dd(ds, S.Fr.sl{y0, y1, y2, Bk.Quan.Q2{}, y4, y5}, g, fs), ho)
    case S.Fr.let{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(dd(ds, S.Fr.let{Bk.Quan.Q1{}, y1, y2}, g, fs), ho)
    case S.Fr.let{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(dd(ds, S.Fr.let{Bk.Quan.Q2{}, y1, y2}, g, fs), ho)
    case S.Fr.tupb{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(dd(ds, S.Fr.tupb{Bk.Quan.Q1{}, y1, y2}, g, fs), ho)
    case S.Fr.tupb{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(dd(ds, S.Fr.tupb{Bk.Quan.Q2{}, y1, y2}, g, fs), ho)
    case S.Fr.tupa{+y0, +y1}:
      Empty.absurd(dd(ds, S.Fr.tupa{y0, y1}, g, fs), ho)
    case S.Fr.rawb{+y0, +y1}:
      Empty.absurd(dd(ds, S.Fr.rawb{y0, y1}, g, fs), ho)
    case S.Fr.rwt{+y0, +y1, +y2}:
      Empty.absurd(dd(ds, S.Fr.rwt{y0, y1, y2}, g, fs), ho)
    case S.Fr.minb{+y0, +y1}:
      Empty.absurd(dd(ds, S.Fr.minb{y0, y1}, g, fs), ho)
    case S.Fr.mina{+y0}:
      Empty.absurd(dd(ds, S.Fr.mina{y0}, g, fs), ho)
    case S.Fr.start{+y0}:
      Empty.absurd(dd(ds, S.Fr.start{y0}, g, fs), ho)

# FACT: each state of these kinds has a next one
def wy.nx(w: Wy, +ds: List<&2, Bk.Def>, +ok: Ok(w, ds)) -> Nx<ds, den(ds, w)>:
  match w:
    case Wy.cf{+c}:
      cf.nx(c, ds, ok)
    case Wy.raw{+u, +es, +xs, +B}:
      raw.nx(u, ds, es, xs, B, ok)
    case Wy.lit{+g, +E, +xs, +B}:
      lit.nx(g, ds, E, xs, B, ok)
    case Wy.ret{+g, Con{+x, +xs}, +B}:
      ex.nx(x, ds, g, xs, B, ok)
    case Wy.ret{+g, Nil{}, Bs.live{+fs}}:
      (hf, (hw, (_, h))) = ok
      cf.nx(S.Cf.ret{g, fs}, ds, (hf, (hw, h)))
    case Wy.ret{+g, Nil{}, Bs.dead{+f, +fs}}:
      (_, (hw, (_, (ho, h)))) = ok
      dd.nx(f, ds, g, fs, hw, ho, h)

# Kinds
# -----

# a frame that waits for a dead value takes a term
def dd.k(f: S.Fr, +ds: List<&2, Bk.Def>, +kf: Fms(), h: S.DdOk(f, ds), hk: Kk.Fk(kf, ds, Kk.tm())) -> Kk.Fk(S.kfr(Nv.Sigs.of(ds), f, kf), ds, Kk.tm()):
  match f:
    case S.Fr.fun{Bk.Quan.Q0{}, +f0}:
      (_, hw) = h
      Kk.one.k(Cd.Code.app{Cd.Quan.is_dead(Bk.Quan.Q0{}), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Gh.val(Nv.Sigs.of(ds), f0), ds, kf, Kk.tm(), Kk.wf.k(f0, ds, hw), ({==}, {==}, {==}), hk)
    case S.Fr.fun0{Bk.Quan.Q0{}, _, _}:
      (Nil{}, (Kk.tm(), (Unit{}, (((({==}, ({==}, Unit{}))), {==}), hk))))
    case S.Fr.sl{+k, _, +R, Bk.Quan.Q0{}, +rest, +es}:
      (_, (hr, (hs, _))) = h
      Kk.slot.k(R, ds, S.spf(Nv.Sigs.of(ds), rest, es, k, Con{Cd.Quan.is_dead(Bk.Quan.Q0{}), S.dl(R)}, kf), hr, Kk.spf.k(rest, ds, es, k, Con{Cd.Quan.is_dead(Bk.Quan.Q0{}), S.dl(R)}, kf, hs, hk))
    case S.Fr.let{Bk.Quan.Q0{}, +f0, +es}:
      +o = Nv.Term.out(Nv.Sigs.of(ds), f0, Con{Cd.Quan.is_dead(Bk.Quan.Q0{}), Gh.tns(es)}, None{}, None{}, Nil{})
      Kk.one.k(Nv.Lam.bind(None{}, Bk.Quan.Q0{}, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o)), P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(Nv.Sigs.of(ds), es)), ds, kf, Kk.ls(),
        Kk.pick.k(Nv.Mask.tail(N.ms(o)), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), Kk.we.k(es, ds, h)),
        Cn.lam.bind(None{}, Bk.Quan.Q0{}, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o), Nv.Book.code(ds), [Kk.ls(), Kk.tm()], Kk.tm(), {==}, {==}, {==}, Unit{},
          Kk.out.code(o, Nv.Book.code(ds), C.E1(), Tm.out.k(ds, f0, Con{Cd.Quan.is_dead(Bk.Quan.Q0{}), Gh.tns(es)}, None{}, None{}, Nil{}))), hk)
    case S.Fr.tupb{Bk.Quan.Q0{}, +b, +es}:
      Kk.x.k(Cd.Code.pair_b(Bk.Quan.Q0{}), False{}, b, es, ds, kf, Kk.tm(), Kk.tm(), h, ({==}, {==}, {==}), hk)
    case S.Fr.arg{+y0, +y1, +y2}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.arg{y0, y1, y2}, kf), ds, Kk.tm()), h)
    case S.Fr.fun{Bk.Quan.Q1{}, +y1}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.fun{Bk.Quan.Q1{}, y1}, kf), ds, Kk.tm()), h)
    case S.Fr.fun{Bk.Quan.Q2{}, +y1}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.fun{Bk.Quan.Q2{}, y1}, kf), ds, Kk.tm()), h)
    case S.Fr.fun0{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.fun0{Bk.Quan.Q1{}, y1, y2}, kf), ds, Kk.tm()), h)
    case S.Fr.fun0{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.fun0{Bk.Quan.Q2{}, y1, y2}, kf), ds, Kk.tm()), h)
    case S.Fr.app{+y0, +y1, +y2, +y3}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.app{y0, y1, y2, y3}, kf), ds, Kk.tm()), h)
    case S.Fr.sl{+y0, +y1, +y2, Bk.Quan.Q1{}, +y4, +y5}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.sl{y0, y1, y2, Bk.Quan.Q1{}, y4, y5}, kf), ds, Kk.tm()), h)
    case S.Fr.sl{+y0, +y1, +y2, Bk.Quan.Q2{}, +y4, +y5}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.sl{y0, y1, y2, Bk.Quan.Q2{}, y4, y5}, kf), ds, Kk.tm()), h)
    case S.Fr.let{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.let{Bk.Quan.Q1{}, y1, y2}, kf), ds, Kk.tm()), h)
    case S.Fr.let{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.let{Bk.Quan.Q2{}, y1, y2}, kf), ds, Kk.tm()), h)
    case S.Fr.tupb{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.tupb{Bk.Quan.Q1{}, y1, y2}, kf), ds, Kk.tm()), h)
    case S.Fr.tupb{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.tupb{Bk.Quan.Q2{}, y1, y2}, kf), ds, Kk.tm()), h)
    case S.Fr.tupa{+y0, +y1}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.tupa{y0, y1}, kf), ds, Kk.tm()), h)
    case S.Fr.rawb{+y0, +y1}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.rawb{y0, y1}, kf), ds, Kk.tm()), h)
    case S.Fr.rwt{+y0, +y1, +y2}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.rwt{y0, y1, y2}, kf), ds, Kk.tm()), h)
    case S.Fr.minb{+y0, +y1}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.minb{y0, y1}, kf), ds, Kk.tm()), h)
    case S.Fr.mina{+y0}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.mina{y0}, kf), ds, Kk.tm()), h)
    case S.Fr.start{+y0}:
      Empty.absurd(Kk.Fk(S.kfr(Nv.Sigs.of(ds), S.Fr.start{y0}, kf), ds, Kk.tm()), h)

def bs.k(B: Bs, +ds: List<&2, Bk.Def>, h: BsOk(B, ds)) -> Kk.Fk(Bs.fs(Nv.Sigs.of(ds), B), ds, Kk.tm()):
  match B:
    case Bs.live{+fs}:
      Kk.frs.k(fs, ds, h)
    case Bs.dead{+f, +fs}:
      (ho, hf) = h
      dd.k(f, ds, S.kfs(Nv.Sigs.of(ds), fs, Nil{}), ho, Kk.frs.k(fs, ds, hf))

def ex.k(x: Ex, -n: Bool, +ds: List<&2, Bk.Def>, -kf: Fms(), h: ExOk(x, n, ds), hk: Kk.Fk(kf, ds, Kk.tm())) -> Kk.Fk(Con{Ex.fr(Nv.Sigs.of(ds), x), kf}, ds, Kk.tm()):
  match x:
    case Ex.run{+q, +b, +es}:
      (_, hs) = h
      Kk.x.k(Cd.Code.pair_b(q), True{}, b, es, ds, kf, Kk.tm(), Kk.tm(), hs, ({==}, {==}, {==}), hk)
    case Ex.pb{+q, +a}:
      (_, hw) = h
      Kk.one.k(Cd.Code.pair_b(q), Gh.val(Nv.Sigs.of(ds), a), ds, kf, Kk.tm(), Kk.wf.k(a, ds, hw), ({==}, {==}, {==}), hk)
    case Ex.lit{+q, +b}:
      (_, (hc, _)) = h
      (Nil{}, (Kk.tm(), (Unit{}, ((Kk.tm(), ((hc, {==}), ({==}, {==}, {==}))), hk))))

def exs.k(xs: List<&2, Ex>, +ds: List<&2, Bk.Def>, +B: Bs, h: ExsOk(xs, B, ds), hb: BsOk(B, ds)) -> Kk.Fk(Exs.fs(Nv.Sigs.of(ds), xs, B), ds, Kk.tm()):
  match xs:
    case Nil{}:
      bs.k(B, ds, hb)
    case Con{+x, +rest}:
      (h1, h2) = h
      ex.k(x, need(rest, B), ds, Exs.fs(Nv.Sigs.of(ds), rest, B), h1, exs.k(rest, ds, B, h2, hb))

def ty.wp(+ds: List<&2, Bk.Def>, +fs: Fms(), h: Kk.Fk(fs, ds, Kk.tm())) -> Ki.Wp(Cd.Step.ret(Cd.Val.opq{}, fs), Nv.Book.code(ds)):
  Cs.ret.wp(Cd.Val.opq{}, fs, Nv.Book.code(ds), Kk.tm(), Unit{}, h)

# The frames that wait
# --------------------

# a type for the first of the frames fs, from the kinds
# -----------------------------------------------------

def True(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# a level that has the value of a term is none where the code waits for a list
def level.no(w: Bool, h: True(Bool.or(Bool.not(w), False{}))) -> No(w):
  match w:
    case True{}:
      K.ff(No(True{}), h)
    case False{}:
      {==}

def last.nil(+c: Cd.Code, +l: Nat, h: True(Bool.and(Bool.or(Bool.not(Dr.List.waits(c, l)), False{}), True{}))) -> No(Dr.List.waits(c, l)):
  level.no(Dr.List.waits(c, l), Ktp.and.l(Bool.or(Bool.not(Dr.List.waits(c, l)), False{}), True{}, h))

# the type after the values vs, from the level l on
def last.no(vs: Cd.Val, +c: Cd.Code, +l: Nat, h: True(Wt.Fits(c, Cd.Val.snoc(vs, Cd.Val.opq{}), l))) -> No(Dr.List.waits(c, Nat.add(D.Val.count(vs), l))):
  match vs:
    case Cd.Val.con{+a, +b}:
      %K.add_succ(D.Val.count(b), l) : No(Dr.List.waits(c, _))
      last.no(b, c, 1n+l, Ktp.and.r(Bool.or(Bool.not(Dr.List.waits(c, l)), Bool.not(Ks.Val.is_term(a))), Wt.Fits(c, Cd.Val.snoc(b, Cd.Val.opq{}), 1n+l), h))
    case Cd.Val.lab{_}:
      last.nil(c, l, h)
    case Cd.Val.rfl{}:
      last.nil(c, l, h)
    case Cd.Val.opq{}:
      last.nil(c, l, h)
    case Cd.Val.tup{_, _, _}:
      last.nil(c, l, h)
    case Cd.Val.fun{_, _, _}:
      last.nil(c, l, h)
    case Cd.Val.exp{_, _}:
      last.nil(c, l, h)
    case Cd.Val.pap{_, _, _}:
      last.nil(c, l, h)
    case Cd.Val.nil{}:
      last.nil(c, l, h)

# a frame that can go on with a type waits for no list
def type.no(fs: Fms(), +kd: List<&2, Cd.Def>, w: Ki.Wp(Cd.Step.ret(Cd.Val.opq{}, fs), kd)) -> No(D.Top.waits(fs)):
  match fs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{+f, +vs}, +rest}:
      %Ktp.add.zero(D.Val.count(vs)) : No(Dr.List.waits(f, _))
      last.no(vs, f, 0n, Ktp.and.r(Wt.Tops(f, rest), Wt.Fits(f, Cd.Val.snoc(vs, Cd.Val.opq{}), 0n), Wt.takes.of(Cd.State{f, Cd.Val.snoc(vs, Cd.Val.opq{}), rest}, kd, w)))

# Gifts
# -----

# the frames fs go on with the gift g, and they wait for a list just when it is one
def Goes(+ds: List<&2, Bk.Def>, +g: Kf.Gift, -fs: Fms()) -> Data:
  K.P2(Nx<ds, Cd.Step.ret(Kf.Gift.val(g), fs)>, K.P2(Ki.Wp(Cd.Step.ret(Kf.Gift.val(g), fs), Nv.Book.code(ds)), {D.Top.waits(fs) == Kf.Gift.is_list(g) : Bool}))

# the frame f over rest can go on with a type, or with a list of types
def Got(+ds: List<&2, Bk.Def>, -f: Cd.Frame, -rest: Fms()) -> Data:
  Sigma<&2, &2, Kf.Gift, g => Goes(ds, g, Con{f, rest})>

def goes.type(+ds: List<&2, Bk.Def>, +fs: Fms(), x: Nx<ds, Cd.Step.ret(Cd.Val.opq{}, fs)>, +w: Ki.Wp(Cd.Step.ret(Cd.Val.opq{}, fs), Nv.Book.code(ds))) -> Goes(ds, Kf.Gift.term{}, fs):
  (x, (w, type.no(fs, Nv.Book.code(ds), w)))

def goes.of(g: Kf.Gift, +ds: List<&2, Bk.Def>, +fs: Fms(), x: Nx<ds, Cd.Step.ret(Kf.Gift.val(g), fs)>, +w: Ki.Wp(Cd.Step.ret(Kf.Gift.val(g), fs), Nv.Book.code(ds)), l: Kf.Lists(g, fs)) -> Goes(ds, g, fs):
  match g:
    case Kf.Gift.term{}:
      goes.type(ds, fs, x, w)
    case Kf.Gift.list{_}:
      (x, (w, l))

def at.got(+ds: List<&2, Bk.Def>, +f: Cd.Frame, +rest: Fms(), a: Kf.At(ds, f, rest)) -> Got(ds, f, rest):
  (+g, (+c, (+ok, (hg, (+e, l))))) = a
  (g, goes.of(g, ds, Con{f, rest}, (%e : Nx<ds, _>; cf.nx(c, ds, ok)), (%e : Ki.Wp(_, Nv.Book.code(ds)); Kk.gives.wp(c, ds, ok, hg)), l))

def one(top: Fms(), +ds: List<&2, Bk.Def>, +g: Cd.Frame, +fs: Fms(), +f: Cd.Frame, +rest: Fms(), +e: {Con{g, fs} == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}, a: Got(ds, g, fs), ih: @+t: Fms() -> {fs == List.append(&2, Cd.Frame, t, Con{f, rest}) : Fms()} -> Got(ds, f, rest)) -> Got(ds, f, rest):
  match top:
    case Nil{}:
      %Equal.cong(Fms(), Cd.Frame, z => Kf.hd(z, g), Con{g, fs}, Con{f, rest}, e) : Got(ds, _, rest)
      %Equal.cong(Fms(), Fms(), z => Kf.tl(z), Con{g, fs}, Con{f, rest}, e) : Got(ds, g, _)
      a
    case Con{+t, +more}:
      ih(more, Equal.cong(Fms(), Fms(), z => Kf.tl(z), Con{g, fs}, Con{t, List.append(&2, Cd.Frame, more, Con{f, rest})}, e))

def lf.in(-L: Fms(), +ds: List<&2, Bk.Def>, +top: Fms(), +f: Cd.Frame, +rest: Fms(), lf: S.Lf<ds, Nil{}, L>, e: {L == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}) -> Got(ds, f, rest):
  match lf:
    case S.Lf.fr{+gs, ok, q}:
      at.got(ds, f, rest, Kf.fs.in(gs, top, ds, ok, f, rest, (%q : {_ == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}; e)))
    case S.Lf.sp{+k, +v, +d, +fl, +rs, +es, +fs, hd, hs, +hf, hc, q}:
      at.got(ds, f, rest, Kf.spf.in(rs, top, ds, k, v, d, fl, es, fs, hd, hs, hf, hc, f, rest, (%q : {_ == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}; e), +t => e2 => Kf.fs.in(fs, t, ds, hf, f, rest, e2)))

# the frame of f, and those below it
type Hd<-ds: List<&2, Bk.Def>, -f: S.Fr, -fs: List<&2, S.Fr>> is Data:
  Hd.of{g: Cd.Frame, L: Fms(), lf: S.Lf<ds, Nil{}, L>, e: {S.kfr(Nv.Sigs.of(ds), f, S.kfs(Nv.Sigs.of(ds), fs, Nil{})) == Con{g, L} : Fms()}}

def hd.of(f: S.Fr, +ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, ho: S.DdOk(f, ds), hf: S.FsOk(fs, ds)) -> Hd<ds, f, fs>:
  match f:
    case S.Fr.sl{+k, +v, +R, Bk.Quan.Q0{}, +rs, +es}:
      (h1, (_, (h3, h4))) = ho
      Hd.of{S.kf.slot(R, Nv.Sigs.of(ds)), S.spf(Nv.Sigs.of(ds), rs, es, k, Con{True{}, S.dl(R)}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})),
        S.Lf.sp{k, v, True{}, S.dl(R), rs, es, fs, h1, h3, hf, (%Equal.sym(Nat, S.bln(S.dl(R)), S.rln(R), S.dl.bln(R)) : S.CntOk(_, rs, v); h4), {==}}, {==}}
    case S.Fr.arg{+y0, +y1, +y2}:
      Empty.absurd(Hd<ds, S.Fr.arg{y0, y1, y2}, fs>, ho)
    case S.Fr.fun{Bk.Quan.Q0{}, +y1}:
      Hd.of{Cd.Frame{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, P.en1(Gh.val(Nv.Sigs.of(ds), y1))}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}), S.Lf.fr{fs, hf, {==}}, {==}}
    case S.Fr.fun{Bk.Quan.Q1{}, +y1}:
      Empty.absurd(Hd<ds, S.Fr.fun{Bk.Quan.Q1{}, y1}, fs>, ho)
    case S.Fr.fun{Bk.Quan.Q2{}, +y1}:
      Empty.absurd(Hd<ds, S.Fr.fun{Bk.Quan.Q2{}, y1}, fs>, ho)
    case S.Fr.fun0{Bk.Quan.Q0{}, +y1, +y2}:
      Hd.of{Cd.Frame{Cd.Code.call{y1, [Nv.Atom.flag(True{}), Cd.Atom.loc{0n}]}, Cd.Val.nil{}}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}), S.Lf.fr{fs, hf, {==}}, {==}}
    case S.Fr.fun0{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(Hd<ds, S.Fr.fun0{Bk.Quan.Q1{}, y1, y2}, fs>, ho)
    case S.Fr.fun0{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(Hd<ds, S.Fr.fun0{Bk.Quan.Q2{}, y1, y2}, fs>, ho)
    case S.Fr.app{+y0, +y1, +y2, +y3}:
      Empty.absurd(Hd<ds, S.Fr.app{y0, y1, y2, y3}, fs>, ho)
    case S.Fr.sl{+y0, +y1, +y2, Bk.Quan.Q1{}, +y4, +y5}:
      Empty.absurd(Hd<ds, S.Fr.sl{y0, y1, y2, Bk.Quan.Q1{}, y4, y5}, fs>, ho)
    case S.Fr.sl{+y0, +y1, +y2, Bk.Quan.Q2{}, +y4, +y5}:
      Empty.absurd(Hd<ds, S.Fr.sl{y0, y1, y2, Bk.Quan.Q2{}, y4, y5}, fs>, ho)
    case S.Fr.let{Bk.Quan.Q0{}, +y1, +y2}:
      Hd.of{Kf.kf.let(Nv.Sigs.of(ds), Bk.Quan.Q0{}, y1, y2), S.kfs(Nv.Sigs.of(ds), fs, Nil{}), S.Lf.fr{fs, hf, {==}}, {==}}
    case S.Fr.let{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(Hd<ds, S.Fr.let{Bk.Quan.Q1{}, y1, y2}, fs>, ho)
    case S.Fr.let{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(Hd<ds, S.Fr.let{Bk.Quan.Q2{}, y1, y2}, fs>, ho)
    case S.Fr.tupb{Bk.Quan.Q0{}, +y1, +y2}:
      Hd.of{S.kf.x(Nv.Sigs.of(ds), Cd.Code.pair_b(Bk.Quan.Q0{}), False{}, y1, y2), S.kfs(Nv.Sigs.of(ds), fs, Nil{}), S.Lf.fr{fs, hf, {==}}, {==}}
    case S.Fr.tupb{Bk.Quan.Q1{}, +y1, +y2}:
      Empty.absurd(Hd<ds, S.Fr.tupb{Bk.Quan.Q1{}, y1, y2}, fs>, ho)
    case S.Fr.tupb{Bk.Quan.Q2{}, +y1, +y2}:
      Empty.absurd(Hd<ds, S.Fr.tupb{Bk.Quan.Q2{}, y1, y2}, fs>, ho)
    case S.Fr.tupa{+y0, +y1}:
      Empty.absurd(Hd<ds, S.Fr.tupa{y0, y1}, fs>, ho)
    case S.Fr.rawb{+y0, +y1}:
      Empty.absurd(Hd<ds, S.Fr.rawb{y0, y1}, fs>, ho)
    case S.Fr.rwt{+y0, +y1, +y2}:
      Empty.absurd(Hd<ds, S.Fr.rwt{y0, y1, y2}, fs>, ho)
    case S.Fr.minb{+y0, +y1}:
      Empty.absurd(Hd<ds, S.Fr.minb{y0, y1}, fs>, ho)
    case S.Fr.mina{+y0}:
      Empty.absurd(Hd<ds, S.Fr.mina{y0}, fs>, ho)
    case S.Fr.start{+y0}:
      Empty.absurd(Hd<ds, S.Fr.start{y0}, fs>, ho)

def ty.ok(n: Bool) -> Full(True{}, n):
  match n:
    case True{}:
      {==}
    case False{}:
      {==}

def dd.in(+ds: List<&2, Bk.Def>, +f0: S.Fr, +fs: List<&2, S.Fr>, +ho: S.DdOk(f0, ds), +hf: S.FsOk(fs, ds), +top: Fms(), +f: Cd.Frame, +rest: Fms(), h: Hd<ds, f0, fs>,
  e: {S.kfr(Nv.Sigs.of(ds), f0, S.kfs(Nv.Sigs.of(ds), fs, Nil{})) == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}) -> Got(ds, f, rest):
  match h:
    case Hd.of{+g, +L, +lf, +q}:
      one(top, ds, g, L, f, rest, (%q : {_ == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}; e),
        (Kf.Gift.term{}, (%q : Goes(ds, Kf.Gift.term{}, _);
          goes.type(ds, S.kfr(Nv.Sigs.of(ds), f0, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), dd.nx(f0, ds, Kf.Type.g(), fs, {==}, ho, hf), ty.wp(ds, S.kfr(Nv.Sigs.of(ds), f0, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), dd.k(f0, ds, S.kfs(Nv.Sigs.of(ds), fs, Nil{}), ho, Kk.frs.k(fs, ds, hf)))))), +t => e2 => lf.in(L, ds, t, f, rest, lf, e2))

def bs.in(B: Bs, +ds: List<&2, Bk.Def>, +hb: BsOk(B, ds), +top: Fms(), +f: Cd.Frame, +rest: Fms(), e: {Bs.fs(Nv.Sigs.of(ds), B) == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}) -> Got(ds, f, rest):
  match B:
    case Bs.live{+fs}:
      at.got(ds, f, rest, Kf.fs.in(fs, top, ds, hb, f, rest, e))
    case Bs.dead{+f0, +fs}:
      (+ho, +hf) = hb
      dd.in(ds, f0, fs, ho, hf, top, f, rest, hd.of(f0, ds, fs, ho, hf), e)

def xs.in(xs: List<&2, Ex>, +ds: List<&2, Bk.Def>, +B: Bs, +hx: ExsOk(xs, B, ds), +hb: BsOk(B, ds), +top: Fms(), +f: Cd.Frame, +rest: Fms(), +e: {Exs.fs(Nv.Sigs.of(ds), xs, B) == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}) -> Got(ds, f, rest):
  match xs:
    case Nil{}:
      bs.in(B, ds, hb, top, f, rest, e)
    case Con{+x, +r}:
      (+h1, +h2) = hx
      one(top, ds, Ex.fr(Nv.Sigs.of(ds), x), Exs.fs(Nv.Sigs.of(ds), r, B), f, rest, e, (Kf.Gift.term{}, goes.type(ds, Exs.fs(Nv.Sigs.of(ds), Con{x, r}, B), ex.nx(x, ds, Kf.Type.g(), r, B, (ty.ok(need(Con{x, r}, B)), ({==}, ((h1, h2), hb)))), ty.wp(ds, Exs.fs(Nv.Sigs.of(ds), Con{x, r}, B), exs.k(Con{x, r}, ds, B, (h1, h2), hb)))), +t => e2 => xs.in(r, ds, B, h2, hb, t, f, rest, e2))

def ls.in(-L: Fms(), +ds: List<&2, Bk.Def>, +top: Fms(), +f: Cd.Frame, +rest: Fms(), l: Ls<ds, L>, e: {L == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}) -> Got(ds, f, rest):
  match l:
    case Ls.lf{lf}:
      lf.in(L, ds, top, f, rest, lf, e)
    case Ls.ex{+xs, +B, hx, hb, q}:
      xs.in(xs, ds, B, hx, hb, top, f, rest, (%q : {_ == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}; e))

def dd.at(+ds: List<&2, Bk.Def>, +f0: S.Fr, +g: Gh.G, +fs: List<&2, S.Fr>, +top: Fms(), +f: Cd.Frame, +rest: Fms(), h: Hd<ds, f0, fs>,
  e: {K.Step.frames(Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfr(Nv.Sigs.of(ds), f0, S.kfs(Nv.Sigs.of(ds), fs, Nil{})))) == Some{List.append(&2, Cd.Frame, top, Con{f, rest})} : Kf.MF()}) -> Got(ds, f, rest):
  match h:
    case Hd.of{+g0, +L, lf, q}:
      lf.in(L, ds, top, f, rest, lf, Kf.slot.at(g0, Gh.val(Nv.Sigs.of(ds), g), L, List.append(&2, Cd.Frame, top, Con{f, rest}),
        (%q : {K.Step.frames(Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), _)) == Some{List.append(&2, Cd.Frame, top, Con{f, rest})} : Kf.MF()}; e)))

# the frames of a state
def wy.in(w: Wy, +ds: List<&2, Bk.Def>, +ok: Ok(w, ds), +top: Fms(), +f: Cd.Frame, +rest: Fms(), +e: {K.Step.frames(den(ds, w)) == Some{List.append(&2, Cd.Frame, top, Con{f, rest})} : Kf.MF()}) -> Got(ds, f, rest):
  match w:
    case Wy.cf{+c}:
      at.got(ds, f, rest, Kf.frame.at(c, ds, ok, top, f, rest, e))
    case Wy.raw{+u, +es, +xs, +B}:
      (_, (_, (hx, hb))) = ok
      xs.in(xs, ds, B, hx, hb, top, f, rest, Kf.some.inj(Exs.fs(Nv.Sigs.of(ds), xs, B), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case Wy.lit{+g, +E, +xs, +B}:
      (_, (_, (hx, hb))) = ok
      xs.in(xs, ds, B, hx, hb, top, f, rest, Kf.some.inj(Exs.fs(Nv.Sigs.of(ds), xs, B), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case Wy.ret{+g, Con{+x, +xs}, +B}:
      (_, (_, ((_, hx), hb))) = ok
      xs.in(xs, ds, B, hx, hb, top, f, rest, Kf.slot.at(Ex.fr(Nv.Sigs.of(ds), x), Gh.val(Nv.Sigs.of(ds), g), Exs.fs(Nv.Sigs.of(ds), xs, B), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case Wy.ret{+g, Nil{}, Bs.live{+fs}}:
      (hf, (hw, (_, h))) = ok
      at.got(ds, f, rest, Kf.frame.at(S.Cf.ret{g, fs}, ds, (hf, (hw, h)), top, f, rest, e))
    case Wy.ret{+g, Nil{}, Bs.dead{+f0, +fs}}:
      (_, (_, (_, (ho, hf)))) = ok
      dd.at(ds, f0, g, fs, top, f, rest, hd.of(f0, ds, fs, ho, hf), e)

# A run
# -----

# the state after n steps, from what s does: past a next state w, or on the way to it
type Reach<-ds: List<&2, Bk.Def>, -n: Nat, -u: Cd.Step> is Data:
  Reach.far{m: Nat, d: Nat, w: Wy, ok: Ok(w, ds), le: {Nat.add(d, 1n+m) == n : Nat}, q: {Cd.State.run(m, Nv.Book.code(ds), den(ds, w)) == u : Cd.Step}}
  Reach.on{i: Nat, w: Wy, ok: Ok(w, ds), live: {Kp.is_stuck(den(ds, w)) == False{} : Bool}, h: {Ca.calm(i, Nv.Book.code(ds), u) == True{} : Bool}, q: {Cd.State.run(i, Nv.Book.code(ds), u) == den(ds, w) : Cd.Step}}
  Reach.last{i: Nat, L: Fms(), lf: Ls<ds, L>, h: {Ca.calm(i, Nv.Book.code(ds), u) == True{} : Bool}, q: {K.Step.after(Nv.Book.code(ds), Cd.State.run(i, Nv.Book.code(ds), u)) == Some{L} : Kf.MF()}}
  Reach.stuck{q: {Cd.Step.stuck{} == u : Cd.Step}}
  Reach.done{v: Cd.Val, q: {Cd.Step.done{v} == u : Cd.Step}}

def R(+ds: List<&2, Bk.Def>, +n: Nat, +s: Cd.Step) -> Data:
  Reach<ds, n, Cd.State.run(n, Nv.Book.code(ds), s)>

def calm.at(+n: Nat, +i: Nat, -j: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, e: {Nat.add(n, i) == j : Nat}, h: {Ca.calm(j, kd, s) == True{} : Bool}) -> {Ca.calm(i, kd, Cd.State.run(n, kd, s)) == True{} : Bool}:
  Ca.calm.drop(n, i, kd, s, (%Equal.sym(Nat, Nat.add(n, i), j, e) : {Ca.calm(_, kd, s) == True{} : Bool}; h))

def reach.goes(+n: Nat, +j: Nat, c: Kp.Cut<n, 1n+j>, +ds: List<&2, Bk.Def>, +s: Cd.Step, +w: Wy, ok: Ok(w, ds), live: {Kp.is_stuck(den(ds, w)) == False{} : Bool}, h: {Ca.calm(1n+j, Nv.Book.code(ds), s) == True{} : Bool}, +q: {Cd.State.run(1n+j, Nv.Book.code(ds), s) == den(ds, w) : Cd.Step}) -> R(ds, n, s):
  match c:
    case Kp.Cut.le{+i, +e}:
      Reach.on{i, w, ok, live, calm.at(n, i, 1n+j, Nv.Book.code(ds), s, e, h), Equal.trans(Cd.Step, Cd.State.run(i, Nv.Book.code(ds), Cd.State.run(n, Nv.Book.code(ds), s)), Cd.State.run(1n+j, Nv.Book.code(ds), s), den(ds, w), Kp.run.split(n, i, 1n+j, Nv.Book.code(ds), s, e), q)}
    case Kp.Cut.gt{+i, +e}:
      Reach.far{1n+i, j, w, ok, (%Equal.sym(Nat, Nat.add(j, 2n+i), 1n+Nat.add(j, 1n+i), K.add_succ(j, 1n+i)) : {_ == n : Nat}; e), (%q : {Cd.State.run(1n+i, Nv.Book.code(ds), _) == Cd.State.run(n, Nv.Book.code(ds), s) : Cd.Step}; Kp.run.split(1n+j, 1n+i, n, Nv.Book.code(ds), s, e))}

# j steps with no value for a frame, and then one more to t
def LastAt(+ds: List<&2, Bk.Def>, +n: Nat, +s: Cd.Step, -t: Cd.Step) -> Type:
  @+i: Nat -> @+j: Nat -> @+le: {Nat.add(j, 1n+i) == n : Nat} -> {Cd.State.run(i, Nv.Book.code(ds), t) == Cd.State.run(n, Nv.Book.code(ds), s) : Cd.Step} -> R(ds, n, s)

def reach.last(+n: Nat, +j: Nat, c: Kp.Cut<n, j>, +ds: List<&2, Bk.Def>, +s: Cd.Step, -t: Cd.Step, +L: Fms(), lf: Ls<ds, L>, h: {Ca.calm(j, Nv.Book.code(ds), s) == True{} : Bool}, f: {K.Step.after(Nv.Book.code(ds), Cd.State.run(j, Nv.Book.code(ds), s)) == Some{L} : Kf.MF()}, q: {Cd.State.run(1n+j, Nv.Book.code(ds), s) == t : Cd.Step}, far: LastAt(ds, n, s, t)) -> R(ds, n, s):
  match c:
    case Kp.Cut.le{+i, +e}:
      Reach.last{i, L, lf, calm.at(n, i, j, Nv.Book.code(ds), s, e, h), (%Equal.sym(Cd.Step, Cd.State.run(i, Nv.Book.code(ds), Cd.State.run(n, Nv.Book.code(ds), s)), Cd.State.run(j, Nv.Book.code(ds), s), Kp.run.split(n, i, j, Nv.Book.code(ds), s, e)) : {K.Step.after(Nv.Book.code(ds), _) == Some{L} : Kf.MF()}; f)}
    case Kp.Cut.gt{+i, +e}:
      far(i, j, e, (%q : {Cd.State.run(i, Nv.Book.code(ds), _) == Cd.State.run(n, Nv.Book.code(ds), s) : Cd.Step}; Kp.run.split(1n+j, i, n, Nv.Book.code(ds), s, (%K.add_succ(j, i) : {_ == n : Nat}; e))))

def reach(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, x: Nx<ds, s>) -> R(ds, n, s):
  match x:
    case Nx.goes{+w, ok, live, (+j, (h, q))}:
      reach.goes(n, j, Kp.cut(n, 1n+j), ds, s, w, ok, live, h, q)
    case Nx.last{+w, ok, _, +L, lf, (+j, (h, (f, q)))}:
      reach.last(n, j, Kp.cut(n, j), ds, s, den(ds, w), L, lf, h, f, q, +i => +d => le => e => Reach.far{i, d, w, ok, le, e})
    case Nx.stuck{+L, lf, (+j, (h, (f, q)))}:
      reach.last(n, j, Kp.cut(n, j), ds, s, Cd.Step.stuck{}, L, lf, h, f, q, +i => +d => le => e => Reach.stuck{(%F.run.stuck(i, Nv.Book.code(ds)) : {_ == Cd.State.run(n, Nv.Book.code(ds), s) : Cd.Step}; e)})
    case Nx.now{e}:
      %Equal.sym(Cd.Step, s, Cd.Step.stuck{}, e) : R(ds, n, _)
      Reach.stuck{Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), Cd.Step.stuck{}), Cd.Step.stuck{}, F.run.stuck(n, Nv.Book.code(ds)))}
    case Nx.done{+v, e}:
      %Equal.sym(Cd.Step, s, Cd.Step.done{v}, e) : R(ds, n, _)
      Reach.done{v, Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), Cd.Step.done{v}), Cd.Step.done{v}, K.run_done(n, Nv.Book.code(ds), v))}

def ret.next(+v: Cd.Val, g: Cd.Frame, -L: Fms()) -> {F.is_next(Cd.Step.ret(v, Con{g, L})) == True{} : Bool}:
  match g:
    case Cd.Frame{_, _}:
      {==}

def wrong.no(-X: Type, -s: Cd.Step, h: {F.is_next(s) == True{} : Bool}, e: {s == Cd.Step.wrong{} : Cd.Step}) -> X:
  K.ff(X, (%e : {F.is_next(_) == True{} : Bool}; h))

def dd.fine(+ds: List<&2, Bk.Def>, -f0: S.Fr, +g: Gh.G, -fs: List<&2, S.Fr>, h: Hd<ds, f0, fs>, e: {Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfr(Nv.Sigs.of(ds), f0, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  match h:
    case Hd.of{+g0, +L, _, q}:
      wrong.no(Empty, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), Con{g0, L}), ret.next(Gh.val(Nv.Sigs.of(ds), g), g0, L), (%q : {Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), _) == Cd.Step.wrong{} : Cd.Step}; e))

def wy.fine(w: Wy, +ds: List<&2, Bk.Def>, +ok: Ok(w, ds), +e: {den(ds, w) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  match w:
    case Wy.cf{+c}:
      G.good.never(ds, S.kst(ds, c, Nil{}), (c, (ok, {==})), 0n, e)
    case Wy.raw{+u, +es, +xs, +B}:
      wrong.no(Empty, den(ds, Wy.raw{u, es, xs, B}), {==}, e)
    case Wy.lit{+g, +E, +xs, +B}:
      wrong.no(Empty, den(ds, Wy.lit{g, E, xs, B}), {==}, e)
    case Wy.ret{+g, Con{+x, +xs}, +B}:
      wrong.no(Empty, den(ds, Wy.ret{g, Con{x, xs}, B}), ret.next(Gh.val(Nv.Sigs.of(ds), g), Ex.fr(Nv.Sigs.of(ds), x), Exs.fs(Nv.Sigs.of(ds), xs, B)), e)
    case Wy.ret{+g, Nil{}, Bs.live{+fs}}:
      (hf, (hw, (_, h))) = ok
      G.good.never(ds, S.kst(ds, S.Cf.ret{g, fs}, Nil{}), (S.Cf.ret{g, fs}, ((hf, (hw, h)), {==})), 0n, e)
    case Wy.ret{+g, Nil{}, Bs.dead{+f0, +fs}}:
      (_, (_, (_, (ho, hf)))) = ok
      dd.fine(ds, f0, g, fs, hd.of(f0, ds, fs, ho, hf), e)

# the frame f waits in the state u, and the machine goes i steps with no value for a frame
def keep.at(+i: Nat, +kd: List<&2, Cd.Def>, +u: Cd.Step, +c: Cd.Code, +e: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +q: {u == F.On(c, e, top, f, rest) : Cd.Step}, h: {Ca.calm(i, kd, u) == True{} : Bool}) -> Ca.Kept(kd, i, u, f, rest):
  Ca.keep.eq(kd, i, u, F.On(c, e, top, f, rest), f, rest, q, Ca.keep(i, kd, f, rest, c, e, top, (%q : {Ca.calm(i, kd, _) == True{} : Bool}; h)))

def on.in(-u: Cd.Step, +w: Wy, +ds: List<&2, Bk.Def>, +ok: Ok(w, ds), live: {Kp.is_stuck(den(ds, w)) == False{} : Bool}, +f: Cd.Frame, +rest: Fms(), +q: {u == den(ds, w) : Cd.Step}, k: Ca.Keep<u, f, rest>) -> Got(ds, f, rest):
  match k:
    case Ca.Keep.on{+c, +e, +top, p}:
      wy.in(w, ds, ok, top, f, rest, (%q : {K.Step.frames(_) == Some{List.append(&2, Cd.Frame, top, Con{f, rest})} : Kf.MF()}; Equal.cong(Cd.Step, Kf.MF(), z => K.Step.frames(z), u, F.On(c, e, top, f, rest), p)))
    case Ca.Keep.stuck{p}:
      Kp.stuck.no(Got(ds, f, rest), den(ds, w), (%q : {_ == Cd.Step.stuck{} : Cd.Step}; p), live)
    case Ca.Keep.wrong{p}:
      Empty.absurd(Got(ds, f, rest), wy.fine(w, ds, ok, (%q : {_ == Cd.Step.wrong{} : Cd.Step}; p)))

# the frames of a call have those of the state
def Aft(-L: Fms(), -top: Fms(), -f: Cd.Frame, -rest: Fms()) -> Data:
  Sigma<&2, &2, Fms(), t2 => {Some{L} == Some{List.append(&2, Cd.Frame, t2, Con{f, rest})} : Kf.MF()}>

def rest.aft(b: Bool, xs: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms()) -> Aft(Cd.Step.apply.rest(b, xs, List.append(&2, Cd.Frame, top, Con{f, rest})), top, f, rest):
  match xs:
    case Cd.Val.con{+x, +y}:
      (Con{Cd.Frame{Cd.Code.apply{b, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, Cd.Val.con{Cd.Val.con{x, y}, Cd.Val.nil{}}}, top}, {==})
    case Cd.Val.lab{_}:
      (top, {==})
    case Cd.Val.rfl{}:
      (top, {==})
    case Cd.Val.opq{}:
      (top, {==})
    case Cd.Val.tup{_, _, _}:
      (top, {==})
    case Cd.Val.fun{_, _, _}:
      (top, {==})
    case Cd.Val.exp{_, _}:
      (top, {==})
    case Cd.Val.pap{_, _, _}:
      (top, {==})
    case Cd.Val.nil{}:
      (top, {==})

def args.aft(b: Bool, xs: Maybe<&2, Cd.Val>, +top: Fms(), +f: Cd.Frame, +rest: Fms()) -> Aft(K.After.rest(b, xs, List.append(&2, Cd.Frame, top, Con{f, rest})), top, f, rest):
  match xs:
    case None{}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.con{_, +r}}}:
      rest.aft(b, r, top, f, rest)
    case Some{Cd.Val.lab{_}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.lab{_}}}:
      (top, {==})
    case Some{Cd.Val.rfl{}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.rfl{}, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.rfl{}}}:
      (top, {==})
    case Some{Cd.Val.opq{}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.opq{}, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.opq{}}}:
      (top, {==})
    case Some{Cd.Val.tup{_, _, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.tup{_, _, _}, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.tup{_, _, _}}}:
      (top, {==})
    case Some{Cd.Val.fun{_, _, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.fun{_, _, _}, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.fun{_, _, _}}}:
      (top, {==})
    case Some{Cd.Val.exp{_, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.exp{_, _}, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.exp{_, _}}}:
      (top, {==})
    case Some{Cd.Val.pap{_, _, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.pap{_, _, _}, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.pap{_, _, _}}}:
      (top, {==})
    case Some{Cd.Val.nil{}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.nil{}, _}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.nil{}}}:
      (top, {==})
    case Some{Cd.Val.con{Cd.Val.con{_, _}, _}}:
      (top, {==})

def after.of(c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms()) -> Aft(K.State.after(kd, Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})}), top, f, rest):
  match c:
    case Cd.Code.apply{+b, _, +p}:
      args.aft(b, Cd.Atom.val(kd, e, p), top, f, rest)
    case Cd.Code.ret{_}:
      (top, {==})
    case Cd.Code.lit{_}:
      (top, {==})
    case Cd.Code.eval{_}:
      (top, {==})
    case Cd.Code.app{_, _, _}:
      (top, {==})
    case Cd.Code.call{_, _}:
      (top, {==})
    case Cd.Code.jump{_}:
      (top, {==})
    case Cd.Code.push{_, _, _}:
      (top, {==})
    case Cd.Code.tup{_, _, _, _}:
      (top, {==})
    case Cd.Code.con{_, _, _}:
      (top, {==})
    case Cd.Code.clo{_, _, _, _}:
      (top, {==})
    case Cd.Code.exp{_, _, _}:
      (top, {==})
    case Cd.Code.pap{_, _, _, _}:
      (top, {==})
    case Cd.Code.open{_, _}:
      (top, {==})
    case Cd.Code.split{_, _, _}:
      (top, {==})
    case Cd.Code.unpair{_, _}:
      (top, {==})
    case Cd.Code.data{_, _}:
      (top, {==})
    case Cd.Code.mat{_, _, _, _}:
      (top, {==})
    case Cd.Code.case{_, _, _, _, _}:
      (top, {==})
    case Cd.Code.rfl{_, _}:
      (top, {==})
    case Cd.Code.min{_, _}:
      (top, {==})
    case Cd.Code.cut{_, _}:
      (top, {==})
    case Cd.Code.more{_, _, _}:
      (top, {==})
    case Cd.Code.stuck{}:
      (top, {==})

def last.on(-u: Cd.Step, +L: Fms(), +ds: List<&2, Bk.Def>, lf: Ls<ds, L>, +c: Cd.Code, +e: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +q: {K.Step.after(Nv.Book.code(ds), u) == Some{L} : Kf.MF()}, p: {u == F.On(c, e, top, f, rest) : Cd.Step},
  h: Aft(K.State.after(Nv.Book.code(ds), Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})}), top, f, rest)) -> Got(ds, f, rest):
  (+top2, +e2) = h
  ls.in(L, ds, top2, f, rest, lf, Kf.some.inj(L, List.append(&2, Cd.Frame, top2, Con{f, rest}), (%q : {_ == Some{List.append(&2, Cd.Frame, top2, Con{f, rest})} : Kf.MF()};
    Equal.trans(Kf.MF(), K.Step.after(Nv.Book.code(ds), u), K.Step.after(Nv.Book.code(ds), F.On(c, e, top, f, rest)), Some{List.append(&2, Cd.Frame, top2, Con{f, rest})}, Equal.cong(Cd.Step, Kf.MF(), z => K.Step.after(Nv.Book.code(ds), z), u, F.On(c, e, top, f, rest), p), e2))))

def last.in(-u: Cd.Step, +L: Fms(), +ds: List<&2, Bk.Def>, lf: Ls<ds, L>, +f: Cd.Frame, +rest: Fms(), +q: {K.Step.after(Nv.Book.code(ds), u) == Some{L} : Kf.MF()}, k: Ca.Keep<u, f, rest>) -> Got(ds, f, rest):
  match k:
    case Ca.Keep.on{+c, +e, +top, p}:
      last.on(u, L, ds, lf, c, e, top, f, rest, q, p, after.of(c, Nv.Book.code(ds), e, top, f, rest))
    case Ca.Keep.stuck{p}:
      K.halt.no(Got(ds, f, rest), L, (%p : {K.Step.after(Nv.Book.code(ds), _) == Some{L} : Kf.MF()}; q))
    case Ca.Keep.wrong{p}:
      K.halt.no(Got(ds, f, rest), L, (%p : {K.Step.after(Nv.Book.code(ds), _) == Some{L} : Kf.MF()}; q))

def Walk(-g: Nat, +ds: List<&2, Bk.Def>, -f: Cd.Frame, -rest: Fms()) -> Type:
  @+m: Nat -> @+w: Wy -> @ok: Ok(w, ds) -> @le: {Nat.is_le(1n+m, g) == True{} : Bool} -> @+c: Cd.Code -> @+e: Cd.Val -> @+top: Fms() -> @q: {Cd.State.run(m, Nv.Book.code(ds), den(ds, w)) == F.On(c, e, top, f, rest) : Cd.Step} -> Got(ds, f, rest)

def way.at(+g: Nat, +n: Nat, le: {Nat.is_le(n, g) == True{} : Bool}, +ds: List<&2, Bk.Def>, +u: Cd.Step, +c: Cd.Code, +e: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms(), r: Reach<ds, n, u>, +q: {u == F.On(c, e, top, f, rest) : Cd.Step}, ih: Walk(g, ds, f, rest)) -> Got(ds, f, rest):
  match r:
    case Reach.far{+m, +d, +w, ok, l, p}:
      ih(m, w, ok, Kp.le.rest(d, 1n+m, g, (%Equal.sym(Nat, Nat.add(d, 1n+m), n, l) : {Nat.is_le(_, g) == True{} : Bool}; le)), c, e, top, Equal.trans(Cd.Step, Cd.State.run(m, Nv.Book.code(ds), den(ds, w)), u, F.On(c, e, top, f, rest), p, q))
    case Reach.on{+i, +w, ok, live, h, p}:
      on.in(Cd.State.run(i, Nv.Book.code(ds), u), w, ds, ok, live, f, rest, p, keep.at(i, Nv.Book.code(ds), u, c, e, top, f, rest, q, h))
    case Reach.last{+i, +L, lf, h, p}:
      last.in(Cd.State.run(i, Nv.Book.code(ds), u), L, ds, lf, f, rest, p, keep.at(i, Nv.Book.code(ds), u, c, e, top, f, rest, q, h))
    case Reach.stuck{p}:
      K.ff(Got(ds, f, rest), Equal.cong(Cd.Step, Bool, z => F.is_next(z), Cd.Step.stuck{}, F.On(c, e, top, f, rest), Equal.trans(Cd.Step, Cd.Step.stuck{}, u, F.On(c, e, top, f, rest), p, q)))
    case Reach.done{+v, p}:
      K.ff(Got(ds, f, rest), Equal.cong(Cd.Step, Bool, z => F.is_next(z), Cd.Step.done{v}, F.On(c, e, top, f, rest), Equal.trans(Cd.Step, Cd.Step.done{v}, u, F.On(c, e, top, f, rest), p, q)))

def way.go(g: Nat, +n: Nat, +le: {Nat.is_le(n, g) == True{} : Bool}, +ds: List<&2, Bk.Def>, +s: Cd.Step, x: Nx<ds, s>, +c: Cd.Code, +e: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms(), q: {Cd.State.run(n, Nv.Book.code(ds), s) == F.On(c, e, top, f, rest) : Cd.Step}) -> Got(ds, f, rest):
  match g:
    case 0n:
      way.at(0n, n, le, ds, Cd.State.run(n, Nv.Book.code(ds), s), c, e, top, f, rest, reach(n, ds, s, x), q, +m => +w => ok => l => +c2 => +e2 => +t2 => q2 => Kp.le.zero(Got(ds, f, rest), m, l))
    case 1n+(+h):
      way.at(1n+h, n, le, ds, Cd.State.run(n, Nv.Book.code(ds), s), c, e, top, f, rest, reach(n, ds, s, x), q, +m => +w => ok => l => +c2 => +e2 => +t2 => q2 => way.go(h, m, l, ds, den(ds, w), wy.nx(w, ds, ok), c2, e2, t2, f, rest, q2))

# FACT: after n steps the frame f waits over rest
def way(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, x: Nx<ds, s>, +c: Cd.Code, +e: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms(), q: {Cd.State.run(n, Nv.Book.code(ds), s) == F.On(c, e, top, f, rest) : Cd.Step}) -> Got(ds, f, rest):
  way.go(n, n, Kp.le.refl(n), ds, s, x, c, e, top, f, rest, q)

# Never wrong
# -----------

def Fine(-g: Nat, +ds: List<&2, Bk.Def>) -> Type:
  @+m: Nat -> @+w: Wy -> @ok: Ok(w, ds) -> @le: {Nat.is_le(1n+m, g) == True{} : Bool} -> @q: {Cd.State.run(m, Nv.Book.code(ds), den(ds, w)) == Cd.Step.wrong{} : Cd.Step} -> Empty

def dn(s: Cd.Step) -> Kf.MF():
  match s:
    case Cd.Step.done{_}:
      Some{Nil{}}
    case _:
      None{}

def fine.at(+g: Nat, +n: Nat, le: {Nat.is_le(n, g) == True{} : Bool}, +ds: List<&2, Bk.Def>, +u: Cd.Step, r: Reach<ds, n, u>, +q: {u == Cd.Step.wrong{} : Cd.Step}, ih: Fine(g, ds)) -> Empty:
  match r:
    case Reach.far{+m, +d, +w, ok, l, p}:
      ih(m, w, ok, Kp.le.rest(d, 1n+m, g, (%Equal.sym(Nat, Nat.add(d, 1n+m), n, l) : {Nat.is_le(_, g) == True{} : Bool}; le)), Equal.trans(Cd.Step, Cd.State.run(m, Nv.Book.code(ds), den(ds, w)), u, Cd.Step.wrong{}, p, q))
    case Reach.on{+i, +w, ok, _, _, p}:
      wy.fine(w, ds, ok, Equal.trans(Cd.Step, den(ds, w), Cd.State.run(i, Nv.Book.code(ds), u), Cd.Step.wrong{}, Equal.sym(Cd.Step, Cd.State.run(i, Nv.Book.code(ds), u), den(ds, w), p),
        (%Equal.sym(Cd.Step, u, Cd.Step.wrong{}, q) : {Cd.State.run(i, Nv.Book.code(ds), _) == Cd.Step.wrong{} : Cd.Step}; F.run.wrong(i, Nv.Book.code(ds)))))
    case Reach.last{+i, +L, _, _, p}:
      K.halt.no(Empty, L, (%F.run.wrong(i, Nv.Book.code(ds)) : {K.Step.after(Nv.Book.code(ds), _) == Some{L} : Kf.MF()}; (%q : {K.Step.after(Nv.Book.code(ds), Cd.State.run(i, Nv.Book.code(ds), _)) == Some{L} : Kf.MF()}; p)))
    case Reach.stuck{p}:
      K.ff(Empty, Equal.cong(Cd.Step, Bool, z => Bool.not(Kp.is_stuck(z)), Cd.Step.stuck{}, Cd.Step.wrong{}, Equal.trans(Cd.Step, Cd.Step.stuck{}, u, Cd.Step.wrong{}, p, q)))
    case Reach.done{+v, p}:
      K.halt.no(Empty, Nil{}, Equal.trans(Kf.MF(), None{}, dn(Cd.Step.wrong{}), Some{Nil{}}, {==}, Equal.sym(Kf.MF(), Some{Nil{}}, dn(Cd.Step.wrong{}), Equal.cong(Cd.Step, Kf.MF(), z => dn(z), Cd.Step.done{v}, Cd.Step.wrong{}, Equal.trans(Cd.Step, Cd.Step.done{v}, u, Cd.Step.wrong{}, p, q)))))

def never.go(g: Nat, +n: Nat, +le: {Nat.is_le(n, g) == True{} : Bool}, +ds: List<&2, Bk.Def>, +s: Cd.Step, x: Nx<ds, s>, q: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  match g:
    case 0n:
      fine.at(0n, n, le, ds, Cd.State.run(n, Nv.Book.code(ds), s), reach(n, ds, s, x), q, +m => +w => ok => l => q2 => Kp.le.zero(Empty, m, l))
    case 1n+(+h):
      fine.at(1n+h, n, le, ds, Cd.State.run(n, Nv.Book.code(ds), s), reach(n, ds, s, x), q, +m => +w => ok => l => q2 => never.go(h, m, l, ds, den(ds, w), wy.nx(w, ds, ok), q2))

# FACT
def never(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, x: Nx<ds, s>, q: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  never.go(n, n, Kp.le.refl(n), ds, s, x, q)
