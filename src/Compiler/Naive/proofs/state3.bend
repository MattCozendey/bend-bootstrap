# Naive: the states and the runs of Eval
# =======================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./weight.bend as Wt
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./sigs.bend as Sg
import ./state.bend as S
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./state2.bend as S2

# Contexts
# --------

def lv.a(q: Bk.Quan, +a: Gh.G, +ds: List<&2, Bk.Def>, h: {Bool.or(Cd.Quan.is_dead(q), Gh.full(a)) == True{} : Bool}, hw: Gh.wf(a, ds)) -> Cx.Lv(q, ds, Gh.tm(a)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      G2.vl.full(a, ds, hw, h)
    case Bk.Quan.Q2{}:
      G2.vl.full(a, ds, hw, h)

def ref.vl(+k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Bk.Def>, h: S.DefOk(ds, k, v)) -> E.Vl(ds, Bk.Term.Ref{k}):
  G2.vl.full(Gh.G.ref{k, v}, ds, h, {==})

def c.ok(f: S.Fr, +cs: List<&2, Cx.C>, +ds: List<&2, Bk.Def>, +b: Bool, h: S.FrOk(f, ds), a: {S.alf(f, b) == True{} : Bool}, hc: @e: {b == True{} : Bool} -> Cx.CsOk(cs, ds)) -> Cx.CsOk(S.cxf(f, cs), ds):
  match f:
    case S.Fr.arg{_, _, _}:
      ({==}, hc(a))
    case S.Fr.fun{+q, +f0}:
      (hq, hf, hw) = h
      ((Pd.live.of(q, hq), G2.vl.full(f0, ds, hw, hf)), hc(a))
    case S.Fr.fun0{+q, +k, +v}:
      (hq, hd) = h
      ((Pd.live.of(q, hq), ref.vl(k, v, ds, hd)), hc(a))
    case S.Fr.app{_, _, _, _}:
      ({==}, hc(a))
    case S.Fr.sl{+k, +v, +R, +q, _, _}:
      (hq, hd, hr, _, _) = h
      +a0 = a
      ((Pd.live.of(q, hq), S2.rt.val(ds, k, v, R, hd, hr, K.and.r(b, S.isw(v, R), a0))), ({==}, hc(K.and.l(b, S.isw(v, R), a0))))
    case S.Fr.let{+q, _, _}:
      (hq, _) = h
      (Pd.live.of(q, hq), hc(a))
    case S.Fr.tupb{+q, _, _}:
      (hq, _) = h
      (Pd.live.of(q, hq), hc(a))
    case S.Fr.tupa{+q, +a0}:
      (hq, hw) = h
      (lv.a(q, a0, ds, hq, hw), hc(a))
    case S.Fr.rawb{+q, _}:
      (hq, _) = h
      (Pd.live.of(q, hq), hc(a))
    case S.Fr.rwt{_, _, _}:
      ({==}, hc(a))
    case S.Fr.minb{_, _}:
      ({==}, hc(a))
    case S.Fr.mina{+a0}:
      (hf, hw) = h
      (G2.vl.full(a0, ds, hw, hf), hc(a))
    case S.Fr.start{_}:
      ({==}, hc(a))

# the frames of a state that Eval gets to are contexts of Eval
def cs.ok(fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, h: S.FsOk(fs, ds), a: {S.al(fs) == True{} : Bool}) -> Cx.CsOk(S.cx(fs), ds):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (hf, hr) = h
      c.ok(f, S.cx(rest), ds, S.al(rest), hf, a, e => cs.ok(rest, ds, hr, e))

# Moves
# -----

def rv.lift.go(b: Bool, +ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, p: Cx.Pg<ds, t, w, u, x>, e: {S.al(fs) == b : Bool}) ->
  S.Rv(b, b, ds, Cx.plugs(S.cx(fs), t), w, Cx.plugs(S.cx(fs), u), x):
  match b:
    case True{}:
      Cx.pg.lift(ds, S.cx(fs), t, w, u, x, cs.ok(fs, ds, h, e), p)
    case False{}:
      {==}

# a move of the part that runs
def rv.lift(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, p: Cx.Pg<ds, t, w, u, x>) ->
  S.Rv(S.al(fs), S.al(fs), ds, Cx.plugs(S.cx(fs), t), w, Cx.plugs(S.cx(fs), u), x):
  rv.lift.go(S.al(fs), ds, fs, h, t, w, u, x, p, {==})

def stk.plugs(+cs: List<&2, Cx.C>, +ds: List<&2, Bk.Def>, +t: Bk.Term, +hc: Cx.CsOk(cs, ds), h: Ev.Stk(ds, t)) -> Ev.Stk(ds, Cx.plugs(cs, t)):
  (+j, +u, e, n) = h
  (j, Cx.plugs(cs, u), Cx.lift(j, ds, cs, Some{t}, u, hc, e), Cx.plugs.no(cs, ds, u, hc, n))

def st.lift.go(b: Bool, +ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +t: Bk.Term, n: Ev.Stk(ds, t), e: {S.al(fs) == b : Bool}) -> Gh.Imp(b, Ev.Stk(ds, Cx.plugs(S.cx(fs), t))):
  match b:
    case True{}:
      stk.plugs(S.cx(fs), ds, t, cs.ok(fs, ds, h, e), n)
    case False{}:
      {==}

# the part that runs is stuck
def st.lift(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +t: Bk.Term, n: Ev.Stk(ds, t)) -> Gh.Imp(S.al(fs), Ev.Stk(ds, Cx.plugs(S.cx(fs), t))):
  st.lift.go(S.al(fs), ds, fs, h, t, n, {==})

def no.stk(-ds: List<&2, Bk.Def>, +t: Bk.Term, h: E.No(ds, t)) -> Ev.Stk(ds, t):
  (0n, t, {==}, h)

# Calls that Eval may not get to
# ------------------------------

def sl.no(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), e: {S.al(fs) == True{} : Bool}, +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds),
  hf: S.Few(S.rln(R), v), +xs: List<&2, El.Arg>, hn: {S.isw(v, R) == False{} : Bool}) -> Ev.Stk(ds, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k)))):
  stk.plugs(S.cx(fs), ds, El.Term.spine(xs, Gh.rt(Gh.xa(R), k)), cs.ok(fs, ds, h, e), no.stk(ds, El.Term.spine(xs, Gh.rt(Gh.xa(R), k)), Cx.args.no(xs, ds, Gh.rt(Gh.xa(R), k), S2.rt.no(R, ds, k, v, hd, hr, hf, hn))))

def rv.push.go(a: Bool, b: Bool, +ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds),
  hf: S.Few(S.rln(R), v), +xs: List<&2, El.Arg>, -w: Nat, -x: Nat, d: Nat, g: {w == 1n+Nat.add(d, x) : Nat}, ea: {S.al(fs) == a : Bool}, eb: {S.isw(v, R) == b : Bool}) ->
  S.Rv(a, a && b, ds, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), w, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), x):
  match a b:
    case True{} True{}:
      Cx.Pg.same{{==}, d, g}
    case True{} False{}:
      sl.no(ds, fs, h, ea, k, v, R, hd, hr, hf, xs, eb)
    case False{} _:
      {==}

# the call has the arguments R, and its next one starts to run
def rv.push(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds),
  hf: S.Few(S.rln(R), v), +xs: List<&2, El.Arg>, -w: Nat, -x: Nat, d: Nat, g: {w == 1n+Nat.add(d, x) : Nat}) ->
  S.Rv(S.al(fs), S.al(fs) && S.isw(v, R), ds, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), w, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), x):
  rv.push.go(S.al(fs), S.isw(v, R), ds, fs, h, k, v, R, hd, hr, hf, xs, w, x, d, g, {==}, {==})

def rv.pop.go(a: Bool, b: Bool, +ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds),
  hf: S.Few(S.rln(R), v), +xs: List<&2, El.Arg>, -w: Nat, -x: Nat, d: Nat, g: {w == 1n+Nat.add(d, x) : Nat}, ea: {S.al(fs) == a : Bool}, eb: {S.isw(v, R) == b : Bool}) ->
  S.Rv(a && b, a, ds, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), w, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), x):
  match a b:
    case True{} True{}:
      Cx.Pg.same{{==}, d, g}
    case True{} False{}:
      sl.no(ds, fs, h, ea, k, v, R, hd, hr, hf, xs, eb)
    case False{} _:
      {==}

# the argument after R has its value
def rv.pop(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds),
  hf: S.Few(S.rln(R), v), +xs: List<&2, El.Arg>, -w: Nat, -x: Nat, d: Nat, g: {w == 1n+Nat.add(d, x) : Nat}) ->
  S.Rv(S.al(fs) && S.isw(v, R), S.al(fs), ds, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), w, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), x):
  rv.pop.go(S.al(fs), S.isw(v, R), ds, fs, h, k, v, R, hd, hr, hf, xs, w, x, d, g, {==}, {==})

# Raw values
# ----------

def raw.kst(g: Gh.G, +ds: List<&2, Bk.Def>, -fs: List<&2, S.Fr>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.mkraw(g, fs), kf) : Cd.Step}:
  match g:
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}

def raw.tms(g: Gh.G, -fs: List<&2, S.Fr>) -> {Cx.plugs(S.cx(fs), Gh.tm(g)) == S.tms(S.mkraw(g, fs)) : Bk.Term}:
  match g:
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}

def raw.als(g: Gh.G, -fs: List<&2, S.Fr>) -> {S.al(fs) == S.als(S.mkraw(g, fs)) : Bool}:
  match g:
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}

def raw.mw(g: Gh.G, +fs: List<&2, S.Fr>) -> {Nat.add(Wt.gw(g), S.fw(fs)) == S.mw(S.mkraw(g, fs)) : Nat}:
  match g:
    case Gh.G.thk{+u, +es}:
      Wt.uw.zero(S.fw(fs), u, Wt.gws(es))
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}

def raw.ok(+g: Gh.G, -fs: List<&2, S.Fr>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds), hf: S.FsOk(fs, ds)) -> S.Ok(S.mkraw(g, fs), ds):
  match g:
    case Gh.G.thk{_, _}:
      (_, hs) = h
      (hs, hf)
    case Gh.G.tup{_, _, _}:
      (ha, hb) = h
      (ha, hb, hf)
    case Gh.G.bad{_}:
      hf
    case Gh.G.lab{_}:
      ({==}, h, hf)
    case Gh.G.rfl{}:
      ({==}, h, hf)
    case Gh.G.opq{_}:
      ({==}, h, hf)
    case Gh.G.ref{_, _}:
      ({==}, h, hf)
    case Gh.G.fun{_, _}:
      ({==}, h, hf)
    case Gh.G.par{_, _, _, _, _}:
      ({==}, h, hf)
    case Gh.G.nil{}:
      ({==}, h, hf)
    case Gh.G.con{_, _, _}:
      ({==}, h, hf)
    case Gh.G.arg{_, _, _}:
      ({==}, h, hf)

# the state s runs the raw value g next
# a raw value runs: that is no call
def raw.lands(g: Gh.G, -fs: List<&2, S.Fr>, -ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cd.Step) -> S.Lands(S.mkraw(g, fs), ds, kf, s):
  match g:
    case Gh.G.opq{_}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}

def go.raw(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +g: Gh.G, +fs: List<&2, S.Fr>, nf: {S.isfin(s) == False{} : Bool}, hg: Gh.wf(g, ds), hf: S.FsOk(fs, ds), +w: Nat, b: Pk.Hw(w, S.Bo(S.tms(s), kf)), k: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), w),
  r: S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), Gh.tm(g)), Nat.add(Wt.gw(g), S.fw(fs))), m: S.Mid<ds, kf, S.kst(ds, s, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))>) -> S.Res<ds, kf, s>:
  S.Res.go{S.mkraw(g, fs), nf, raw.ok(g, fs, ds, hg, hf), w, Bd.bl(w, ds, s, S.mkraw(g, fs), kf, b), K.ke.eq(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kst(ds, S.mkraw(g, fs), kf), w, raw.kst(g, ds, fs, kf), k),
    (%raw.als(g, fs) : S.Rv(S.als(s), _, ds, S.tms(s), S.mw(s), S.tms(S.mkraw(g, fs)), S.mw(S.mkraw(g, fs)));
      (%raw.tms(g, fs) : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), _, S.mw(S.mkraw(g, fs)));
        (%raw.mw(g, fs) : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), Gh.tm(g)), _); r
          : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), Gh.tm(g)), S.mw(S.mkraw(g, fs))))
        : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), S.tms(S.mkraw(g, fs)), S.mw(S.mkraw(g, fs))))
      : S.Rv(S.als(s), S.als(S.mkraw(g, fs)), ds, S.tms(s), S.mw(s), S.tms(S.mkraw(g, fs)), S.mw(S.mkraw(g, fs)))), raw.lands(g, fs, ds, kf, S.kst(ds, s, kf)),
    (%raw.kst(g, ds, fs, kf) : S.Mid<ds, kf, S.kst(ds, s, kf), _>; m)}

# the state s goes to s2
def go.x(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +s2: S.Cf, nf: {S.isfin(s) == False{} : Bool}, ok: S.Ok(s2, ds), k: Pk.KB(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf), S.Bo(S.tms(s), kf)),
  r: S.Rv(S.als(s), S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)), l: S.Lands(s2, ds, kf, S.kst(ds, s, kf)), m: S.Mid<ds, kf, S.kst(ds, s, kf), S.kst(ds, s2, kf)>) -> S.Res<ds, kf, s>:
  (+w, k1, b) = k
  S.Res.go{s2, nf, ok, w, Bd.bl(w, ds, s, s2, kf, b), k1, r, l, m}

# States that go on
# -----------------

# the step t is no end, but maybe a stuck one
def nx(t: Cd.Step) -> Bool:
  match t:
    case Cd.Step.next{_}:
      True{}
    case Cd.Step.stuck{}:
      True{}
    case _:
      False{}

def nx.ret(-v: Cd.Val, f: Cd.Frame, -kf: List<&2, Cd.Frame>) -> {nx(Cd.Step.ret(v, Con{f, kf})) == True{} : Bool}:
  match f:
    case Cd.Frame{_, _}:
      {==}

def nx.if(b: Bool, -s: Cd.State) -> {nx(Cd.Step.if(b, s)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a call of a function that is there
def nx.pap(b: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -vs: Cd.Val, -d: Bool, -x: Cd.Val, -kf: List<&2, Cd.Frame>, h: S.DefOk(ds, k, v)) -> {nx(Cd.Step.app.pap(b, Nv.Book.code(ds), k, vs, d, x, kf)) == True{} : Bool}:
  match b:
    case True{}:
      (hb, ht) = h
      %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)}}, Sg.find.fun(ds, k, v, hb, ht)) : {nx(Cd.Step.call(_, Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf)) == True{} : Bool}
      {==}
    case False{}:
      {==}

def nx.call(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, h: S.DefOk(ds, k, v)) -> {nx(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, kf)) == True{} : Bool}:
  (hb, ht) = h
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)}}, Sg.find.fun(ds, k, v, hb, ht)) : {nx(Cd.Step.call(_, vs, kf)) == True{} : Bool}
  {==}

def nx.app(f: Gh.G, +ds: List<&2, Bk.Def>, +d: Bool, -x: Cd.Val, -kf: List<&2, Cd.Frame>, h: Gh.wf(f, ds)) -> {nx(Cd.Step.app(Nv.Book.code(ds), d, Gh.val(Nv.Sigs.of(ds), f), x, kf)) == True{} : Bool}:
  match f:
    case Gh.G.fun{+u, +es}:
      nx.if(Cd.Bool.is_eq(d, Nv.Term.is_dead_fun(u)), Cd.State{Nv.Fun.code(Nv.Term.is_dead_fun(u), Nv.Out.code(Pd.OU(Nv.Sigs.of(ds), u, es, None{}, L.arg0()))), Cd.Val.snoc(P.en1(P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), u, es, None{}, L.arg0())), Gh.val(Nv.Sigs.of(ds), es))), x), kf})
    case Gh.G.ref{+k, +v}:
      nx.pap(Cd.Bool.is_eq(d, Nv.Term.is_dead_fun(v)), ds, k, v, Cd.Val.nil{}, d, x, kf, h)
    case Gh.G.par{+k, +v, +xs, +u, _}:
      (hd, _, _, _) = h
      nx.pap(Cd.Bool.is_eq(d, Nv.Term.is_dead_fun(u)), ds, k, v, Gh.vl(Nv.Sigs.of(ds), xs), d, x, kf, hd)
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{+q, +a, +b}:
      nx.if(Cd.Bool.is_eq(d, False{}), Cd.State{Cd.Code.stuck{}, Cd.Val.snoc(Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, b}), x), kf})

def nx.tup(d: Bool, -q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, -kf: List<&2, Cd.Frame>) -> {nx(Cd.Step.eval.tup(d, q, a, b, kf)) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def nx.fr(f: S.Fr, +sg: Nm.Trie<Nv.Sig>, -v: Cd.Val, +kf: List<&2, Cd.Frame>) -> {nx(Cd.Step.ret(v, S.kfr(sg, f, kf))) == True{} : Bool}:
  match f:
    case S.Fr.sl{+k, _, +R, +q, +rest, +es}:
      nx.ret(v, S.kf.slot(R, sg), S.spf(sg, rest, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, kf))
    case S.Fr.arg{_, _, _}:
      {==}
    case S.Fr.fun{_, _}:
      {==}
    case S.Fr.fun0{_, _, _}:
      {==}
    case S.Fr.app{_, _, _, _}:
      {==}
    case S.Fr.let{_, _, _}:
      {==}
    case S.Fr.tupb{_, _, _}:
      {==}
    case S.Fr.tupa{_, _}:
      {==}
    case S.Fr.rawb{_, _}:
      {==}
    case S.Fr.rwt{_, _, _}:
      {==}
    case S.Fr.minb{_, _}:
      {==}
    case S.Fr.mina{_}:
      {==}
    case S.Fr.start{_}:
      {==}

# only a value with no frame ends the run, and no state is wrong
def kst.nx(s: S.Cf, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, ok: S.Ok(s, ds), h: {S.isfin(s) == False{} : Bool}) -> {nx(S.kst(ds, s, kf)) == True{} : Bool}:
  match s:
    case S.Cf.ev{_, _, _}:
      {==}
    case S.Cf.sa{_, _, _, _, _, _}:
      {==}
    case S.Cf.sp{_, _, _, _, _, Nil{}, _, _}:
      {==}
    case S.Cf.sp{_, _, _, _, _, Con{S.SI{_, _}, _}, _, _}:
      {==}
    case S.Cf.ret{+g, Nil{}}:
      K.ft({nx(S.kst(ds, S.Cf.ret{g, Nil{}}, kf)) == True{} : Bool}, h)
    case S.Cf.ret{+g, Con{+f, +fs}}:
      nx.fr(f, Nv.Sigs.of(ds), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))
    case S.Cf.tp{+q, +a, +b, +fs}:
      nx.tup(Cd.Quan.is_dead(q), q, Gh.val(Nv.Sigs.of(ds), a), Gh.val(Nv.Sigs.of(ds), b), S.kfs(Nv.Sigs.of(ds), fs, kf))
    case S.Cf.bd{_, _}:
      {==}
    case S.Cf.cal{+f, +q, +x, +fs}:
      (_, hw, _, _, _) = ok
      nx.app(f, ds, Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf), hw)
    case S.Cf.dc{+k, +v, +q, +a, +R, +fs}:
      (hd, _, _, _) = ok
      nx.call(ds, k, v, Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), S.kfs(Nv.Sigs.of(ds), fs, kf), hd)
