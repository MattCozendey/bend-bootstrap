# Naive: the states and the runs of Eval
# =======================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/shared.bend as Sd
import ../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

# Contexts
# --------

def lv.a(q: Bk.Quan, +a: Gh.G, +ds: List<&2, Bk.Def>, h: Ki.Yes(Gh.or.full(q, a)), hw: Gh.wf(a, ds)) -> Cx.Lv(q, ds, Gh.tm(a)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      G2.vl.full(a, ds, hw, h)
    case Bk.Quan.Q2{}:
      G2.vl.full(a, ds, hw, h)

def ref.vl(+k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Bk.Def>, h: S.DefOk(ds, k, v)) -> E.Vl(ds, Bk.Term.Ref{k}):
  G2.vl.full(Gh.G.ref{k, v}, ds, h, {==})

def c.ok(f: S.Fr, +cs: List<&2, Cx.C>, +ds: List<&2, Bk.Def>, +b: Bool, h: S.FrOk(f, ds), a: Ki.Yes(S.alf(f, b)), hc: @e: Ki.Yes(b) -> Cx.CsOk(cs, ds)) -> Cx.CsOk(S.cxf(f, cs), ds):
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
      ((Pd.live.of(q, hq), S2.rt.val(ds, k, v, R, hd, hr, Ki.and.r(b, S.isw(v, R), a0))), ({==}, hc(Ki.and.l(b, S.isw(v, R), a0))))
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
def cs.ok(fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, h: S.FsOk(fs, ds), a: Ki.Yes(S.al(fs))) -> Cx.CsOk(S.cx(fs), ds):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (hf, hr) = h
      c.ok(f, S.cx(rest), ds, S.al(rest), hf, a, e => cs.ok(rest, ds, hr, e))

# a move of the part that runs
def rv.lift(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, p: Cx.Pg<ds, t, w, u, x>) ->
  S.Rv(S.al(fs), S.al(fs), ds, Cx.plugs(S.cx(fs), t), w, Cx.plugs(S.cx(fs), u), x):
  By.bool.of(S.al(fs), b => S.Rv(b, b, ds, Cx.plugs(S.cx(fs), t), w, Cx.plugs(S.cx(fs), u), x), e => Cx.pg.lift(ds, S.cx(fs), t, w, u, x, cs.ok(fs, ds, h, e), p), e => {==})

def stk.plugs(+cs: List<&2, Cx.C>, +ds: List<&2, Bk.Def>, +t: Bk.Term, +hc: Cx.CsOk(cs, ds), h: Ev.Stk(ds, t)) -> Ev.Stk(ds, Cx.plugs(cs, t)):
  (+j, +u, e, n) = h
  (j, Cx.plugs(cs, u), Cx.lift(j, ds, cs, Some{t}, u, hc, e), Cx.plugs.no(cs, ds, u, hc, n))

# the part that runs is stuck
def st.lift(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +t: Bk.Term, n: Ev.Stk(ds, t)) -> Gh.Imp(S.al(fs), Ev.Stk(ds, Cx.plugs(S.cx(fs), t))):
  By.bool.of(S.al(fs), b => Gh.Imp(b, Ev.Stk(ds, Cx.plugs(S.cx(fs), t))), e => stk.plugs(S.cx(fs), ds, t, cs.ok(fs, ds, h, e), n), e => {==})

def no.stk(-ds: List<&2, Bk.Def>, +t: Bk.Term, h: E.No(ds, t)) -> Ev.Stk(ds, t):
  (0n, t, {==}, h)

# Calls that Eval may not get to
# ------------------------------

def sl.no(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), e: Ki.Yes(S.al(fs)), +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds),
  hf: S.Few(S.rln(R), v), +xs: List<&2, El.Arg>, hn: Ki.No(S.isw(v, R))) -> Ev.Stk(ds, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k)))):
  stk.plugs(S.cx(fs), ds, El.Term.spine(xs, Gh.rt(Gh.xa(R), k)), cs.ok(fs, ds, h, e), no.stk(ds, El.Term.spine(xs, Gh.rt(Gh.xa(R), k)), Cx.args.no(xs, ds, Gh.rt(Gh.xa(R), k), S2.rt.no(R, ds, k, v, hd, hr, hf, hn))))

# the call has the arguments R, and its next one starts to run
def rv.push(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds),
  hf: S.Few(S.rln(R), v), +xs: List<&2, El.Arg>, -w: Nat, -x: Nat, d: Nat, g: {w == 1n+Nat.add(d, x) : Nat}) ->
  S.Rv(S.al(fs), S.al(fs) && S.isw(v, R), ds, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), w, Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k))), x):
  -t1 = Cx.plugs(S.cx(fs), El.Term.spine(xs, Gh.rt(Gh.xa(R), k)))
  By.bool.of(S.al(fs), a => S.Rv(a, a && S.isw(v, R), ds, t1, w, t1, x), ea => By.bool.of(S.isw(v, R), b => S.Rv(True{}, True{} && b, ds, t1, w, t1, x), eb => Cx.Pg.same{{==}, d, g}, eb => sl.no(ds, fs, h, ea, k, v, R, hd, hr, hf, xs, eb)), ea => By.bool.of(S.isw(v, R), b => S.Rv(False{}, False{} && b, ds, t1, w, t1, x), eb => {==}, eb => {==}))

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
def go.raw(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +g: Gh.G, +fs: List<&2, S.Fr>, nf: Ki.No(S.isfin(s)), hg: Gh.wf(g, ds), hf: S.FsOk(fs, ds), +w: Nat, b: Pk.Hw(w, S.Bo(S.tms(s), kf)), k: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), w),
  r: S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), Gh.tm(g)), Nat.add(Wt.gw(g), S.fw(fs)))) -> S.Res<ds, kf, s>:
  +t1 = S.mkraw(g, fs)
  S.Res.go{t1, nf, raw.ok(g, fs, ds, hg, hf), w, Bd.bl(w, ds, s, t1, kf, b), K.ke.eq(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kst(ds, t1, kf), w, {\{Gh.G.lab: _ => {==}; \{Gh.G.rfl: {==}; \{Gh.G.opq: _ => {==}; \{Gh.G.tup: _ => _ => _ => {==}; \{Gh.G.bad: _ => {==}; \{Gh.G.ref: _ => _ => {==}; \{Gh.G.fun: _ => _ => {==}; \{Gh.G.par: _ => _ => _ => _ => _ => {==}; \{Gh.G.thk: _ => _ => {==}; \{Gh.G.nil: {==}; \{Gh.G.con: _ => _ => _ => {==}; \{Gh.G.arg: _ => _ => _ => {==}; \{}}}}}}}}}}}}} : @g2: Gh.G -> {Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g2), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.mkraw(g2, fs), kf) : Cd.Step}}(g), k),
    (%{\{Gh.G.lab: _ => {==}; \{Gh.G.rfl: {==}; \{Gh.G.opq: _ => {==}; \{Gh.G.tup: _ => _ => _ => {==}; \{Gh.G.bad: _ => {==}; \{Gh.G.ref: _ => _ => {==}; \{Gh.G.fun: _ => _ => {==}; \{Gh.G.par: _ => _ => _ => _ => _ => {==}; \{Gh.G.thk: _ => _ => {==}; \{Gh.G.nil: {==}; \{Gh.G.con: _ => _ => _ => {==}; \{Gh.G.arg: _ => _ => _ => {==}; \{}}}}}}}}}}}}} : @g4: Gh.G -> {S.al(fs) == S.als(S.mkraw(g4, fs)) : Bool}}(g) : S.Rv(S.als(s), _, ds, S.tms(s), S.mw(s), S.tms(t1), S.mw(t1));
      (%{\{Gh.G.lab: _ => {==}; \{Gh.G.rfl: {==}; \{Gh.G.opq: _ => {==}; \{Gh.G.tup: _ => _ => _ => {==}; \{Gh.G.bad: _ => {==}; \{Gh.G.ref: _ => _ => {==}; \{Gh.G.fun: _ => _ => {==}; \{Gh.G.par: _ => _ => _ => _ => _ => {==}; \{Gh.G.thk: _ => _ => {==}; \{Gh.G.nil: {==}; \{Gh.G.con: _ => _ => _ => {==}; \{Gh.G.arg: _ => _ => _ => {==}; \{}}}}}}}}}}}}} : @g3: Gh.G -> {Cx.plugs(S.cx(fs), Gh.tm(g3)) == S.tms(S.mkraw(g3, fs)) : Bk.Term}}(g) : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), _, S.mw(t1));
        (%{\{Gh.G.thk: u => es => Wt.uw.zero(S.fw(fs), u, Wt.gws(es)); \{Gh.G.lab: _ => {==}; \{Gh.G.rfl: {==}; \{Gh.G.opq: _ => {==}; \{Gh.G.tup: _ => _ => _ => {==}; \{Gh.G.bad: _ => {==}; \{Gh.G.ref: _ => _ => {==}; \{Gh.G.fun: _ => _ => {==}; \{Gh.G.par: _ => _ => _ => _ => _ => {==}; \{Gh.G.nil: {==}; \{Gh.G.con: _ => _ => _ => {==}; \{Gh.G.arg: _ => _ => _ => {==}; \{}}}}}}}}}}}}} : @g5: Gh.G -> {Nat.add(Wt.gw(g5), S.fw(fs)) == S.mw(S.mkraw(g5, fs)) : Nat}}(g) : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), Gh.tm(g)), _); r
          : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), Gh.tm(g)), S.mw(t1)))
        : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), S.tms(t1), S.mw(t1)))
      : S.Rv(S.als(s), S.als(t1), ds, S.tms(s), S.mw(s), S.tms(t1), S.mw(t1)))}

# the state s goes to s2
def go.x(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +s2: S.Cf, nf: Ki.No(S.isfin(s)), ok: S.Ok(s2, ds), k: Pk.KB(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf), S.Bo(S.tms(s), kf)),
  r: S.Rv(S.als(s), S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2))) -> S.Res<ds, kf, s>:
  (+w, k1, b) = k
  S.Res.go{s2, nf, ok, w, Bd.bl(w, ds, s, s2, kf, b), k1, r}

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

def nx.if(b: Bool, -s: Cd.State) -> Ki.Yes(nx(Cd.Step.if(b, s))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a call of a function that is there
def nx.pap(b: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -vs: Cd.Val, -d: Bool, -x: Cd.Val, -kf: List<&2, Cd.Frame>, h: S.DefOk(ds, k, v)) -> Ki.Yes(nx(Cd.Step.app.pap(b, Nv.Book.code(ds), k, vs, d, x, kf))):
  match b:
    case True{}:
      (hb, ht) = h
      %Equal.sym(Maybe<&2, Cd.Def>, Te2.find.code(ds, k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)}}, Sg.find.fun(ds, k, v, hb, ht)) : {nx(Cd.Step.call(_, Cd.Val.append(vs, Te.con.lab(d, x)), kf)) == b : Bool}
      {==}
    case False{}:
      {==}

def nx.app(f: Gh.G, +ds: List<&2, Bk.Def>, +d: Bool, -x: Cd.Val, -kf: List<&2, Cd.Frame>, h: Gh.wf(f, ds)) -> Ki.Yes(nx(Cd.Step.app(Nv.Book.code(ds), d, Gh.val(Nv.Sigs.of(ds), f), x, kf))):
  match f:
    case Gh.G.fun{+u, +es}:
      -t1 = Pd.OU(Nv.Sigs.of(ds), u, es, None{}, L.arg0())
      nx.if(Sd.Bool.is_eq(d, Nv.Term.is_dead_fun(u)), Cd.State{Nv.Fun.code(Nv.Term.is_dead_fun(u), Nv.Out.code(t1)), Cd.Val.snoc(P.en1(P.pick(N.ms(t1), Gh.val(Nv.Sigs.of(ds), es))), x), kf})
    case Gh.G.ref{+k, +v}:
      nx.pap(Sd.Bool.is_eq(d, Nv.Term.is_dead_fun(v)), ds, k, v, Cd.Val.nil{}, d, x, kf, h)
    case Gh.G.par{+k, +v, +xs, +u, _}:
      (hd, _, _, _) = h
      nx.pap(Sd.Bool.is_eq(d, Nv.Term.is_dead_fun(u)), ds, k, v, Gh.vl(Nv.Sigs.of(ds), xs), d, x, kf, hd)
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
      nx.if(Sd.Bool.is_eq(d, False{}), Cd.State{Cd.Code.stuck{}, Cd.Val.snoc(Gh.vl(Nv.Sigs.of(ds), f), x), kf})

# only a value with no frame ends the run, and no state is wrong
def kst.nx(s: S.Cf, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, ok: S.Ok(s, ds), h: Ki.No(S.isfin(s))) -> Ki.Yes(nx(S.kst(ds, s, kf))):
  match s:
    case S.Cf.ev{_, _, _}:
      {==}
    case S.Cf.sa{_, _, _, _, _, _}:
      {==}
    case S.Cf.sp{_, _, _, _, _, Nil{}, _, _}:
      {==}
    case S.Cf.sp{_, _, _, _, _, Con{S.SI{_, _}, _}, _, _}:
      {==}
    case S.Cf.ret{_, Nil{}}:
      Ki.ft(Ki.Yes(nx(S.kst(ds, s, kf))), h)
    case S.Cf.ret{+g, Con{+f, +fs}}:
      match f:
        case S.Fr.sl{+k2, _, +R, +q2, +rest, +es}:
          {\{Cd.Frame: _ => _ => {==}; \{}} : @f2: Cd.Frame -> Ki.Yes(nx(Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), Con{f2, S.spf(Nv.Sigs.of(ds), rest, es, k2, Con{Cd.Quan.is_dead(q2), S.dl(R)}, S.kfs(Nv.Sigs.of(ds), fs, kf))})))}(S.kf.slot(R, Nv.Sigs.of(ds)))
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
    case S.Cf.tp{+q, +a, +b, +fs}:
      By.bool(Cd.Quan.is_dead(q), d => Ki.Yes(nx(Cd.Step.eval.tup(d, q, Gh.val(Nv.Sigs.of(ds), a), Gh.val(Nv.Sigs.of(ds), b), S.kfs(Nv.Sigs.of(ds), fs, kf)))), {==}, {==})
    case S.Cf.bd{_, _}:
      {==}
    case S.Cf.cal{+f, +q, +x, +fs}:
      (_, hw, _, _, _) = ok
      nx.app(f, ds, Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf), hw)
    case S.Cf.dc{+k, +v, +q, +a, +R, +fs}:
      (hd, _, _, _) = ok
      -t1 = Nv.Sigs.of(ds)
      {\{Tuple: hb => ht => (%Equal.sym(Maybe<&2, Cd.Def>, Te2.find.code(ds, k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(t1, k, v)}}, Sg.find.fun(ds, k, v, hb, ht)) : Ki.Yes(nx(Cd.Step.call(_, Gh.vl(t1, Gh.G.arg{q, a, R}), S.kfs(t1, fs, kf)))); {==}); \{}} : @h2: S.DefOk(ds, k, v) -> Ki.Yes(nx(Cd.Step.call(Te2.find.code(ds, k), Gh.vl(t1, Gh.G.arg{q, a, R}), S.kfs(t1, fs, kf))))}(hd)
