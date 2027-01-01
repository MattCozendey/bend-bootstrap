# Calls: law code.calls
# =====================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ./val_cases.bend as Cases
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ../../Naive/proofs/kit.bend as Nk
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Wa
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_ret.bend as Cr
import ./call_words.bend as Wo
import ./call_state.bend as Cs
import ./call_args.bend as Ca
import ./call_app.bend as Ap
import ./call_jump.bend as Ju
import ../../Code/proofs/view.bend as Cv

# After the step of K
# -------------------

# K held the words of two values, and of the frames
def two.held(+x: R.Cx, +n: Nat, +s: Cd.State, k0: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}, +m1: Maybe<&2, Cd.Val>, +m2: Maybe<&2, Cd.Val>, +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, d1: R.Is(m1, u), d2: R.Is(m2, v),
  w: {Sp.State.words(R.Cx.defs(x), s) == Some{Nat.add(Nat.add(Sp.Maybe.words(m1), Sp.Maybe.words(m2)), Sp.Frames.words(gs))} : Maybe<&2, Nat>}) -> R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(v)), Sp.Frames.words(gs))):
  Ru.held.now(x, n, s, k0, Nat.add(Nat.add(Wo.one(u), Wo.one(v)), Sp.Frames.words(gs)),
    (%d1 : {Sp.State.words(R.Cx.defs(x), s) == Some{Nat.add(Nat.add(Sp.Maybe.words(_), Wo.one(v)), Sp.Frames.words(gs))} : Maybe<&2, Nat>};
      (%d2 : {Sp.State.words(R.Cx.defs(x), s) == Some{Nat.add(Nat.add(Sp.Maybe.words(m1), Sp.Maybe.words(_)), Sp.Frames.words(gs))} : Maybe<&2, Nat>}; w
        : {Sp.State.words(R.Cx.defs(x), s) == Some{Nat.add(Nat.add(Sp.Maybe.words(m1), Wo.one(v)), Sp.Frames.words(gs))} : Maybe<&2, Nat>})))

# app
# ---

def code.app(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), +d: Bool, +f: Cd.Atom, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.app{d, f, a}, e, fs, t, o), x, env, r, n), +w: R.Fine(x, 1n+n), +hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.app{d, f, a}, e, fs, t, o, cx, x, env):
  +c = {Cd.Code.app{d, f, a} : Cd.Code}
  +f0 = Dr.Atom.sym(e, f)
  +a0 = Dr.Atom.sym(e, a)
  Se.two.use(c, f, a, xs => gs => u => v => Cd.Step.app(R.Cx.defs(x), d, u, v, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, c, e, fs, t, o, cx, x, env), h, w, xs => gs => {==},
    xs => gs => u => v => p => b => k0 => d1 => d2 => s1 => s2 => k => Ki.p4.use(R.TabOk(t, x, env, r), R.Went(Dr.Mode.goes(Dr.Mode.moved(o)), x, 1n+n), R.Tasks(St.tasks(Dr.Mode.moved(o)), r), {Dr.Mode.has_plain(Dr.Mode.moved(o)) == R.Cx.plain(x) : Bool},
      A.Code.right(~limits, c, e, fs, t, o, cx, x, env), Ju.next.of(c, e, fs, t, o, x, env, r, n, h),
      tb => went => tk => pl => Ap.call.ok(~limits, cx, d, f0, a0, fs, t, Dr.Mode.moved(o), x, env, r, 1n+n, Cs.st.app(d, f0, a0, fs, t, Dr.Mode.moved(o), x, env, r, 1n+n, tb, gs, p, u, s1, v, s2, k, went,
        two.held(x, n, Cd.State{c, xs, gs}, k0, Cd.Atom.val(R.Cx.defs(x), xs, f), Cd.Atom.val(R.Cx.defs(x), xs, a), u, v, gs, d1, d2, {==}), (Wa.plain.of(c, xs, gs, Se.waits.at(x, n, Cd.State{c, xs, gs}, k0, hn), {==}), (False{}, (n, (Cd.State{c, xs, gs}, (Nil{}, (k0, {==})))))), tk, pl), own, kc, w)))

# call
# ----

def list.den(ss: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho()) -> {D.Sym.den(kd, r, Dr.Syms.list(ss)) == D.Syms.den(kd, r, ss) : Maybe<&2, Cd.Val>}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Cd.Val>, z => Cd.Atom.vals.con(D.Sym.den(kd, r, s), z), D.Sym.den(kd, r, Dr.Syms.list(rest)), D.Syms.den(kd, r, rest), list.den(rest, kd, r))

def code.call(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, own: R.Ctx.own(cx, R.Cx.env(x)), +k: List<&2, Word(8n)>, kn: Ca.Known(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k), +as: List<&2, Cd.Atom>, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.call{k, as}, e, fs, t, o), x, env, r, n), +w: R.Fine(x, 1n+n), +hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.call{k, as}, e, fs, t, o, cx, x, env):
  +c = {Cd.Code.call{k, as} : Cd.Code}
  +l = Dr.Syms.list(Dr.Atom.syms(e, as))
  +kd = R.Cx.defs(x)
  Se.many.use(c, as, xs => gs => vs => Cd.Step.call(Cd.Def.find(kd, k), vs, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, c, e, fs, t, o, cx, x, env), h, w, xs => gs => {==},
    xs => gs => vs => p => b => k0 => d => s => k1 => Ki.p4.use(R.TabOk(t, x, env, r), R.Went(Dr.Mode.goes(Dr.Mode.moved(o)), x, 1n+n), R.Tasks(St.tasks(Dr.Mode.moved(o)), r), {Dr.Mode.has_plain(Dr.Mode.moved(o)) == R.Cx.plain(x) : Bool},
      A.Code.right(~limits, c, e, fs, t, o, cx, x, env), Ju.next.of(c, e, fs, t, o, x, env, r, n, h),
      tb => went => tk => pl => Ca.args.ok(~limits, cx, k, l, fs, t, Dr.Mode.moved(o), x, env, r, 1n+n, Cs.st.args(k, l, fs, t, Dr.Mode.moved(o), x, env, r, 1n+n, tb, gs, p, vs,
        Equal.trans(Maybe<&2, Cd.Val>, D.Sym.den(kd, r, l), D.Syms.den(kd, r, Dr.Atom.syms(e, as)), Some{vs}, list.den(Dr.Atom.syms(e, as), kd, r), s), k1, went,
        Ru.held.more(x, 1n+n, 0n, 2n, R.Hands(vs, gs), Ru.held.now(x, n, Cd.State{c, xs, gs}, k0, R.Hands(vs, gs),
          (%d : {Sp.State.words(kd, Cd.State{c, xs, gs}) == Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(gs))} : Maybe<&2, Nat>}; {==}))), Wa.plain.of(c, xs, gs, Se.waits.at(x, n, Cd.State{c, xs, gs}, k0, hn), {==}), tk, pl), own, kn, w)))

# The rest of a list of arguments
# -------------------------------

def rest.no(-t: Bool, qs: Cd.Val, -gs: List<&2, Cd.Frame>, h: {Ap.is_con(qs) == False{} : Bool}) -> {Cd.Step.apply.rest(t, qs, gs) == gs : List<&2, Cd.Frame>}:
  Cases.unless(List<&2, Cd.Frame>, qs, Ap.is_con, x => Cd.Step.apply.rest(t, x, gs), _ => gs, h, {==})

# the frame that gives the rest p of the arguments, which is qs
def rest.below(p: Dr.Sym, +t1: Bool, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +qs: Cd.Val, +d: R.Is(D.Sym.den(R.Cx.defs(x), r, p), qs)) ->
  St.Below(Dr.Rest.frames(p, t1, fs), x, r, Cd.Step.apply.rest(t1, qs, gs)):
  match p:
    case Dr.Sym.con{+y, +z}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, y), D.Sym.den(R.Cx.defs(x), r, z), w => @+d: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Sym.con{y, z}), w) -> St.Below(Dr.Rest.frames(Dr.Sym.con{y, z}, t1, fs), x, r, Cd.Step.apply.rest(t1, w, gs)), qs, d,
        u => v => _ => _ => d => St.below.con(Cd.Code.apply{t1, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Dr.Sym.con{y, z}], Dr.Mark.one{}, fs, x, r, Sy.one(Cd.Val.con{u, v}), gs, Sy.syms.one(Dr.Sym.con{y, z}, R.Cx.defs(x), r, Cd.Val.con{u, v}, d), a))(d)
    case Dr.Sym.nam{+i}:
      %Equal.sym(List<&2, Cd.Frame>, Cd.Step.apply.rest(t1, qs, gs), gs, rest.no(t1, qs, gs, Ap.sym.con(Dr.Sym.nam{i}, t, x, env, r, tb, qs, d, {==}))) : St.Below(fs, x, r, _)
      a
    case Dr.Sym.imm{+w}:
      %Equal.sym(List<&2, Cd.Frame>, Cd.Step.apply.rest(t1, qs, gs), gs, rest.no(t1, qs, gs, Ap.sym.con(Dr.Sym.imm{w}, t, x, env, r, tb, qs, d, {==}))) : St.Below(fs, x, r, _)
      a

def list.words(+q: List<&2, Word(8n)>, +v: Cd.Val, +qs: Cd.Val) -> {Wo.one(Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, qs}}) == 2n+Nat.add(Wo.one(v), Wo.in(qs)) : Nat}:
  Equal.cong(Nat, Nat, z => 2n+z, Wo.one(Cd.Val.con{v, qs}), Nat.add(Wo.one(v), Wo.in(qs)), Wo.one.con(v, qs))

def rest.few(+qs: Cd.Val, +q: List<&2, Word(8n)>, +v: Cd.Val, +f: Nat) -> Ki.Le(Nat.add(Wo.one(v), f), Nat.add(Wo.one(Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, qs}}), f)):
  %Equal.sym(Nat, Wo.one(Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, qs}}), 2n+Nat.add(Wo.one(v), Wo.in(qs)), list.words(q, v, qs)) : Ki.Le(Nat.add(Wo.one(v), f), Nat.add(_, f))
  Li.lin([Wo.one(v), f, Wo.in(qs)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{1n}}, {==}, {==})

# a value and the rest of a list, in a frame, have at most as many words as the list
def rest.words(-t1: Bool, qs: Cd.Val, +q: List<&2, Word(8n)>, +v: Cd.Val, +gs: List<&2, Cd.Frame>) ->
  Ki.Le(Nat.add(Wo.one(v), Sp.Frames.words(Cd.Step.apply.rest(t1, qs, gs))), Nat.add(Wo.one(Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, qs}}), Sp.Frames.words(gs))):
  match qs:
    case Cd.Val.con{+a, +b}:
      +z = {Cd.Val.con{a, b} : Cd.Val}
      +f = Sp.Frames.words(gs)
      %Equal.sym(Nat, Wo.one(Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, z}}), 2n+Nat.add(Wo.one(v), Wo.in(z)), list.words(q, v, z)) : Ki.Le(Nat.add(Wo.one(v), 2n+Nat.add(Wo.all(Sy.one(z)), f)), Nat.add(_, f))
      Li.lin([Wo.one(v), Wo.all(Sy.one(z)), Wo.one(z), f], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, (Wo.all.one(z), {==}))
    case Cd.Val.tup{+q0, +a, +b}:
      rest.few(Cd.Val.tup{q0, a, b}, q, v, Sp.Frames.words(gs))
    case Cd.Val.lab{+k}:
      rest.few(Cd.Val.lab{k}, q, v, Sp.Frames.words(gs))
    case Cd.Val.rfl{}:
      rest.few(Cd.Val.rfl{}, q, v, Sp.Frames.words(gs))
    case Cd.Val.opq{}:
      rest.few(Cd.Val.opq{}, q, v, Sp.Frames.words(gs))
    case Cd.Val.fun{+d, +f, +vs}:
      rest.few(Cd.Val.fun{d, f, vs}, q, v, Sp.Frames.words(gs))
    case Cd.Val.exp{+f, +vs}:
      rest.few(Cd.Val.exp{f, vs}, q, v, Sp.Frames.words(gs))
    case Cd.Val.pap{+k, +d, +vs}:
      rest.few(Cd.Val.pap{k, d, vs}, q, v, Sp.Frames.words(gs))
    case Cd.Val.nil{}:
      rest.few(Cd.Val.nil{}, q, v, Sp.Frames.words(gs))

# apply
# -----

# the parts of the next state, when a frame comes first
def Framed(-t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat) -> Data:
  R.P4(R.TabOk(t, x, env, r), R.Went(Dr.Mode.goes(Dr.Mode.framed(Dr.Mode.moved(o))), x, 1n+n), R.Tasks(St.tasks(Dr.Mode.framed(Dr.Mode.moved(o))), r), {Dr.Mode.has_plain(Dr.Mode.framed(Dr.Mode.moved(o))) == R.Cx.plain(x) : Bool})

def framed.of(-t: Dr.Tab, +o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, h: Ju.Next(t, o, x, env, r, n)) -> Framed(t, o, x, env, r, n):
  (tb, h1) = h
  (went, h2) = h1
  (tk, pl) = h2
  +m = Dr.Mode.moved(o)
  (tb, ((%Equal.sym(Bool, Dr.Mode.goes(Dr.Mode.framed(m)), Dr.Mode.goes(m), St.framed.goes(m)) : R.Went(_, x, 1n+n); went), ((%Equal.sym(List<&2, Nat>, St.tasks(Dr.Mode.framed(m)), St.tasks(m), St.framed.tasks(m)) : R.Tasks(_, r); tk),
    Equal.trans(Bool, Dr.Mode.has_plain(Dr.Mode.framed(m)), Dr.Mode.has_plain(m), R.Cx.plain(x), St.framed.plain(m), pl))))

# the frame for the rest of the arguments waits for a function
def rest.plain(+t1: Bool, qs: Cd.Val, +gs: List<&2, Cd.Frame>, h: R.Plain(gs)) -> R.Plain(Cd.Step.apply.rest(t1, qs, gs)):
  match qs:
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.tup{_, _, _}:
      h
    case Cd.Val.lab{_}:
      h
    case Cd.Val.rfl{}:
      h
    case Cd.Val.opq{}:
      h
    case Cd.Val.fun{_, _, _}:
      h
    case Cd.Val.exp{_, _}:
      h
    case Cd.Val.pap{_, _, _}:
      h
    case Cd.Val.nil{}:
      h

# call u with the first argument v of a list, whose rest is qs
def first.call(~limits: Cfg.Limits, +cx: Dr.Ctx, +d: Bool, +t1: Bool, +f0: Dr.Sym, +y: Dr.Sym, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, fr: Framed(t, o, x, env, r, n), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +u: Cd.Val, +du: R.Is(D.Sym.den(R.Cx.defs(x), r, f0), u), +q: List<&2, Word(8n)>, +v: Cd.Val, +dv: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), +qs: Cd.Val, +dq: R.Is(D.Sym.den(R.Cx.defs(x), r, p), qs),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.app(R.Cx.defs(x), d, u, v, Cd.Step.apply.rest(t1, qs, gs)) : Cd.Step}, +m: R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, qs}})), Sp.Frames.words(gs))),
  hd: Cs.Hads(x, Cd.Step.app(R.Cx.defs(x), d, u, v, Cd.Step.apply.rest(t1, qs, gs)), Cd.Step.apply.rest(t1, qs, gs)), own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), w: R.Fine(x, 1n+n)) ->
  R.Act.is(Dr.St.call(~limits, cx, Dr.St{Dr.Run.app{d, f0, y}, Dr.Rest.frames(p, t1, fs), t, Dr.Mode.framed(Dr.Mode.moved(o))}, d, f0, y), x, env):
  +fs2 = Dr.Rest.frames(p, t1, fs)
  +gs2 = Cd.Step.apply.rest(t1, qs, gs)
  +o2 = Dr.Mode.framed(Dr.Mode.moved(o))
  +l = Wo.one(Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, qs}})
  Ki.p4.use(R.TabOk(t, x, env, r), R.Went(Dr.Mode.goes(o2), x, 1n+n), R.Tasks(St.tasks(o2), r), {Dr.Mode.has_plain(o2) == R.Cx.plain(x) : Bool}, R.Act.is(Dr.St.call(~limits, cx, Dr.St{Dr.Run.app{d, f0, y}, fs2, t, o2}, d, f0, y), x, env), fr,
    tb => went => tk => pl => Ap.call.ok(~limits, cx, d, f0, y, fs2, t, o2, x, env, r, 1n+n, Cs.st.app(d, f0, y, fs2, t, o2, x, env, r, 1n+n, tb, gs2, rest.below(p, t1, fs, t, x, env, r, tb, gs, a, qs, dq), u, du, v, dv, k, went,
      Wo.held.by(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), l), Sp.Frames.words(gs)), 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(v)), Sp.Frames.words(gs2)), m,
        Li.lin([Wo.one(u), Wo.one(v), Sp.Frames.words(gs2), l, Sp.Frames.words(gs)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
          Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.k{0n}}, {==}, (rest.words(t1, qs, q, v, gs), {==}))), hd, tk, pl), own, kc, w))

# the same when the argument runs first
def first.eval(+f0: Dr.Sym, +y: Dr.Sym, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, fr: Framed(t, o, x, env, r, n), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +u: Cd.Val, +du: R.Is(D.Sym.den(R.Cx.defs(x), r, f0), u), +v: Cd.Val, +dv: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), +qs: Cd.Val, +dq: R.Is(D.Sym.den(R.Cx.defs(x), r, p), qs),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Sy.one(v), Con{Cd.Frame{Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Sy.one(u)}, Cd.Step.apply.rest(True{}, qs, gs)}}} : Cd.Step}) ->
  R.Right(Dr.St{Dr.Run.code{Cd.Code.eval{Cd.Atom.loc{0n}}, [y]}, Con{Dr.Fr{Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, [f0], Dr.Mark.one{}}, Dr.Rest.frames(p, True{}, fs)}, t, Dr.Mode.framed(Dr.Mode.moved(o))}, x, env):
  +c1 = {Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
  +fs1 = Dr.Rest.frames(p, True{}, fs)
  +gs1 = Cd.Step.apply.rest(True{}, qs, gs)
  +fs2 = {Con{Dr.Fr{c1, [f0], Dr.Mark.one{}}, fs1} : List<&2, Dr.Fr>}
  +o2 = Dr.Mode.framed(Dr.Mode.moved(o))
  Ki.p4.use(R.TabOk(t, x, env, r), R.Went(Dr.Mode.goes(o2), x, 1n+n), R.Tasks(St.tasks(o2), r), {Dr.Mode.has_plain(o2) == R.Cx.plain(x) : Bool}, R.Right(Dr.St{Dr.Run.code{Cd.Code.eval{Cd.Atom.loc{0n}}, [y]}, fs2, t, o2}, x, env), fr,
    tb => went => tk => pl => (r, (1n+n, St.st.code(Cd.Code.eval{Cd.Atom.loc{0n}}, [y], fs2, t, o2, x, env, r, 1n+n, tb, Con{Cd.Frame{c1, Sy.one(u)}, gs1},
      St.below.con(c1, [f0], Dr.Mark.one{}, fs1, x, r, Sy.one(u), gs1, Sy.syms.one(f0, R.Cx.defs(x), r, u, du), rest.below(p, True{}, fs, t, x, env, r, tb, gs, a, qs, dq)), Sy.one(v), Sy.syms.one(y, R.Cx.defs(x), r, v, dv), k, went,
      (%Equal.sym(Maybe<&2, List<&2, Dr.Sym>>, Dr.Mode.start(o2), None{}, St.framed.start(Dr.Mode.moved(o))) : R.Kept(_, fs2, x, r, 1n+n); Unit{}), tk, pl))))

# b: the first argument is dead
def first.ok(~limits: Cfg.Limits, b: Bool, t1: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +cx: Dr.Ctx, +f0: Dr.Sym, +y: Dr.Sym, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, fr: Framed(t, o, x, env, r, n), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +u: Cd.Val, +du: R.Is(D.Sym.den(R.Cx.defs(x), r, f0), u), +q: List<&2, Word(8n)>, +v: Cd.Val, +dv: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), +qs: Cd.Val, +dq: R.Is(D.Sym.den(R.Cx.defs(x), r, p), qs),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.apply.if(R.Cx.defs(x), b, t1, u, v, Cd.Step.apply.rest(t1, qs, gs)) : Cd.Step}, +m: R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{v, qs}})), Sp.Frames.words(gs))),
  hd: R.Made(x, Cd.Step.apply.rest(t1, qs, gs)), tp: R.Plain(gs), own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), w: R.Fine(x, 1n+n)) ->
  R.Act.is(Dr.St.apply.first(~limits, Dr.First.of{b, y, p}, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, t1, f0), x, env):
  match b t1:
    case True{} +t2:
      first.call(~limits, cx, True{}, t2, f0, y, p, fs, t, o, x, env, r, n, fr, gs, a, u, du, q, v, dv, qs, dq, k, m, (rest.plain(t2, qs, gs, tp), (False{}, hd)), own, kc, w)
    case False{} False{}:
      first.call(~limits, cx, False{}, False{}, f0, y, p, fs, t, o, x, env, r, n, fr, gs, a, u, du, q, v, dv, qs, dq, k, m, (rest.plain(False{}, qs, gs, tp), (False{}, hd)), own, kc, w)
    case False{} True{}:
      first.eval(f0, y, p, fs, t, o, x, env, r, n, fr, gs, a, u, du, v, dv, qs, dq, k)

# there is no argument: the frames get the function u
def none.ok(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +f0: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, nx: Ju.Next(t, o, x, env, r, n), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +u: Cd.Val, +du: R.Is(D.Sym.den(R.Cx.defs(x), r, f0), u),
  k: {R.Cx.at(x, 1n+n) == Cd.Step.ret(u, gs) : Cd.Step}, m: R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), 0n), Sp.Frames.words(gs)))) -> R.Act.is(Dr.St.ret(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, f0), x, env):
  (tb, n1) = nx
  (went, n2) = n1
  (tk, pl) = n2
  A.ret.ok(~limits, x, Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o), f0, env, r, 1n+n, St.st.val(f0, fs, t, Dr.Mode.moved(o), x, env, r, 1n+n, tb, gs, a, u, du, k, went,
    Wo.held.by(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), 0n), Sp.Frames.words(gs)), 4n, R.Hands(u, gs), m,
      Li.lin([Wo.one(u), Sp.Frames.words(gs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.k{4n}}, {==}, {==})), tk, pl))

# p0: the list of the arguments, which is ps
def apply.ok(~limits: Cfg.Limits, p0: Dr.Sym, +t1: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +cx: Dr.Ctx, +f0: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +nx: Ju.Next(t, o, x, env, r, n), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +u: Cd.Val, +du: R.Is(D.Sym.den(R.Cx.defs(x), r, f0), u), +ps: Cd.Val, dp: R.Is(D.Sym.den(R.Cx.defs(x), r, p0), ps), +k: {R.Cx.at(x, 1n+n) == Cd.Step.apply(R.Cx.defs(x), t1, u, ps, gs) : Cd.Step}, +m: R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(ps)), Sp.Frames.words(gs))),
  +hd: R.Made(x, Nk.After.rest(t1, Some{ps}, gs)), +tp: R.Plain(gs), own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), w: R.Fine(x, 1n+n)) ->
  R.Act.is(Dr.St.apply(~limits, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, t1, f0, p0), x, env):
  match p0:
    case Dr.Sym.imm{Fl.Val.nil{}}:
      Sy.is.use(Cd.Val.nil{}, z => @+k: {R.Cx.at(x, 1n+n) == Cd.Step.apply(R.Cx.defs(x), t1, u, z, gs) : Cd.Step} -> @+m: R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(z)), Sp.Frames.words(gs))) ->
          R.Act.is(Dr.St.ret(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, f0), x, env), ps, dp,
        k => m => none.ok(~limits, c, e, f0, fs, t, o, x, env, r, n, nx, gs, a, u, du, k, m))(k, m)
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{+q}}, Dr.Sym.con{+y, +p}}:
      Sy.con.use(Some{Cd.Val.lab{q}}, D.Sym.den(R.Cx.defs(x), r, Dr.Sym.con{y, p}), z => @+k: {R.Cx.at(x, 1n+n) == Cd.Step.apply(R.Cx.defs(x), t1, u, z, gs) : Cd.Step} ->
          @+m: R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(z)), Sp.Frames.words(gs))) -> @+h: R.Made(x, Nk.After.rest(t1, Some{z}, gs)) ->
          R.Act.is(Dr.St.apply.first(~limits, Dr.First.of{Sd.Name.is_eq(q, Cd.Name.quan(True{})), y, p}, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, t1, f0), x, env), ps, dp,
        z1 => z2 => e1 => e2 => k => m => h => Sy.is.use(Cd.Val.lab{q}, z => @+k: {R.Cx.at(x, 1n+n) == Cd.Step.apply(R.Cx.defs(x), t1, u, Cd.Val.con{z, z2}, gs) : Cd.Step} ->
            @+m: R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(Cd.Val.con{z, z2})), Sp.Frames.words(gs))) -> @+h: R.Made(x, Nk.After.rest(t1, Some{Cd.Val.con{z, z2}}, gs)) ->
            R.Act.is(Dr.St.apply.first(~limits, Dr.First.of{Sd.Name.is_eq(q, Cd.Name.quan(True{})), y, p}, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, t1, f0), x, env), z1, e1,
          k => m => h => Sy.con.use(D.Sym.den(R.Cx.defs(x), r, y), D.Sym.den(R.Cx.defs(x), r, p), z => @+k: {R.Cx.at(x, 1n+n) == Cd.Step.apply(R.Cx.defs(x), t1, u, Cd.Val.con{Cd.Val.lab{q}, z}, gs) : Cd.Step} ->
              @+m: R.Held(x, 1n+n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(Cd.Val.con{Cd.Val.lab{q}, z})), Sp.Frames.words(gs))) -> @+h: R.Made(x, Nk.After.rest(t1, Some{Cd.Val.con{Cd.Val.lab{q}, z}}, gs)) ->
              R.Act.is(Dr.St.apply.first(~limits, Dr.First.of{Sd.Name.is_eq(q, Cd.Name.quan(True{})), y, p}, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, t1, f0), x, env), z2, e2,
            v => qs => dv => dq => k => m => h => first.ok(~limits, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t1, c, e, cx, f0, y, p, fs, t, o, x, env, r, n, framed.of(t, o, x, env, r, n, nx), gs, a, u, du, q, v, dv, qs, dq, k, m, h, tp, own, kc, w))(k, m, h))(k, m, h))(k, m, hd)
    case Dr.Sym.nam{_}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.rfl{}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.opq{}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.nat{_}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.u32{_}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.odd{_}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.con{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.lab{_}}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.nam{_}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.con{_, _}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.rfl{}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.opq{}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.tup{_, _, _}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.ctor{_, _}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.nat{_}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.u32{_}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.word{_, _}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.odd{_}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.fun{_, _}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.exp{_, _}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.nil{}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.con{_, _}}, _}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{_}}, Dr.Sym.nam{_}}:
      Unit{}
    case Dr.Sym.con{Dr.Sym.imm{Fl.Val.lab{_}}, Dr.Sym.imm{_}}:
      Unit{}

def code.apply(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), +t1: Bool, +f: Cd.Atom, +p: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.apply{t1, f, p}, e, fs, t, o), x, env, r, n), +w: R.Fine(x, 1n+n), +hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.apply{t1, f, p}, e, fs, t, o, cx, x, env):
  +c = {Cd.Code.apply{t1, f, p} : Cd.Code}
  Se.two.use(c, f, p, xs => gs => u => v => Cd.Step.apply(R.Cx.defs(x), t1, u, v, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, c, e, fs, t, o, cx, x, env), h, w, xs => gs => {==},
    xs => gs => u => v => a => b => k0 => d1 => d2 => s1 => s2 => k => apply.ok(~limits, Dr.Atom.sym(e, p), t1, c, e, cx, Dr.Atom.sym(e, f), fs, t, o, x, env, r, n, Ju.next.of(c, e, fs, t, o, x, env, r, n, h), gs, a, u, s1, v, s2, k,
      two.held(x, n, Cd.State{c, xs, gs}, k0, Cd.Atom.val(R.Cx.defs(x), xs, f), Cd.Atom.val(R.Cx.defs(x), xs, p), u, v, gs, d1, d2, {==}),
      (n, (Cd.State{c, xs, gs}, (Nil{}, (k0, Equal.cong(Maybe<&2, Cd.Val>, List<&2, Cd.Frame>, z => Nk.After.rest(t1, z, gs), Cd.Atom.val(R.Cx.defs(x), xs, p), Some{v}, d2))))), Wa.plain.of(c, xs, gs, Se.waits.at(x, n, Cd.State{c, xs, gs}, k0, hn), {==}), own, kc, w))

# All four
# --------

def calls.ok(~limits: Cfg.Limits, c: Cd.Code, +x: R.Cx, +cx: Dr.Ctx, own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), ic: R.True(A.Code.is_call(c)), +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +w: R.Fine(x, 1n+n), +hn: A.Sane(x, n)) -> A.Code.right(~limits, c, e, fs, t, o, cx, x, env):
  Cv.code.at.f4(3n, 4n, 5n, 6n, Data, c,
    it => R.True(A.Code.is_call(it)),
    _ => {False{} == True{} : Bool},
    it => result => @own: R.Ctx.own(cx, R.Cx.env(x)) -> @kc: (@+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k)) -> @ic: result -> @+h: R.StOk(Dr.St{Dr.Run.code{it, e}, fs, t, o}, x, env, r, n) -> A.Code.right(~limits, it, e, fs, t, o, cx, x, env),
    +it => own => kc => ic => +h => K.ff(A.Code.right(~limits, it, e, fs, t, o, cx, x, env), ic), {==},
    +d => +f => +a => own => kc => ic => +h => code.app(~limits, x, cx, own, kc, d, f, a, e, fs, t, o, env, r, n, h, w, hn),
    +t1 => +f => +p => own => kc => ic => +h => code.apply(~limits, x, cx, own, kc, t1, f, p, e, fs, t, o, env, r, n, h, w, hn),
    +k => +as => own => kc => ic => +h => code.call(~limits, x, cx, own, k, kc(k), as, e, fs, t, o, env, r, n, h, w, hn),
    +k => own => kc => ic => +h => Ju.code.jump(~limits, x, cx, k, kc(k), e, fs, t, o, env, r, n, h, w, hn))(own, kc, ic, h)

# LAW: what the optimizer does with an instruction that calls is right
def A.code.calls(limits, x, cx, hc, c, ic, e, fs, t, o, env, r, n, h, hn, hm):
  (own, kc) = hc
  (w, _) = hm
  calls.ok(~limits, c, x, cx, own, kc, ic, e, fs, t, o, env, r, n, h, w, hn)
