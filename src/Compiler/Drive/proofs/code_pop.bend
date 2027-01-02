# Drive, codes: a frame gets its value
# ====================================
#
# The first frame of a state goes on with the value that it waited for (Dr.St.pop). Its
# code starts with one value more, and K held the words of both just before.

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_tail.bend as Ta
import ../../../Shared/proofs/split.bend as By
import ./run_kit.bend as Srun_ki
import ./tab_call.bend as Stab_ca
import ./terms.bend as Te

# Words
# -----

def entry(empty: Bool, n: Nat, r: Nat) -> Nat:
  match empty:
    case True{}:
      r
    case False{}:
      1n+Nat.add(n, r)

def entry.eq(a: Cd.Val, +n: Nat, +r: Nat) -> {Sp.Entry.words(a, n, r) == entry(Ta.is_nil(a), n, r) : Nat}:
  match a:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def entry.last(b: Bool, +n: Nat, +m: Nat) -> Ki.Le(entry(b, n, 0n), 1n+Nat.add(n, m)):
  match b:
    case True{}:
      Kt.le.of_zero(1n+Nat.add(n, m))
    case False{}:
      L.le.sum(n, n, 0n, m, Kt.le.refl(n), Kt.le.of_zero(m))

# a list of one value
def last.words(+v: Cd.Val, +m: Nat) -> Ki.Le(Sp.Val.words(Cd.Val.con{v, Cd.Val.nil{}}, True{}), 1n+Nat.add(Sp.Val.words(v, False{}), m)):
  %Equal.sym(Nat, Sp.Entry.words(v, Sp.Val.words(v, False{}), 0n), entry(Ta.is_nil(v), Sp.Val.words(v, False{}), 0n), entry.eq(v, Sp.Val.words(v, False{}), 0n)) : Ki.Le(_, 1n+Nat.add(Sp.Val.words(v, False{}), m))
  entry.last(Ta.is_nil(v), Sp.Val.words(v, False{}), m)

# one value more takes its words, and one
def snoc.words(ws: Cd.Val, +v: Cd.Val) -> Ki.Le(Sp.Val.words(Cd.Val.snoc(ws, v), True{}), 1n+Nat.add(Sp.Val.words(v, False{}), Sp.Val.words(ws, True{}))):
  match ws:
    case Cd.Val.con{+a, +b}:
      +n = Sp.Val.words(a, False{})
      +r = Sp.Val.words(b, True{})
      +r2 = Sp.Val.words(Cd.Val.snoc(b, v), True{})
      +k = Sp.Val.words(v, False{})
      %Equal.sym(Nat, Sp.Entry.words(a, n, r2), entry(Ta.is_nil(a), n, r2), entry.eq(a, n, r2)) : Ki.Le(_, 1n+Nat.add(k, Sp.Entry.words(a, n, r)))
      %Equal.sym(Nat, Sp.Entry.words(a, n, r), entry(Ta.is_nil(a), n, r), entry.eq(a, n, r)) : Ki.Le(entry(Ta.is_nil(a), n, r2), 1n+Nat.add(k, _))
      By.bool(Ta.is_nil(a), b2 => Ki.Le(entry(b2, n, r2), 1n+Nat.add(k, entry(b2, n, r))), snoc.words(b, v), L.le([n, r, r2, k], [L.F{L.V{2n}, L.P{L.C{1n}, L.P{L.V{3n}, L.V{1n}}}}], L.p.C12(), L.P{L.C{1n}, L.P{L.V{3n}, L.p.C()}}, (snoc.words(b, v), {==})))
    case Cd.Val.nil{}:
      last.words(v, Sp.Val.words(ws, True{}))
    case Cd.Val.lab{+k}:
      last.words(v, Sp.Val.words(Cd.Val.lab{k}, True{}))
    case Cd.Val.rfl{}:
      last.words(v, Sp.Val.words(ws, True{}))
    case Cd.Val.opq{}:
      last.words(v, Sp.Val.words(ws, True{}))
    case Cd.Val.tup{+q, +a, +b}:
      last.words(v, Sp.Val.words(ws, True{}))
    case Cd.Val.fun{+d, +f, +vs}:
      last.words(v, Sp.Val.words(ws, True{}))
    case Cd.Val.exp{+f, +vs}:
      last.words(v, Sp.Val.words(ws, True{}))
    case Cd.Val.pap{+k, +d, +vs}:
      last.words(v, Sp.Val.words(Cd.Val.pap{k, d, vs}, True{}))

# a code starts with the environment e, whose values are xs: K held these
def st.enter(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +sh: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, tb: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +xs: Cd.Val, +b: R.Is(R.den.defs(x, r, e), xs), k: {R.Cx.at(x, n) == Te.next.State(c, xs, gs) : Cd.Step}, w: R.Went(Dr.Mode.goes(o), x, n),
  m: R.Held(x, n, 4n, Nat.add(Sp.Val.words(xs, True{}), Sp.Frames.words(gs))), tk: R.Tasks(St.tasks(o), r), p: {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}) ->
  R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.enter(o, sh, e)}, x, env, r, n):
  +t1 = Dr.Mode.enter(o, sh, e)
  St.st.code(c, e, fs, t, t1, x, env, r, n, tb, gs, a, xs, b, k,
    (%Equal.sym(Bool, Dr.Mode.goes(t1), Dr.Mode.goes(o), {\{Dr.Mode: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @o2: Dr.Mode -> {Dr.Mode.goes(Dr.Mode.enter(o2, sh, e)) == Dr.Mode.goes(o2) : Bool}}(o)) : R.Went(_, x, n); w),
    (%Equal.sym(Maybe<&2, List<&2, Dr.Sym>>, Dr.Mode.start(t1), Some{e}, {\{Dr.Mode: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @o3: Dr.Mode -> {Dr.Mode.start(Dr.Mode.enter(o3, sh, e)) == Some{e} : Maybe<&2, List<&2, Dr.Sym>>}}(o)) : R.Kept(_, fs, x, r, n); (xs, (gs, (b, (a, m))))),
    (%Equal.sym(List<&2, Nat>, St.tasks(t1), St.tasks(o), {\{Dr.Mode: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @o4: Dr.Mode -> {St.tasks(Dr.Mode.enter(o4, sh, e)) == St.tasks(o4) : List<&2, Nat>}}(o)) : R.Tasks(_, r); tk),
    (%p : {Dr.Mode.has_plain(t1) == _ : Bool}; {\{Dr.Mode: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @o5: Dr.Mode -> {Dr.Mode.has_plain(Dr.Mode.enter(o5, sh, e)) == Dr.Mode.has_plain(o5) : Bool}}(o)))

# The value
# ---------

# K held the value and the frames
def room.val(+y: Dr.Sym, +fs: List<&2, Dr.Fr>, -ev: Maybe<&2, List<&2, Dr.Sym>>, +x: R.Cx, +r: D.Rho(), +n: Nat, h: R.Room(Dr.Run.val{y}, fs, ev, x, r, n), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +v: Cd.Val, +b: R.is.defs(x, r, y, v)) -> R.Held(x, n, 4n, R.Hands(v, gs)):
  (+hs, q) = h
  (c, m) = q
  (%Kt.some.one(List<&2, Cd.Frame>, R.den.frames(x, r, fs), hs, gs, c, a) : R.Held(x, n, 4n, Nat.add(Sp.Val.words(v, False{}), Sp.Frames.words(_)));
    (%b : R.Held(x, n, 4n, Nat.add(R.Maybe.words(_), Sp.Frames.words(hs))); m : R.Held(x, n, 4n, Nat.add(R.Maybe.words(Some{v}), Sp.Frames.words(hs)))) : R.Held(x, n, 4n, R.Hands(v, gs)))

# go on with the first frame, which gets the value of y
def pop.ok(+y: Dr.Sym, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  h: R.StOk(Te.st.val(y, f, vs, mk, fs, t, o), x, env, r, n)) -> R.Right(Dr.St.pop(Te.st.val(y, f, vs, mk, fs, t, o), y), x, env):
  -t1 = Dr.St.pop(Te.st.val(y, f, vs, mk, fs, t, o), y)
  St.ok.use(Dr.Run.val{y}, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, env, r, n, R.Right(t1, x, env), h,
    tb => at => w => m => tk => p => St.give.use(y, Con{Dr.Fr{f, vs, mk}, fs}, t, o, x, r, n, R.Right(t1, x, env), at,
      +v => hs => a => b => k => Ta.cons.use(R.den.defs(x, r, vs), R.den.frames(x, r, fs), f,
        gs => @+k: {R.Cx.at(x, n) == Cd.Step.ret(v, gs) : Cd.Step} -> @+l: R.Held(x, n, 4n, R.Hands(v, gs)) -> R.Right(t1, x, env), hs, a,
        +ws => gs => c => d => k => l => St.right(t1, x, env, r, n,
          st.enter(f, Dr.Syms.snoc(vs, y), fs, t, o, Bool.or(Dr.Mark.is_shared(mk), Dr.Mode.is_shared(o)), x, env, r, n, tb, gs, d, Cd.Val.snoc(ws, v), Stab_ca.syms.snoc(vs, y, R.Cx.defs(x), r, ws, v, c, b), k, w,
            Srun_ki.held.le(x, n, 4n, Nat.add(Sp.Val.words(Cd.Val.snoc(ws, v), True{}), Sp.Frames.words(gs)), R.Hands(v, Con{Cd.Frame{f, ws}, gs}), L.le([Sp.Val.words(Cd.Val.snoc(ws, v), True{}), Sp.Frames.words(gs), Sp.Val.words(v, False{}), Sp.Val.words(ws, True{})], [L.F{L.V{0n}, L.p.C10()}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.C{2n}, L.P{L.V{3n}, L.V{1n}}}}, (snoc.words(ws, v), {==})), l), tk, p)))(k,
        room.val(y, Con{Dr.Fr{f, vs, mk}, fs}, Dr.Mode.start(o), x, r, n, m, hs, a, v, b))))
