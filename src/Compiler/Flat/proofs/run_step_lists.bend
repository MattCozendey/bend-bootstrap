# flat: the lists of K
# ====================
#
# A block that made a list itself knows its head and tail, and that it has a value. Else it
# looks at run time.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/val_kit.bend as Vk
import ../../Drive/proofs/val_spec.bend as V
# the law val.imm is filled in this file
import ../../Drive/proofs/val_imm.bend as Vi
import ../../Drive/proofs/step_kind.bend as Fo
import ../../Drive/proofs/tab_kit.bend as Tk
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk
import ./run_step_ends.bend as En
import ./run_step_op.bend as Op
import ./run_step_bind.bend as Bi
import ./run_step_apart.bend as Ap

# Values
# ------

def is_list(f: Fo.Form) -> Bool:
  match f:
    case Fo.Form.nil{}:
      True{}
    case Fo.Form.con{}:
      True{}
    case _:
      False{}

def is_con(f: Fo.Form) -> Bool:
  match f:
    case Fo.Form.con{}:
      True{}
    case _:
      False{}

# only a list is a list of terms
def list.no(y: Cd.Val, -G: Type, f: {is_list(Fo.form(y)) == False{} : Bool}, t: Bi.IsList(y)) -> G:
  match y:
    case Cd.Val.nil{}:
      Tk.ft(G, f)
    case Cd.Val.con{_, _}:
      Tk.ft(G, f)
    case Cd.Val.lab{_}:
      Tk.ff(G, t)
    case Cd.Val.rfl{}:
      Tk.ff(G, t)
    case Cd.Val.opq{}:
      Tk.ff(G, t)
    case Cd.Val.tup{_, _, _}:
      Tk.ff(G, t)
    case Cd.Val.fun{_, _, _}:
      Tk.ff(G, t)
    case Cd.Val.exp{_, _}:
      Tk.ff(G, t)
    case Cd.Val.pap{_, _, _}:
      Tk.ff(G, t)

# a list is no value of a term
def term.no(y: Cd.Val, -G: Type, h: Bi.IsTerm(y), t: Bi.IsList(y)) -> G:
  match y:
    case Cd.Val.nil{}:
      Tk.ff(G, h)
    case Cd.Val.con{_, _}:
      Tk.ff(G, h)
    case Cd.Val.lab{_}:
      Tk.ff(G, t)
    case Cd.Val.rfl{}:
      Tk.ff(G, t)
    case Cd.Val.opq{}:
      Tk.ff(G, t)
    case Cd.Val.tup{_, _, _}:
      Tk.ff(G, t)
    case Cd.Val.fun{_, _, _}:
      Tk.ff(G, t)
    case Cd.Val.exp{_, _}:
      Tk.ff(G, t)
    case Cd.Val.pap{_, _, _}:
      Tk.ff(G, t)

# the value u of the block and the list y of K have a head and a tail
def Cells(-u: Fl.Val, -E: D.Env, -y: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, a => Sigma<&2, &2, Fl.Val, b => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, vs => R.P4({u == Fl.Val.con{a, b} : Fl.Val}, {y == Cd.Val.con{v, vs} : Cd.Val}, R.Is(D.Val.den(E, a), v), R.Is(D.Val.den(E, b), vs))>>>>

# or both are empty
def Lst(-u: Fl.Val, -E: D.Env, -y: Cd.Val) -> Data:
  N.Alt(Cells(u, E, y), R.P2({u == Fl.Val.nil{} : Fl.Val}, {y == Cd.Val.nil{} : Cd.Val}))

def lists(u: Fl.Val, +E: D.Env, +y: Cd.Val, +d: R.Is(D.Val.den(E, u), y), t: Bi.IsList(y)) -> Lst(u, E, y):
  match u:
    case Fl.Val.nil{}:
      (False{}, ({==}, Equal.sym(Cd.Val, Cd.Val.nil{}, y, Tk.some.inj(Cd.Val, Cd.Val.nil{}, y, d))))
    case Fl.Val.con{+a, +b}:
      Vk.con.use(D.Val.den(E, a), D.Val.den(E, b), z => Lst(Fl.Val.con{a, b}, E, z), y, d, v => vs => i => j => (True{}, (a, (b, (v, (vs, ({==}, ({==}, (i, j)))))))))
    case Fl.Val.lab{+k}:
      list.no(y, Lst(Fl.Val.lab{k}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.lab{k}), Fo.kind(Fl.Val.lab{k}, E, y, d)), t)
    case Fl.Val.rfl{}:
      list.no(y, Lst(Fl.Val.rfl{}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.rfl{}), Fo.kind(Fl.Val.rfl{}, E, y, d)), t)
    case Fl.Val.opq{}:
      list.no(y, Lst(Fl.Val.opq{}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.opq{}), Fo.kind(Fl.Val.opq{}, E, y, d)), t)
    case Fl.Val.tup{+q, +a, +b}:
      list.no(y, Lst(Fl.Val.tup{q, a, b}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.tup{q, a, b}), Fo.kind(Fl.Val.tup{q, a, b}, E, y, d)), t)
    case Fl.Val.ctor{+k, +ws}:
      list.no(y, Lst(Fl.Val.ctor{k, ws}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.ctor{k, ws}), Fo.kind(Fl.Val.ctor{k, ws}, E, y, d)), t)
    case Fl.Val.nat{+n}:
      list.no(y, Lst(Fl.Val.nat{n}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.nat{n}), Fo.kind(Fl.Val.nat{n}, E, y, d)), t)
    case Fl.Val.u32{+w}:
      list.no(y, Lst(Fl.Val.u32{w}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.u32{w}), Fo.kind(Fl.Val.u32{w}, E, y, d)), t)
    case Fl.Val.word{+n, +w}:
      list.no(y, Lst(Fl.Val.word{n, w}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.word{n, w}), Fo.kind(Fl.Val.word{n, w}, E, y, d)), t)
    case Fl.Val.odd{+k}:
      list.no(y, Lst(Fl.Val.odd{k}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.odd{k}), Fo.kind(Fl.Val.odd{k}, E, y, d)), t)
    case Fl.Val.fun{+f, +ws}:
      list.no(y, Lst(Fl.Val.fun{f, ws}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.fun{f, ws}), Fo.kind(Fl.Val.fun{f, ws}, E, y, d)), t)
    case Fl.Val.exp{+f, +ws}:
      list.no(y, Lst(Fl.Val.exp{f, ws}, E, y), Equal.cong(Fo.Form, Bool, f => is_list(f), Fo.form(y), Fo.flow.form(Fl.Val.exp{f, ws}), Fo.kind(Fl.Val.exp{f, ws}, E, y, d)), t)

# a list of n values or more has n - 1 or more after the first
def less.long(n: Nat, +v: Cd.Val, +vs: Cd.Val, +h: R.True(D.Val.is_long(n, Cd.Val.con{v, vs}))) -> R.P2(Bi.IsTerm(v), R.True(D.Val.is_long(Ps.Nat.less(n), vs))):
  match n:
    case 0n:
      (Tk.and.l(Ks.Val.is_term(v), Ks.Val.are_terms(vs), h), Tk.and.r(Ks.Val.is_term(v), Ks.Val.are_terms(vs), h))
    case 1n+(+p):
      (Tk.and.l(Ks.Val.is_term(v), D.Val.is_long(p, vs), h), Tk.and.r(Ks.Val.is_term(v), D.Val.is_long(p, vs), h))

def open.step(+a: Fl.Atom, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +b: Fl.Val, +us: Fl.Val, e: {Fl.Atom.val(env, a) == Some{Fl.Val.con{b, us}} : Maybe<&2, Fl.Val>}) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.open{a, c}, env, fs}) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(Fl.Val.snoc(env, b), us), fs}} : Fl.Step}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{Fl.Val.con{b, us}}, e) :
    {Fl.Step.with(_, v => Fl.Step.open(v, c, env, fs)) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(Fl.Val.snoc(env, b), us), fs}} : Fl.Step}
  {==}

def more.step(+a: Fl.Atom, -hc: Fl.Code, -mc: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +u: Fl.Val, e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.more{a, hc, mc}, env, fs}) == Fl.Step.more(u, hc, mc, env, fs) : Fl.Step}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) : {Fl.Step.with(_, v => Fl.Step.more(v, hc, mc, env, fs)) == Fl.Step.more(u, hc, mc, env, fs) : Fl.Step}
  {==}

# a level whose value has a head
def fill.is(l: Ps.Lv, -E: D.Env, -env: Fl.Val, +v: Cd.Val, +vs: Cd.Val, h: Re.Lv.is(l, E, env, Cd.Val.con{v, vs})) -> Re.Lv.is(Ps.Lv.fill(l), E, env, Cd.Val.con{v, vs}):
  match l:
    case Ps.Lv.list{_, 0n}:
      h
    case Ps.Lv.list{_, 1n+_}:
      h
    case Ps.Lv.term{_}:
      h
    case Ps.Lv.con{_, _, _}:
      h

def fill.at(+l: Ps.Lv, -E: D.Env, -env: Fl.Val, -y: Cd.Val, +v: Cd.Val, +vs: Cd.Val, h: Re.Lv.is(l, E, env, y), +e: {y == Cd.Val.con{v, vs} : Cd.Val}) -> Re.Lv.is(Ps.Lv.fill(l), E, env, y):
  %Equal.sym(Cd.Val, y, Cd.Val.con{v, vs}, e) : Re.Lv.is(Ps.Lv.fill(l), E, env, _)
  fill.is(l, E, env, v, vs, (%e : Re.Lv.is(l, E, env, _); h))

def fills.are(ls: List<&2, Ps.Lv>, i: Nat, xs: Cd.Val, -E: D.Env, -env: Fl.Val, +v: Cd.Val, +vs: Cd.Val, h: Re.Lvs.are(ls, E, env, xs), e: {Cd.Val.at(xs, i) == Some{Cd.Val.con{v, vs}} : Maybe<&2, Cd.Val>}) -> Re.Lvs.are(Ps.Lvs.fill(ls, i), E, env, xs):
  match ls i:
    case Nil{} _:
      h
    case Con{+l, +rest} 0n:
      Se.con.use(xs, l, rest, E, env, z => (@e: {Cd.Val.at(z, 0n) == Some{Cd.Val.con{v, vs}} : Maybe<&2, Cd.Val>} -> Re.Lvs.are(Con{Ps.Lv.fill(l), rest}, E, env, z)), h, y => ys => a => r => e2 =>
        (fill.at(l, E, env, y, v, vs, a, Tk.some.inj(Cd.Val, y, Cd.Val.con{v, vs}, e2)), r))(e)
    case Con{+l, +rest} 1n+(+j):
      Se.con.use(xs, l, rest, E, env, z => (@e: {Cd.Val.at(z, 1n+j) == Some{Cd.Val.con{v, vs}} : Maybe<&2, Cd.Val>} -> Re.Lvs.are(Con{l, Ps.Lvs.fill(rest, j)}, E, env, z)), h, y => ys => a => r => e2 => (a, fills.are(rest, j, ys, E, env, v, vs, r, e2)))(e)

# The instruction open
# --------------------

# there is code after it: the block made the list, or it has the list at run time
def Opens(l: Ps.Lv) -> Data:
  match l:
    case Ps.Lv.con{_, _, _}:
      Unit
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      Unit
    case _:
      Empty

# the levels of the head and the tail, and how many values the block has then
def Parts(l: Ps.Lv, +n: Nat) -> List<&2, Ps.Lv>:
  match l:
    case Ps.Lv.con{_, a, b}:
      [a, b]
    case l0:
      [Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(Ps.Lv.size(l0))}]

def Count(l: Ps.Lv, n: Nat) -> Nat:
  match l:
    case Ps.Lv.con{_, _, _}:
      n
    case _:
      2n+n

# no constant is a list with a value
def plain.form(v: Fl.Val, h: R.True(Re.Imm.is_plain(v)), f: {Fo.Form.con{} == Fo.flow.form(v) : Fo.Form}) -> Empty:
  match v:
    case Fl.Val.lab{_}:
      Tk.ft(Empty, Equal.cong(Fo.Form, Bool, z => is_con(z), Fo.Form.con{}, Fo.Form.lab{}, f))
    case Fl.Val.rfl{}:
      Tk.ft(Empty, Equal.cong(Fo.Form, Bool, z => is_con(z), Fo.Form.con{}, Fo.flow.form(Fl.Val.rfl{}), f))
    case Fl.Val.opq{}:
      Tk.ft(Empty, Equal.cong(Fo.Form, Bool, z => is_con(z), Fo.Form.con{}, Fo.flow.form(Fl.Val.opq{}), f))
    case Fl.Val.tup{_, _, _}:
      Tk.ff(Empty, h)
    case Fl.Val.ctor{_, _}:
      Tk.ff(Empty, h)
    case Fl.Val.nat{_}:
      Tk.ff(Empty, h)
    case Fl.Val.u32{_}:
      Tk.ff(Empty, h)
    case Fl.Val.word{_, _}:
      Tk.ff(Empty, h)
    case Fl.Val.odd{_}:
      Tk.ff(Empty, h)
    case Fl.Val.fun{_, _}:
      Tk.ft(Empty, Equal.cong(Fo.Form, Bool, z => is_con(z), Fo.Form.con{}, Fo.Form.fun{}, f))
    case Fl.Val.exp{_, _}:
      Tk.ft(Empty, Equal.cong(Fo.Form, Bool, z => is_con(z), Fo.Form.con{}, Fo.Form.exp{}, f))
    case Fl.Val.nil{}:
      Tk.ft(Empty, Equal.cong(Fo.Form, Bool, z => is_con(z), Fo.Form.con{}, Fo.flow.form(Fl.Val.nil{}), f))
    case Fl.Val.con{_, _}:
      Tk.ff(Empty, h)

def plain.con(v: Fl.Val, -y: Cd.Val, -w: Cd.Val, -ws: Cd.Val, h: R.True(Re.Imm.is_plain(v)), f: {Fo.form(y) == Fo.flow.form(v) : Fo.Form}, e: {y == Cd.Val.con{w, ws} : Cd.Val}) -> Empty:
  plain.form(v, h, (%e : {Fo.form(_) == Fo.flow.form(v) : Fo.Form}; f))

def loc.of(a: Fl.Atom, +E: D.Env, -env: Fl.Val, +y: Cd.Val, -w: Cd.Val, -ws: Cd.Val, i: Re.At.is(a, E, env, y), e: {y == Cd.Val.con{w, ws} : Cd.Val}) -> Ap.Loc(a):
  match a i:
    case Fl.Atom.loc{_} _:
      Unit{}
    case Fl.Atom.imm{+v} Tuple{d, h}:
      plain.con(v, y, w, ws, h, Fo.kind(v, E, y, V.val.imm(E, v, y, d)), e)

def opens.of(a: Fl.Atom, -n: Nat, h: Ap.Loc(a)) -> Opens(Ps.Lv.list{a, n}):
  match a:
    case Fl.Atom.loc{_}:
      Unit{}
    case Fl.Atom.imm{_}:
      h

# K's step, when the list has a head
def open.k(+a: Cd.Atom, +d: Cd.Code, -x: R.Cx, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, -y: Cd.Val, +v: Cd.Val, +vs: Cd.Val, st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step}, e: {y == Cd.Val.con{v, vs} : Cd.Val}) ->
  {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.next{Cd.State{d, Cd.Val.append(xs, Cd.Val.con{v, Cd.Val.con{vs, Cd.Val.nil{}}}), kf}} : Cd.Step}:
  Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}), Cd.Step.next{Cd.State{d, Cd.Val.snoc(Cd.Val.snoc(xs, v), vs), kf}}, Cd.Step.next{Cd.State{d, Cd.Val.append(xs, Cd.Val.con{v, Cd.Val.con{vs, Cd.Val.nil{}}}), kf}}, (%e : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(_, d, xs, kf) : Cd.Step}; st),
    Equal.cong(Cd.Val, Cd.Step, z => Cd.Step.next{Cd.State{d, z, kf}}, Cd.Val.snoc(Cd.Val.snoc(xs, v), vs), Cd.Val.append(xs, Cd.Val.con{v, Cd.Val.con{vs, Cd.Val.nil{}}}), Ap.two.eq(xs, v, vs)))

# the block opens the list b at run time. c2: the code after it
def open.run(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +b: Fl.Atom, +r: Nat, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +a1: Fl.Val, +b1: Fl.Val, +v: Cd.Val, +vs: Cd.Val, e2: {Fl.Atom.val(env, b) == Some{Fl.Val.con{a1, b1}} : Maybe<&2, Fl.Val>}, da: R.Is(D.Val.den(R.Cx.env(x), a1), v), db: R.Is(D.Val.den(R.Cx.env(x), b1), vs),
  t: R.P2(Bi.IsTerm(v), R.True(D.Val.is_long(Ps.Nat.less(r), vs))), st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.next{Cd.State{d, Cd.Val.append(xs, Cd.Val.con{v, Cd.Val.con{vs, Cd.Val.nil{}}}), kf}} : Cd.Step},
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Parts(Ps.Lv.list{b, r}, n)), 2n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.open{b, c}), env, fs}):
  match t:
    case Tuple{tv, tl}:
      +env2 = {Fl.Val.snoc(Fl.Val.snoc(env, a1), b1) : Fl.Val}
      +h = {k(env2)(Bi.here.next(d, Ps.Lvs.append(ls, Parts(Ps.Lv.list{b, r}, n)), 2n+n, g, x, n0, env2, fs, m, Cd.State{Cd.Code.open{a, d}, xs, kf}, Cd.Val.append(xs, Cd.Val.con{v, Cd.Val.con{vs, Cd.Val.nil{}}}), kf, le, e, st,
        Ap.two.are(ls, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(r)}, xs, v, vs, R.Cx.env(x), env, a1, b1, n, s, i, da, tv, (Op.last.is(Fl.Val.snoc(env, a1), b1, 1n+n, R.Cx.env(x), vs, Op.last.length(env, a1, n, s), db), tl)), Ap.two.length(env, a1, b1, n, s), b0)) :
          N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})}
      Sk.with.runs(c2, c => Fl.Code.open{b, c}, p, x, n0, q, env, fs, env2, fs, h,
        Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.open{b, c2}, env, fs}, Fl.State{c2, env2, fs}, open.step(b, c2, env, fs, Fs.Prog.blocks(p), a1, b1, e2), {==}, h))

# K has the empty list where it wants a head: no run of K goes wrong
def open.nil(+a: Cd.Atom, +d: Cd.Code, +x: R.Cx, real: N.Real(x), +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, -y: Cd.Val, -G: Type, e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step}, h: {y == Cd.Val.nil{} : Cd.Val}) -> G:
  Tk.ft(G, (%h : {R.Step.is_wrong(Cd.Step.open(_, d, xs, kf)) == False{} : Bool}; (%st : {R.Step.is_wrong(_) == False{} : Bool}; Sk.step.fine(x, real, m, Cd.State{Cd.Code.open{a, d}, xs, kf}, e))))

def open.cells(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +b: Fl.Atom, +r: Nat, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, b) == Some{u} : Maybe<&2, Fl.Val>}, ib: Re.At.is(b, R.Cx.env(x), env, y), lg: R.True(D.Val.is_long(r, y)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step}, h: Lst(u, R.Cx.env(x), y),
  k: @lo: Opens(Ps.Lv.list{b, r}) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Parts(Ps.Lv.list{b, r}, n)), 2n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.open{b, c}), env, fs}):
  match h:
    case Tuple{True{}, Tuple{+a1, Tuple{+b1, Tuple{+v, Tuple{+vs, Tuple{+eu, Tuple{+ey, Tuple{da, db}}}}}}}}:
      open.run(a, d, c2, b, r, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, a1, b1, v, vs, (%eu : {Fl.Atom.val(env, b) == Some{_} : Maybe<&2, Fl.Val>}; e2), da, db, less.long(r, v, vs, (%ey : R.True(D.Val.is_long(r, _)); lg)), open.k(a, d, x, xs, kf, y, v, vs, st, ey),
        k(opens.of(b, r, loc.of(b, R.Cx.env(x), env, y, v, vs, ib, ey))))
    case Tuple{False{}, Tuple{_, ey}}:
      open.nil(a, d, x, real, m, xs, kf, y, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.open{b, c}), env, fs}), e, st, ey)

def open.val(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +b: Fl.Atom, +r: Nat, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, ib: Re.At.is(b, R.Cx.env(x), env, y), lg: R.True(D.Val.is_long(r, y)), t: Bi.IsList(y), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step},
  h: Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Atom.val(env, b) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u), y))>,
  k: @lo: Opens(Ps.Lv.list{b, r}) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Parts(Ps.Lv.list{b, r}, n)), 2n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.open{b, c}), env, fs}):
  match h:
    case Tuple{+u, Tuple{e2, d1}}:
      open.cells(a, d, c2, b, r, p, x, real, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, u, e2, ib, lg, st, lists(u, R.Cx.env(x), y, d1, t), k)

# the block made the list itself
def open.made(+a: Cd.Atom, +d: Cd.Code, -c2: Fl.Code, +j: Nat, +la: Ps.Lv, +lb: Ps.Lv, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step},
  h: Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, vs => R.P3({y == Cd.Val.con{v, vs} : Cd.Val}, Re.Lv.is(la, R.Cx.env(x), env, v), Re.Lv.is(lb, R.Cx.env(x), env, vs))>>,
  k: @here: C.Here(d, Ps.Lvs.append(ls, [la, lb]), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs}):
  match h:
    case Tuple{+v, Tuple{+vs, Tuple{ey, Tuple{ia, ib}}}}:
      k(Bi.here.next(d, Ps.Lvs.append(ls, [la, lb]), n, g, x, n0, env, fs, m, Cd.State{Cd.Code.open{a, d}, xs, kf}, Cd.Val.append(xs, Cd.Val.con{v, Cd.Val.con{vs, Cd.Val.nil{}}}), kf, le, e, open.k(a, d, x, xs, kf, y, v, vs, st, ey),
        Se.append.are(ls, [la, lb], xs, Cd.Val.con{v, Cd.Val.con{vs, Cd.Val.nil{}}}, R.Cx.env(x), env, i, (ia, (ib, Unit{}))), s, b0))

def open.at(l: Ps.Lv, body: List<&2, Ps.Lv> -> Nat -> Fl.Code, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, t: Bi.IsList(y), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step}, h: Re.Lv.is(l, R.Cx.env(x), env, y),
  k: @lo: Opens(l) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Parts(l, n)), Count(l, n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{body(Parts(l, n))(Count(l, n)), env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Open.code(l, n, body), env, fs}):
  match l h:
    case Ps.Lv.con{+j, +la, +lb} Tuple{_, Tuple{_, w}}:
      open.made(a, d, body([la, lb])(n), j, la, lb, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, st, w, k(Unit{})(env))
    case Ps.Lv.list{+b, +r} Tuple{+ib, lg}:
      open.val(a, d, body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(r)}])(2n+n), b, r, p, x, real, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, ib, lg, t, st, Se.at.val(b, R.Cx.env(x), env, y, ib), k)
    case Ps.Lv.term{+b} Tuple{_, tt}:
      term.no(y, N.Runs(p, x, n0, q, Fl.State{C.Open.code(Ps.Lv.term{b}, n, body), env, fs}), tt, t)

# LEMMA. body: the code after the instruction, for the levels of the head and the tail
def open.right(body: List<&2, Ps.Lv> -> Nat -> Fl.Code, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +sa: K.Sh, +ea: {K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{sa} : Maybe<&2, K.Sh>}, +ka: R.True(K.Sh.is_list(Some{sa})),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.open{a, d}, ls, n, g, x, n0, env, fs), k: @lo: Opens(Ps.Atom.lv(ls, a)) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Parts(Ps.Atom.lv(ls, a), n)), Count(Ps.Atom.lv(ls, a), n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{body(Parts(Ps.Atom.lv(ls, a), n))(Count(Ps.Atom.lv(ls, a), n)), env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Open.code(Ps.Atom.lv(ls, a), n, body), env, fs}):
  En.here.use(Cd.Code.open{a, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Open.code(Ps.Atom.lv(ls, a), n, body), env, fs}), hr, m => xs => kf => le => e => i => s => b0 =>
    Bi.known.use(Ps.Atom.lv(ls, a), sa, Cd.Atom.val(R.Cx.defs(x), xs, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Open.code(Ps.Atom.lv(ls, a), n, body), env, fs}), Se.atom.known(a, ls, xs, R.Cx.env(x), env, sa, i, ea), y => e1 => q1 => i1 =>
      open.at(Ps.Atom.lv(ls, a), body, a, d, p, x, real, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, Se.level.list(Ps.Atom.lv(ls, a), R.Cx.env(x), env, y, sa, q1, ka, i1),
        Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, w => Cd.Step.open(w, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), i1, k)))

# The instruction more
# --------------------

# there is code for the way b: the list has a value (True), or it is empty
def Way(l: Ps.Lv, b: Bool) -> Data:
  match l b:
    case Ps.Lv.con{_, _, _} True{}:
      Unit
    case Ps.Lv.list{Fl.Atom.loc{_}, _} _:
      Unit
    case Ps.Lv.list{Fl.Atom.imm{_}, _} False{}:
      Unit
    case _ _:
      Empty

# the levels of the way where the list has a value
def atom.fills(a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, -kd: List<&2, Cd.Def>, -E: D.Env, -env: Fl.Val, -y: Cd.Val, +v: Cd.Val, +vs: Cd.Val, h: Re.Lvs.are(ls, E, env, xs), e: {Cd.Atom.val(kd, xs, a) == Some{y} : Maybe<&2, Cd.Val>}, ey: {y == Cd.Val.con{v, vs} : Cd.Val}) ->
  Re.Lvs.are(Ps.Atom.fill(ls, a), E, env, xs):
  match a:
    case Cd.Atom.loc{+j}:
      fills.are(ls, j, xs, E, env, v, vs, h, (%ey : {Cd.Val.at(xs, j) == Some{_} : Maybe<&2, Cd.Val>}; e))
    case Cd.Atom.lab{_}:
      h
    case Cd.Atom.rfl{}:
      h
    case Cd.Atom.opq{}:
      h
    case Cd.Atom.nil{}:
      h
    case Cd.Atom.glo{_}:
      h
    case Cd.Atom.bad{}:
      h

# K goes on where the list has a value, or where it is empty
def more.full(+a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, -g: Bool, +n0: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), -y: Cd.Val, e1: {Cd.Atom.val(R.Cx.defs(x), xs, a) == Some{y} : Maybe<&2, Cd.Val>}, st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step},
  +v: Cd.Val, +vs: Cd.Val, +ey: {y == Cd.Val.con{v, vs} : Cd.Val}) -> C.Here(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs):
  Bi.here.next(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs, m, Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}, xs, kf, le, e, (%ey : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(_, h1, m1, xs, kf) : Cd.Step}; st), atom.fills(a, ls, xs, R.Cx.defs(x), R.Cx.env(x), env, y, v, vs, i, e1, ey), s, b0)

def more.none(+a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, -g: Bool, +n0: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), -y: Cd.Val, st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step}, ey: {y == Cd.Val.nil{} : Cd.Val}) -> C.Here(m1, ls, n, g, x, n0, env, fs):
  Bi.here.next(m1, ls, n, g, x, n0, env, fs, m, Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}, xs, kf, le, e, (%ey : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(_, h1, m1, xs, kf) : Cd.Step}; st), i, s, b0)

# the block looks at the list at run time
def more.cells(-F: Type, facts: F, +a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +t: Nat, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +e1: {Cd.Atom.val(R.Cx.defs(x), xs, a) == Some{y} : Maybe<&2, Cd.Val>}, -u: Fl.Val, fl: @+bs: List<&2, Fl.Block> -> {Fl.State.step(bs, Fl.State{Fl.Code.more{Fl.Atom.loc{t}, hc, mc}, env, fs}) == Fl.Step.more(u, hc, mc, env, fs) : Fl.Step}, st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step}, h: Lst(u, R.Cx.env(x), y),
  kh: @facts: F -> @here: C.Here(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.more{Fl.Atom.loc{t}, ch, cm}), env, fs}):
  match h:
    case Tuple{True{}, Tuple{+a1, Tuple{+b1, Tuple{+v, Tuple{+vs, Tuple{+eu, Tuple{ey, _}}}}}}}:
      +r = {kh(facts)(more.full(a, h1, m1, p, x, ls, n, g, n0, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, st, v, vs, ey)) : N.Runs(p, x, n0, q, Fl.State{hc, env, fs})}
      Sk.or.first(hc, mc, ch => cm => Fl.Code.more{Fl.Atom.loc{t}, ch, cm}, p, x, n0, q, env, fs, env, fs, r, Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.more{Fl.Atom.loc{t}, hc, mc}, env, fs}, Fl.State{hc, env, fs},
        (%eu : {Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.more{Fl.Atom.loc{t}, hc, mc}, env, fs}) == Fl.Step.more(_, hc, mc, env, fs) : Fl.Step}; fl(Fs.Prog.blocks(p))), {==}, r))
    case Tuple{False{}, Tuple{+eu, ey}}:
      +r = {km(facts)(more.none(a, h1, m1, p, x, ls, n, g, n0, env, fs, m, xs, kf, le, e, i, s, b0, y, st, ey)) : N.Runs(p, x, n0, q, Fl.State{mc, env, fs})}
      Sk.or.second(hc, mc, ch => cm => Fl.Code.more{Fl.Atom.loc{t}, ch, cm}, p, x, n0, q, env, fs, env, fs, r, Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.more{Fl.Atom.loc{t}, hc, mc}, env, fs}, Fl.State{mc, env, fs},
        (%eu : {Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.more{Fl.Atom.loc{t}, hc, mc}, env, fs}) == Fl.Step.more(_, hc, mc, env, fs) : Fl.Step}; fl(Fs.Prog.blocks(p))), {==}, r))

def more.val(-F: Type, facts: F, +a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +t: Nat, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +e1: {Cd.Atom.val(R.Cx.defs(x), xs, a) == Some{y} : Maybe<&2, Cd.Val>}, ty: Bi.IsList(y), st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step}, h: Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Atom.val(env, Fl.Atom.loc{t}) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u), y))>,
  kh: @facts: F -> @here: C.Here(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.more{Fl.Atom.loc{t}, ch, cm}), env, fs}):
  match h:
    case Tuple{+u, Tuple{+e2, d1}}:
      more.cells(F, facts, a, h1, m1, hc, mc, t, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, u, bs => more.step(Fl.Atom.loc{t}, hc, mc, env, fs, bs, u, e2), st, lists(u, R.Cx.env(x), y, d1, ty), kh, km)

# the empty list is the only constant that is a list
def plain.nil(+v: Fl.Val, -E: D.Env, -y: Cd.Val, -G: Type, h: R.True(Re.Imm.is_plain(v)), c: Lst(v, E, y), f: @ey: {y == Cd.Val.nil{} : Cd.Val} -> G) -> G:
  match c:
    case Tuple{False{}, Tuple{_, ey}}:
      f(ey)
    case Tuple{True{}, Tuple{+a1, Tuple{+b1, Tuple{_, Tuple{_, Tuple{+eu, _}}}}}}:
      Tk.ff(G, (%eu : R.True(Re.Imm.is_plain(_)); h))

def more.imm(+v: Fl.Val, -F: Type, facts: F, +a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +e1: {Cd.Atom.val(R.Cx.defs(x), xs, a) == Some{y} : Maybe<&2, Cd.Val>}, ty: Bi.IsList(y), st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step}, i1: Re.At.is(Fl.Atom.imm{v}, R.Cx.env(x), env, y),
  km: @facts: F -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs}):
  match i1:
    case Tuple{+dv, pv}:
      plain.nil(v, R.Cx.env(x), y, N.Runs(p, x, n0, q, Fl.State{mc, env, fs}), pv, lists(v, R.Cx.env(x), y, V.val.imm(R.Cx.env(x), v, y, dv), ty), ey => km(facts)(more.none(a, h1, m1, p, x, ls, n, g, n0, env, fs, m, xs, kf, le, e, i, s, b0, y, st, ey)))

def more.at(l: Ps.Lv, -F: Type, facts: F, +a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +e1: {Cd.Atom.val(R.Cx.defs(x), xs, a) == Some{y} : Maybe<&2, Cd.Val>}, +ty: Bi.IsList(y), st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step}, h: Re.Lv.is(l, R.Cx.env(x), env, y),
  kh: @facts: F -> @lo: Way(l, True{}) -> @here: C.Here(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @lo: Way(l, False{}) -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.More.code(l, z => hc, z => mc), env, fs}):
  match l h:
    case Ps.Lv.con{+j, +la, +lb} Tuple{_, Tuple{_, Tuple{+v, Tuple{+vs, Tuple{ey, _}}}}}:
      kh(facts)(Unit{})(more.full(a, h1, m1, p, x, ls, n, g, n0, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, st, v, vs, ey))
    case Ps.Lv.list{Fl.Atom.loc{+t}, _} Tuple{ib, _}:
      more.val(F, facts, a, h1, m1, hc, mc, t, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, ty, st, Se.at.val(Fl.Atom.loc{t}, R.Cx.env(x), env, y, ib), f => kh(f)(Unit{}), f => km(f)(Unit{}))
    case Ps.Lv.list{Fl.Atom.imm{+v}, _} Tuple{ib, _}:
      more.imm(v, F, facts, a, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, ty, st, ib, f => km(f)(Unit{}))
    case Ps.Lv.term{+b} Tuple{_, tt}:
      term.no(y, N.Runs(p, x, n0, q, Fl.State{C.More.code(Ps.Lv.term{b}, z => hc, z => mc), env, fs}), tt, ty)

# LEMMA. hc, mc: the code for a list with a value, and for the empty list
def more.right(-F: Type, facts: F, +a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +sa: K.Sh, +ea: {K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{sa} : Maybe<&2, K.Sh>}, +ka: R.True(K.Sh.is_list(Some{sa})), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.more{a, h1, m1}, ls, n, g, x, n0, env, fs),
  kh: @facts: F -> @lo: Way(Ps.Atom.lv(ls, a), True{}) -> @here: C.Here(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @lo: Way(Ps.Atom.lv(ls, a), False{}) -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.More.code(Ps.Atom.lv(ls, a), z => hc, z => mc), env, fs}):
  En.here.use(Cd.Code.more{a, h1, m1}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.More.code(Ps.Atom.lv(ls, a), z => hc, z => mc), env, fs}), hr, m => xs => kf => le => e => i => s => b0 =>
    Bi.known.use(Ps.Atom.lv(ls, a), sa, Cd.Atom.val(R.Cx.defs(x), xs, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.More.code(Ps.Atom.lv(ls, a), z => hc, z => mc), env, fs}), Se.atom.known(a, ls, xs, R.Cx.env(x), env, sa, i, ea), y => e1 => q1 => i1 =>
      more.at(Ps.Atom.lv(ls, a), F, facts, a, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, Se.level.list(Ps.Atom.lv(ls, a), R.Cx.env(x), env, y, sa, q1, ka, i1),
        Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, w => Cd.Step.more(w, h1, m1, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), i1, kh, km)))

# The instruction cut
# -------------------

def knowns.use(-ms: List<&2, Ps.Lv>, -ss: List<&2, K.Sh>, -vs: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val, -G: Type, h: Se.Knowns(ms, ss, vs, E, env),
  f: @+ys: Cd.Val -> @+e: {vs == Some{ys} : Maybe<&2, Cd.Val>} -> @+q: {Re.Lvs.shs(ms) == ss : List<&2, K.Sh>} -> @+i: Re.Lvs.are(ms, E, env, ys) -> G) -> G:
  match h:
    case Tuple{+ys, Tuple{e, Tuple{q, i}}}:
      f(ys)(e)(q)(i)

# LEMMA. The block does nothing: K leaves out values
def cut.right(+as: List<&2, Cd.Atom>, +d: Cd.Code, -c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ss: List<&2, K.Sh>, +ea: {K.Atoms.shs(as, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{ss} : Maybe<&2, List<&2, K.Sh>>}, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.cut{as, d}, ls, n, g, x, n0, env, fs), k: @here: C.Here(d, Ps.Atoms.lvs(ls, as), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs}):
  En.here.use(Cd.Code.cut{as, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{c2, env, fs}), hr, m => xs => kf => le => e => i => s => b0 =>
    knowns.use(Ps.Atoms.lvs(ls, as), ss, Cd.Atom.vals(R.Cx.defs(x), xs, as), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{c2, env, fs}), Se.atoms.known(as, ls, xs, R.Cx.env(x), env, ss, i, ea), ys => ev => _ => j =>
      k(Bi.here.next(d, Ps.Atoms.lvs(ls, as), n, g, x, n0, env, fs, m, Cd.State{Cd.Code.cut{as, d}, xs, kf}, ys, kf, le, e,
        Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, vs => Cd.Step.next{Cd.State{d, vs, kf}}), Cd.Atom.vals(R.Cx.defs(x), xs, as), Some{ys}, ev), j, s, b0))))
