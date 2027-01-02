# Drive: the plain version of a block starts right
# ================================================
#
# When a number is of another kind than the optimizer took, or a constructor has another
# number of fields, a block goes back to its start, in its plain version. That one gets the
# same values at the same place of K, and has a smaller rank.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as Tk
import ./tab_nat.bend as Tn
import ./val_kit.bend as Vk
import ./val_den.bend as Vd
import ./run.bend as N
import ./run_spec.bend as W
import ./run_kit.bend as Kt
import ./code_kit.bend as Ki
import ./tab_less.bend as L
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./world_rounds.bend as Wr
import ./step_place.bend as Pl
import ./plain_tab.bend as Pt
import ../../../Shared/proofs/split.bend as By

# Its values
# ----------

# the levels from 1 + i on have the values that those from i on have in a list without its
# first value
def levels.shift(n: Nat, +i: Nat, +a: Fl.Val, +b: Fl.Val) -> {Fl.Atom.vals(Fl.Val.con{a, b}, Dr.Levels.of(n, 1n+i)) == Fl.Atom.vals(b, Dr.Levels.of(n, i)) : Maybe<&2, Fl.Val>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Maybe<&2, Fl.Val>, Maybe<&2, Fl.Val>, z => Fl.Atom.vals.con(Fl.Val.at(b, i), z), Fl.Atom.vals(Fl.Val.con{a, b}, Dr.Levels.of(p, 2n+i)), Fl.Atom.vals(b, Dr.Levels.of(p, 1n+i)), levels.shift(p, 1n+i, a, b))

def First(-v: Fl.Val, -vs: Fl.Val) -> Data:
  {Fl.Atom.vals(Fl.Val.append(v, vs), Dr.Levels.of(Fl.Val.length(v), 0n)) == Some{v} : Maybe<&2, Fl.Val>}

# the first levels name the values v, with which the block started
def first.vals(v: Fl.Val, +vs: Fl.Val, +E: D.Env, +ys: Cd.Val, +d: R.Is(D.Val.den(E, v), ys), +t: R.True(Ks.Val.are_terms(ys))) -> First(v, vs):
  match v:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Vk.con.use(D.Val.den(E, a), D.Val.den(E, b), z => @t: R.True(Ks.Val.are_terms(z)) -> First(v, vs), ys, d,
        y => z => i => j => h => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(Fl.Val.con{a, Fl.Val.append(b, vs)}, Dr.Levels.of(Fl.Val.length(b), 1n)), Fl.Atom.vals(Fl.Val.append(b, vs), Dr.Levels.of(Fl.Val.length(b), 0n)), levels.shift(Fl.Val.length(b), 0n, a, Fl.Val.append(b, vs))) : {Fl.Atom.vals.con(Some{a}, _) == Some{Fl.Val.con{a, b}} : Maybe<&2, Fl.Val>}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(Fl.Val.append(b, vs), Dr.Levels.of(Fl.Val.length(b), 0n)), Some{b}, first.vals(b, vs, E, z, j, Vk.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), h))) : {Fl.Atom.vals.con(Some{a}, _) == Some{Fl.Val.con{a, b}} : Maybe<&2, Fl.Val>}; {==}))(t)
    case Fl.Val.lab{+k}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.rfl{}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.opq{}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.tup{+q, +a, +b}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.ctor{+k, +as}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.nat{+n}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.u32{+n}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.word{+n, +w}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.odd{+k}:
      Vk.no.use(First(v, vs), ys, d)
    case Fl.Val.fun{+f, +as}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})
    case Fl.Val.exp{+f, +as}:
      Vd.no.list(First(v, vs), v, E, ys, d, t, {==})

# Its template
# ------------

def plain.way(w: Fl.Way, b: Dr.Body, -t2: Dr.Tab, -sl: Bool) -> {R.Tpl.way(Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl})) == Fl.Way.run{} : Fl.Way}:
  match w b:
    case Fl.Way.frame{} Dr.Body.go{_, _, _, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.fun{_, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.pap{_, _, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.args{_, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.frs{_}:
      {==}
    case Fl.Way.run{} _:
      {==}
    case Fl.Way.fun{_} _:
      {==}
    case Fl.Way.exp{} _:
      {==}

# but for what it does not know of the values, it is
def Bare(w: Fl.Way, b: Dr.Body) -> Dr.Body:
  match w b:
    case Fl.Way.frame{} Dr.Body.go{c, e, fs, _}:
      Dr.Body.go{c, e, fs, 0n}
    case _ b0:
      b0

def bare(w: Fl.Way, b: Dr.Body, t2: Dr.Tab) -> Dr.Tpl:
  Dr.Tpl{Fl.Way.run{}, Bare(w, b), t2, True{}}

def plain.is(w: Fl.Way, b: Dr.Body, -t2: Dr.Tab, -sl: Bool) -> {bare(w, b, Dr.Tab.plain(t2)) == Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl}) : Dr.Tpl}:
  match w b:
    case Fl.Way.frame{} Dr.Body.go{_, _, _, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.fun{_, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.pap{_, _, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.args{_, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.frs{_}:
      {==}
    case Fl.Way.run{} _:
      {==}
    case Fl.Way.fun{_} _:
      {==}
    case Fl.Way.exp{} _:
      {==}

# no names are among the first 0 ones
def first.none(+es: Dr.Ix, m: Nat) -> {Dr.Ents.first(es, m, 0n, 0n) == Nil{} : List<&2, Dr.Sym>}:
  match m:
    case 0n:
      {==}
    case 1n+(+i):
      {\{Some: \{Fl.Atom.loc: +j => By.bool(Bool.and(Nat.is_le(0n, j), Nat.is_lt(j, 0n)), b => @e: {b == False{} : Bool} -> {Dr.First.if(b, i, Dr.Ents.first(es, i, 0n, 0n)) == Nil{} : List<&2, Dr.Sym>}, e => Tk.ft({Con{Dr.Sym.nam{i}, Dr.Ents.first(es, i, 0n, 0n)} == Nil{} : List<&2, Dr.Sym>}, e), e => first.none(es, i))(By.nat(j, j2 => {Bool.and(Nat.is_le(0n, j2), Nat.is_lt(j2, 0n)) == False{} : Bool}, {==}, _ => {==})); \{Fl.Atom.imm: _ => first.none(es, i); \{}}}; \{None: first.none(es, i); \{}}} : @at2: Maybe<&2, Fl.Atom> -> {Dr.First.con(at2, i, 0n, 0n, Dr.Ents.first(es, i, 0n, 0n)) == Nil{} : List<&2, Dr.Sym>}}(Dr.Ent.place.of(Dr.Ix.get(es, i)))

def le.same(-a: Nat, +b: Nat, e: {a == b : Nat}) -> Tn.Le(a, b):
  %Equal.sym(Nat, a, b, e) : Tn.Le(_, b)
  Tn.le.refl(b)

# only a body go asks which way the values came
def fun.words(ys: Maybe<&2, Cd.Val>, -w: Fl.Way, -f: Cd.Code, -vs: List<&2, Dr.Sym>, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -kf: List<&2, Cd.Frame>) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.fun{f, vs}, t, kd, kf) == D.Tpl.words.of(ys, w, Dr.Body.fun{f, vs}, t, kd, kf) : Nat}:
  match ys:
    case Some{_}:
      {==}
    case None{}:
      {==}

def pap.words(ys: Maybe<&2, Cd.Val>, -w: Fl.Way, -k: List<&2, Word(8n)>, -d: Bool, -l: Dr.Sym, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -kf: List<&2, Cd.Frame>) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.pap{k, d, l}, t, kd, kf) == D.Tpl.words.of(ys, w, Dr.Body.pap{k, d, l}, t, kd, kf) : Nat}:
  match ys:
    case Some{_}:
      {==}
    case None{}:
      {==}

def args.words(ys: Maybe<&2, Cd.Val>, -w: Fl.Way, -k: List<&2, Word(8n)>, -l: Dr.Sym, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -kf: List<&2, Cd.Frame>) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.args{k, l}, t, kd, kf) == D.Tpl.words.of(ys, w, Dr.Body.args{k, l}, t, kd, kf) : Nat}:
  match ys:
    case Some{_}:
      {==}
    case None{}:
      {==}

def frs.words(ys: Maybe<&2, Cd.Val>, -w: Fl.Way, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -kf: List<&2, Cd.Frame>) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.frs{fs}, t, kd, kf) == D.Tpl.words.of(ys, w, Dr.Body.frs{fs}, t, kd, kf) : Nat}:
  match ys:
    case Some{_}:
      {==}
    case None{}:
      {==}

def body.words(+ys: Maybe<&2, Cd.Val>, +w: Fl.Way, b: Dr.Body, +t: Dr.Tab, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, h: {T.Way.is_first(w) == False{} : Bool}) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, b, t, kd, kf) == D.Tpl.words.of(ys, w, b, t, kd, kf) : Nat}:
  match b:
    case Dr.Body.fun{f, vs}:
      fun.words(ys, w, f, vs, t, kd, kf)
    case Dr.Body.pap{k, d, l}:
      pap.words(ys, w, k, d, l, t, kd, kf)
    case Dr.Body.args{k, l}:
      args.words(ys, w, k, l, t, kd, kf)
    case Dr.Body.frs{+fs}:
      frs.words(ys, w, fs, t, kd, kf)
    case Dr.Body.go{+c, +e, +fs, +n}:
      By.maybe(Cd.Val, ys, ys2 => {D.Tpl.words.of(ys2, Fl.Way.run{}, Dr.Body.go{c, e, fs, n}, t, kd, kf) == D.Tpl.words.of(ys2, w, Dr.Body.go{c, e, fs, n}, t, kd, kf) : Nat}, {==}, +xs => (+p = {D.Tab.eval(kd, t, D.Rho.of(xs)) : D.Rho()}; Equal.cong(List<&2, Dr.Sym>, Nat, z => Nat.add(D.Maybe.words(D.Syms.den(kd, p, z), True{}), D.Frames.words(D.Frs.den(kd, p, fs, kf))), Dr.Tab.first(t, Fl.Way.run{}, n), Dr.Tab.first(t, w, n), {\{Fl.Way.run: _ => h2 => {==}; \{Fl.Way.fun: _ => \{Dr.Tab: _ => _ => _ => h2 => {==}; \{}}; \{Fl.Way.exp: \{Dr.Tab: _ => _ => _ => h2 => {==}; \{}}; \{Fl.Way.frame: +t0 => h2 => Tk.ft({Dr.Tab.first(t0, Fl.Way.run{}, n) == Dr.Tab.first(t0, Fl.Way.frame{}, n) : List<&2, Dr.Sym>}, h2); \{}}}}} : @w2: Fl.Way -> @t2: Dr.Tab -> @h2: {T.Way.is_first(w2) == False{} : Bool} -> {Dr.Tab.first(t2, Fl.Way.run{}, n) == Dr.Tab.first(t2, w2, n) : List<&2, Dr.Sym>}}(w, t, h))))

# it needs at most as many words
def bare.words(w: Fl.Way, b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>) ->
  Tn.Le(D.Tpl.words(bare(w, b, t2), E, env, kf), D.Tpl.words(Dr.Tpl{w, b, t2, sl}, E, env, kf)):
  match w b:
    case Fl.Way.frame{} Dr.Body.go{+c, +e, +fs, +n}:
      {\{None: _ => {==}; \{Some: +xs => \{Dr.Tab: +es => +m => +k2 => (+p = {D.Tab.eval(D.Env.defs(E), Dr.Tab{es, m, k2}, D.Rho.of(xs)) : D.Rho()}; +a = D.Maybe.words(D.Syms.den(D.Env.defs(E), p, Dr.Ents.first(es, m, 1n, 1n+n)), True{}); +b2 = D.Frames.words(D.Frs.den(D.Env.defs(E), p, fs, kf)); %Equal.sym(List<&2, Dr.Sym>, Dr.Ents.first(es, m, 0n, 0n), Nil{}, first.none(es, m)) : Tn.Le(Nat.add(D.Maybe.words(D.Syms.den(D.Env.defs(E), p, _), True{}), b2), Nat.add(a, b2)); Tn.le.add(0n, a, b2, b2, Tn.le.zero(a), Tn.le.refl(b2))); \{}}; \{}}} : @ys2: Maybe<&2, Cd.Val> -> @t3: Dr.Tab -> Tn.Le(D.Tpl.words.of(ys2, Fl.Way.run{}, Dr.Body.go{c, e, fs, 0n}, t3, D.Env.defs(E), kf), D.Tpl.words.of(ys2, Fl.Way.frame{}, Dr.Body.go{c, e, fs, n}, t3, D.Env.defs(E), kf))}(D.Val.den(E, env), t2)
    case Fl.Way.frame{} Dr.Body.fun{+f, +vs}:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), w, b, t2, D.Env.defs(E), kf),
        fun.words(D.Val.den(E, env), w, f, vs, t2, D.Env.defs(E), kf))
    case Fl.Way.frame{} Dr.Body.pap{+k, +d, +l}:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), w, b, t2, D.Env.defs(E), kf),
        pap.words(D.Val.den(E, env), w, k, d, l, t2, D.Env.defs(E), kf))
    case Fl.Way.frame{} Dr.Body.args{+k, +l}:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), w, b, t2, D.Env.defs(E), kf),
        args.words(D.Val.den(E, env), w, k, l, t2, D.Env.defs(E), kf))
    case Fl.Way.frame{} Dr.Body.frs{+fs}:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), w, b, t2, D.Env.defs(E), kf),
        frs.words(D.Val.den(E, env), w, fs, t2, D.Env.defs(E), kf))
    case Fl.Way.run{} +b0:
      Tn.le.refl(D.Tpl.words.of(D.Val.den(E, env), w, b0, t2, D.Env.defs(E), kf))
    case Fl.Way.fun{+d} +b0:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b0, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), w, b0, t2, D.Env.defs(E), kf), body.words(D.Val.den(E, env), w, b0, t2, D.Env.defs(E), kf, {==}))
    case Fl.Way.exp{} +b0:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b0, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), w, b0, t2, D.Env.defs(E), kf), body.words(D.Val.den(E, env), w, b0, t2, D.Env.defs(E), kf, {==}))

# the blocks of a world have the numbers from lo on
def find.from(td: List<&2, Dr.Todo>, +v: Nat, +lo: Nat, +u: Nat, +t: Dr.Tpl, +d: R.True(W.Todos.go_down(td, v, lo)), e: {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}) -> R.True(Nat.is_le(lo, u)):
  match td:
    case Nil{}:
      Ki.none.some(Dr.Tpl, R.True(Nat.is_le(lo, u)), t, e)
    case Con{Dr.Todo{+v2, +t2}, +rest}:
      +d2 = {Tk.and.r(Nat.is_eq(v, 1n+v2), W.Todos.go_down(rest, v2, lo), d) : R.True(W.Todos.go_down(rest, v2, lo))}
      {\{True: e3 => q2 => ih2 => (%G.nat.eq(v2, u, q2) : R.True(Nat.is_le(lo, _)); Wr.down.le(rest, v2, lo, d2)); \{False: e3 => q2 => ih2 => ih2(e3); \{}}} : @b2: Bool -> @e3: {W.Todos.find.if(b2, t2, z => W.Todos.find(rest, u)) == Some{t} : Maybe<&2, Dr.Tpl>} -> @q2: {Nat.is_eq(v2, u) == b2 : Bool} -> @ih2: (@e3: {W.Todos.find(rest, u) == Some{t} : Maybe<&2, Dr.Tpl>} -> R.True(Nat.is_le(lo, u))) -> R.True(Nat.is_le(lo, u))}(Nat.is_eq(v2, u), e, {==}, e2 => find.from(rest, v2, lo, u, t, d2, e2))

# Its rank
# --------

# the block u of cx is not the first one of the calls of a def
def Later.on(-cx: Dr.Ctx, -u: Nat) -> Data:
  Sigma<&2, &2, Nat, lo => R.P2(R.True(W.Ctx.after(cx, lo)), R.True(Nat.is_le(lo, u)))>

def called.not(cx: Dr.Ctx, u: Nat, -x: R.Cx, -n: Nat, h: Later.on(cx, u)) -> N.Called(Fl.Way.run{}, Dr.Ctx.fn(cx, u), x, n):
  match cx u h:
    case Dr.Ctx{Nt.Home.def{Nt.Side.call{}, +k}, _, _} 0n Tuple{lo, q}:
      match lo q:
        case 0n Tuple{a, _}:
          Tk.ff(N.Called(Fl.Way.run{}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, x, n), a)
        case 1n+_ Tuple{_, b}:
          Tk.ff(N.Called(Fl.Way.run{}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, x, n), b)
    case Dr.Ctx{Nt.Home.def{Nt.Side.call{}, _}, _, _} 1n+_ _:
      Unit{}
    case Dr.Ctx{Nt.Home.def{Nt.Side.value{}, _}, _, _} _ _:
      Unit{}
    case Dr.Ctx{Nt.Home.def{Nt.Side.tree{}, _}, _, _} _ _:
      Unit{}
    case Dr.Ctx{Nt.Home.rt{}, _, _} _ _:
      Unit{}

def fn.rank(cx: Dr.Ctx, u: Nat, h: Later.on(cx, u)) -> {N.Fn.rank(Dr.Ctx.fn(cx, u)) == 0n : Nat}:
  match cx u h:
    case Dr.Ctx{Nt.Home.def{Nt.Side.call{}, +k}, _, _} 0n Tuple{lo, q}:
      match lo q:
        case 0n Tuple{a, _}:
          Tk.ff({N.Fn.rank(Nt.Fn.def{Nt.Side.call{}, k, 0n}) == 0n : Nat}, a)
        case 1n+_ Tuple{_, b}:
          Tk.ff({N.Fn.rank(Nt.Fn.def{Nt.Side.call{}, k, 0n}) == 0n : Nat}, b)
    case Dr.Ctx{Nt.Home.def{Nt.Side.call{}, _}, _, _} 1n+_ _:
      {==}
    case Dr.Ctx{Nt.Home.def{Nt.Side.value{}, _}, _, _} _ _:
      {==}
    case Dr.Ctx{Nt.Home.def{Nt.Side.tree{}, _}, _, _} _ _:
      {==}
    case Dr.Ctx{Nt.Home.rt{}, _, _} _ _:
      {==}

# at the same place of K, a block of a smaller rank comes later
def later.same(+n: Nat, +q: Nat, +r: Nat, h: R.True(Nat.is_lt(r, q))) -> R.True(N.Later(n, n, q, r)):
  By.bool(Nat.is_lt(n, n), a => R.True(Bool.or(a, Bool.and(Nat.is_eq(n, n), Nat.is_lt(r, q)))), {==}, Tk.and.i(Nat.is_eq(n, n), Nat.is_lt(r, q), F.nat.same(n), h))

# the jump back: g is the block, of the template t, and u its plain version. env0: the values
# with which g started, which are the first ones of env
def plain.end(t: Dr.Tpl, +cx: Dr.Ctx, +x: R.Cx, +u: Nat, +g: Nt.Fn, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +l: Later.on(cx, u), +own: W.Own(R.Cx.env(x), Dr.Ctx.fn(cx, u), Dr.Tpl.plain(t)), +start: R.Starts(t, x, env0, fs),
  takes: R.True(N.Stack.takes(R.Cx.env(x), fs, False{})), more: T.Longer(env0, env), pl: {R.Cx.plain(x) == T.Tpl.has_plain(t) : Bool}, yes: R.True(R.Cx.plain(x))) ->
  N.End.right(Fl.State{Dr.Plain.code(cx, u, t), env, fs}, x, R.Cx.start(x), N.Rank.of(g, t)):
  match t start more:
    case Dr.Tpl{+w, +b, +t2, +sl} Tuple{_, Tuple{a, Tuple{_, Tuple{+ys, Tuple{+d, _}}}}} Tuple{+vs, +e}:
      +E = {R.Cx.env(x) : D.Env}
      +kf = {R.Cx.frames(x) : List<&2, Cd.Frame>}
      +f = {Dr.Ctx.fn(cx, u) : Nt.Fn}
      Ki.p2.use(R.True(Ks.Val.are_terms(ys)), {Fl.Val.length(env0) == Dr.Tab.vals(t2) : Nat}, N.End.right(Fl.State{Dr.Plain.code(cx, u, t), env, fs}, x, R.Cx.start(x), N.Rank.of(g, t)),
        Pl.fits(t, D.Fit.terms{}, E, env0, kf, ys, R.Cx.at(x, R.Cx.start(x)), d, a),
        tt => n => (env0, (
          (%Equal.sym(Fl.Val, env, Fl.Val.append(env0, vs), e) : {Fl.Atom.vals(_, Dr.Levels.of(Dr.Tab.vals(t2), 0n)) == Some{env0} : Maybe<&2, Fl.Val>};
            %n : {Fl.Atom.vals(Fl.Val.append(env0, vs), Dr.Levels.of(_, 0n)) == Some{env0} : Maybe<&2, Fl.Val>};
            first.vals(env0, vs, E, ys, d, tt)),
          (Dr.Tpl.plain(t), (R.Cx.start(x), (kf, (plain.way(w, b, t2, sl),
            (By.bool(sl, sl2 => @h: R.True(Dr.Plain.fits(sl2, Dr.Tab.vals(t2))) -> R.True(N.Later(R.Cx.start(x), R.Cx.start(x), N.Rank.of(g, Dr.Tpl{w, b, t2, sl2}), N.Rank.of(f, Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl2})))), h => Tk.ff(R.True(N.Later(R.Cx.start(x), R.Cx.start(x), N.Rank.of(g, Dr.Tpl{w, b, t2, True{}}), N.Rank.of(f, Dr.Tpl.plain(Dr.Tpl{w, b, t2, True{}})))), h), h => (%Equal.sym(Nat, N.Rank.of(f, Dr.Tpl.plain(Dr.Tpl{w, b, t2, False{}})), 0n, {\{Fl.Way.frame: \{Dr.Body.go: _ => _ => _ => _ => (%Equal.sym(Nat, N.Fn.rank(f), 0n, fn.rank(cx, u, l)) : {Nat.add(_, 0n) == 0n : Nat}; {==}); \{Dr.Body.fun: _ => _ => (%Equal.sym(Nat, N.Fn.rank(f), 0n, fn.rank(cx, u, l)) : {Nat.add(_, 0n) == 0n : Nat}; {==}); \{Dr.Body.pap: _ => _ => _ => (%Equal.sym(Nat, N.Fn.rank(f), 0n, fn.rank(cx, u, l)) : {Nat.add(_, 0n) == 0n : Nat}; {==}); \{Dr.Body.args: _ => _ => (%Equal.sym(Nat, N.Fn.rank(f), 0n, fn.rank(cx, u, l)) : {Nat.add(_, 0n) == 0n : Nat}; {==}); \{Dr.Body.frs: _ => (%Equal.sym(Nat, N.Fn.rank(f), 0n, fn.rank(cx, u, l)) : {Nat.add(_, 0n) == 0n : Nat}; {==}); \{}}}}}}; \{Fl.Way.run: _ => (%Equal.sym(Nat, N.Fn.rank(f), 0n, fn.rank(cx, u, l)) : {Nat.add(_, 0n) == 0n : Nat}; {==}); \{Fl.Way.fun: _ => _ => (%Equal.sym(Nat, N.Fn.rank(f), 0n, fn.rank(cx, u, l)) : {Nat.add(_, 0n) == 0n : Nat}; {==}); \{Fl.Way.exp: _ => (%Equal.sym(Nat, N.Fn.rank(f), 0n, fn.rank(cx, u, l)) : {Nat.add(_, 0n) == 0n : Nat}; {==}); \{}}}}} : @w2: Fl.Way -> @b2: Dr.Body -> {N.Rank.of(f, Dr.Tpl.plain(Dr.Tpl{w2, b2, t2, False{}})) == 0n : Nat}}(w, b)) : R.True(N.Later(R.Cx.start(x), R.Cx.start(x), N.Rank.of(g, Dr.Tpl{w, b, t2, False{}}), _)); later.same(R.Cx.start(x), N.Rank.of(g, Dr.Tpl{w, b, t2, False{}}), 0n, {\{Zero: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Succ: _ => _ => {==}; \{}}} : @a2: Nat -> @b3: Nat -> R.True(Nat.is_lt(0n, Nat.add(a2, Nat.add(b3, 1n))))}(N.Way.rank(w), N.Fn.rank(g)))))((%pl : R.True(_); yes)),
              {\{Tuple: o1 => \{Tuple: o2 => \{Tuple: _ => o4 => \{Tuple: s1 => \{Tuple: +a3 => \{Tuple: h3 => v => (+E = {R.Cx.env(x) : D.Env}; +n4 = {R.Cx.start(x) : Nat}; +kf2 = {R.Cx.frames(x) : List<&2, Cd.Frame>}; +t3 = {Dr.Tpl{w, b, t2, sl} : Dr.Tpl}; +t1 = {Dr.Tpl.plain(t3) : Dr.Tpl}; (o1, ( (%Equal.sym(Bool, N.Fn.gives(E, f), False{}, o4) : N.Below(E, _, fs, kf2); (s1, takes)), ((%Equal.sym(D.Fit, D.Fn.gets(E, f), D.Fit.terms{}, o2) : N.Place(_, t1, x, n4, env0, kf2); (((%plain.is(w, b, t2, sl) : L.StepIs(D.Tpl.pos(_, E, env0, kf2), R.Cx.at(x, n4)); Pt.pos.plain(D.Val.den(E, env0), D.Fit.terms{}, Bare(w, b), t2, D.Env.defs(E), env0, kf2, R.Cx.at(x, n4), (%{\{Fl.Way.frame: \{Dr.Body.go: +c2 => +e2 => +fs2 => +n2 => By.maybe(Cd.Val, D.Val.den(E, env0), ys2 => {D.Tpl.pos.of(ys2, D.Fit.terms{}, Dr.Body.go{c2, e2, fs2, n2}, t2, D.Env.defs(E), env0, kf2) == D.Tpl.pos.of(ys2, D.Fit.terms{}, Dr.Body.go{c2, e2, fs2, 0n}, t2, D.Env.defs(E), env0, kf2) : Maybe<&2, Cd.Step>}, {==}, _ => {==}); \{Dr.Body.fun: _ => _ => {==}; \{Dr.Body.pap: _ => _ => _ => {==}; \{Dr.Body.args: _ => _ => {==}; \{Dr.Body.frs: _ => {==}; \{}}}}}}; \{Fl.Way.run: _ => {==}; \{Fl.Way.fun: _ => _ => {==}; \{Fl.Way.exp: _ => {==}; \{}}}}} : @w22: Fl.Way -> @b22: Dr.Body -> {D.Tpl.pos(Dr.Tpl{w22, b22, t2, sl}, E, env0, kf2) == D.Tpl.pos(bare(w22, b22, t2), E, env0, kf2) : Maybe<&2, Cd.Step>}}(w, b) : L.StepIs(_, R.Cx.at(x, n4)); a3))), (Kt.held.le(x, n4, 4n, D.Tpl.words(t1, E, env0, kf2), D.Tpl.words(t3, E, env0, kf2), {\{Dr.Tab: +es => +m => +n3 => h2 => (%plain.is(w, b, Dr.Tab{es, m, n3}, sl) : Tn.Le(D.Tpl.words(_, E, env0, kf2), D.Tpl.words(Dr.Tpl{w, b, Dr.Tab{es, m, n3}, sl}, E, env0, kf2)); %Equal.sym(Nat, D.Tpl.words(bare(w, b, Dr.Tab.plain(Dr.Tab{es, m, n3})), E, env0, kf2), D.Tpl.words(bare(w, b, Dr.Tab{es, m, n3}), E, env0, kf2), Pt.words.plain(D.Val.den(E, env0), Fl.Way.run{}, Bare(w, b), es, m, n3, D.Env.defs(E), kf2, Pt.pos.right(D.Val.den(E, env0), D.Fit.start(D.Fit.terms{}, w), b, es, m, n3, D.Env.defs(E), env0, kf2, R.Cx.at(x, n4), h2))) : Tn.Le(_, D.Tpl.words(Dr.Tpl{w, b, Dr.Tab{es, m, n3}, sl}, E, env0, kf2)); bare.words(w, b, Dr.Tab{es, m, n3}, sl, E, env0, kf2)); \{}} : @t22: Dr.Tab -> @h2: L.StepIs(D.Tpl.pos(Dr.Tpl{w, b, t22, sl}, E, env0, kf2), R.Cx.at(x, n4)) -> Tn.Le(D.Tpl.words(Dr.Tpl.plain(Dr.Tpl{w, b, t22, sl}), E, env0, kf2), D.Tpl.words(Dr.Tpl{w, b, t22, sl}, E, env0, kf2))}(t2, a3), h3), v)) : N.Place(D.Fit.terms{}, t1, x, n4, env0, kf2))), (%Equal.sym(Fl.Way, R.Tpl.way(t1), Fl.Way.run{}, plain.way(w, b, t2, sl)) : N.Called(_, f, x, n4); called.not(cx, u, x, R.Cx.start(x), l)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @own2: W.Own(R.Cx.env(x), f, Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl})) -> @start2: R.Starts(Dr.Tpl{w, b, t2, sl}, x, env0, fs) -> N.Begins(f, Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl}), x, R.Cx.start(x), env0, fs, R.Cx.frames(x))}(own, start)))))))))
