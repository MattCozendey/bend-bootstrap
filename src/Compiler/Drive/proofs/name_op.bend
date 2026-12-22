# Drive: an operation that builds a name
# ======================================
#
# The code binds the value of a name with one operation of Flow. The act is right when
# the operation gives a value that stands for what the name stands for, stored as the
# sort of the name says (Does).

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Naive/proofs/kit.bend as Nk
import ../../Naive/proofs/lin.bend as Li
import ../../shared/wasm/limits.bend as Lm
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as Tk
import ./tab_less.bend as L
import ./tab_names.bend as Tn
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./val_num.bend as Vn
import ./name_sort.bend as S
import ./name_pair.bend as N
import ./name_parts.bend as Pt

# States
# ------

def pop.ok(-u: Dr.Run, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -j: Nat, -tk: List<&2, Nat>, -sh: Bool, -no: Bool, -sl: Bool, -pl: Bool, -go: Bool, -ev: Maybe<&2, List<&2, Dr.Sym>>, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat,
  h: R.StOk(Dr.St{u, fs, t, Dr.Mode{Con{j, tk}, sh, no, sl, pl, go, ev}}, x, env, r, n)) -> R.StOk(Dr.St{u, fs, t, Dr.Mode{tk, sh, no, sl, pl, go, ev}}, x, env, r, n):
  match h:
    case (a, (b, (c, (d, ((_, ts), e))))):
      (a, (b, (c, (d, (ts, e)))))

# the first task is done
def done.ok(s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +t: Dr.Tab, +env2: Fl.Val, +p: D.Rho(), g: R.Grown(r, p), k: R.TabOk(t, x, env2, p)) -> R.StOk(Dr.St.done(s, t), x, env2, p, n):
  match s:
    case Dr.St{+u, +fs, +t0, Dr.Mode{Nil{}, +sh, +no, +sl, +pl, +go, +ev}}:
      T.st.names(Dr.St{u, fs, t0, Dr.Mode{Nil{}, sh, no, sl, pl, go, ev}}, x, env, r, n, h, t, env2, p, g, k)
    case Dr.St{+u, +fs, +t0, Dr.Mode{Con{+j, +tk}, +sh, +no, +sl, +pl, +go, +ev}}:
      pop.ok(u, fs, t, j, tk, sh, no, sl, pl, go, ev, x, env2, p, n, T.st.names(Dr.St{u, fs, t0, Dr.Mode{Con{j, tk}, sh, no, sl, pl, go, ev}}, x, env, r, n, h, t, env2, p, g, k))

def tab.of(s: Dr.St, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, h: R.StOk(s, x, env, r, n)) -> R.TabOk(Dr.St.tab(s), x, env, r):
  match s:
    case Dr.St{+u, +fs, +t, Dr.Mode{+tk, +sh, +no, +sl, +pl, +go, +ev}}:
      (a, _) = h
      a

# Memory
# ------

def ever.none(x: R.Cx) -> R.Ever(x, 0n):
  match x:
    case R.Cx{_, _, +w0, _, _, _}:
      (0n, (True{}, (w0, ({==}, {==}))))

def ever.less(+x: R.Cx, +w: Nat, +v: Nat, h: R.Ever(x, w), l: Li.Le(v, w)) -> R.Ever(x, v):
  (n, h1) = h
  (first, h2) = h1
  (+u, h3) = h2
  (a, le) = h3
  (n, (first, (u, (a, Li.lin([v, w, u], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{2n}}, {==}, (l, le, {==}))))))

def gt.of(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> Li.Le(1n+b, a):
  match a:
    case 0n:
      match b:
        case 0n:
          Equal.sym(Bool, True{}, False{}, h)
        case 1n+bp:
          Equal.sym(Bool, True{}, False{}, h)
    case 1n+ap:
      match b:
        case 0n:
          Li.le.zero(ap)
        case 1n+bp:
          gt.of(ap, bp, h)

# a Nat that no word holds is larger than one that fits
def fits.gt(le: Bool, +n: Nat, +a: Nat, e: {Nat.is_le(n, a) == le : Bool}, h: {Nt.Nat.fits(a) == True{} : Bool}, g: {Nt.Nat.fits(n) == False{} : Bool}) -> Li.Le(1n+a, n):
  match le:
    case True{}:
      K.ft(Li.Le(1n+a, n), Equal.trans(Bool, True{}, Nt.Nat.fits(n), False{}, Equal.sym(Bool, Nt.Nat.fits(n), True{}, Lm.fits.le(n, a, e, h)), g))
    case False{}:
      gt.of(n, a, e)

def double.add(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), Nk.add_succ(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, k => 2n+k, Nat.double(p), Nat.add(p, p), double.add(p))

def double.two(+n: Nat) -> Li.Le(Nat.add(n, n), Nat.double(n)):
  %double.add(n) : Li.Le(_, Nat.double(n))
  Tn.le.refl(Nat.double(n))

def ever.big(fits: Bool, +n: Nat, +x: R.Cx, +i: Nat, +m: Nat, f: R.Few(Nt.Number.nat{n}, x, i), l: R.True(Nat.is_lt(i, m)), sh: {Nt.Nat.fits(Nat.double(m)) == True{} : Bool}, e: {Nt.Nat.fits(n) == fits : Bool}) -> R.Ever(x, Fs.Nat.words(fits, n)):
  match fits:
    case True{}:
      ever.none(x)
    case False{}:
      (+w, f1) = f
      (a, le) = f1
      ever.less(x, w, n, a, Li.lin([n, Nat.double(n), w, Nat.double(i), Nat.double(m)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}],
        Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (le, (S.double.lt(i, m, l), (fits.gt(Nat.is_le(n, Nat.double(m)), n, Nat.double(m), {==}, sh, e), (double.two(n), {==}))))))

# a Nat with the name i, in a table of the m names that is short, was held when no word
# holds it
def ever.nat(+n: Nat, +x: R.Cx, +i: Nat, +m: Nat, f: R.Few(Nt.Number.nat{n}, x, i), l: R.True(Nat.is_lt(i, m)), sh: {Nt.Nat.fits(Nat.double(m)) == True{} : Bool}) -> R.Ever(x, Fs.Nat.words(Nt.Nat.fits(n), n)):
  ever.big(Nt.Nat.fits(n), n, x, i, m, f, l, sh, {==})

# What an operation gives
# -----------------------

# the value w is stored as the sort so says of v
def Stores(so: Dr.Sort, -v: Cd.Val, -w: Fl.Val) -> Data:
  match so:
    case Dr.Sort.num{_}:
      Sigma<&2, &2, Nt.Number, z => R.P2({v == D.K.num(z) : Cd.Val}, {w == Fl.Number.val(z) : Fl.Val})>
    case _:
      Unit

# the value w is one of the constants that nd picks
def Picks(nd: Dr.Node, -w: Fl.Val) -> Data:
  match nd:
    case Dr.Node.pick{_, _, _, Dr.Sym.imm{x}, Dr.Sym.imm{y}}:
      Sigma<&2, &2, Bool, c => {w == R.Val.pick(c, x, y) : Fl.Val}>
    case _:
      Unit

# the words of the number that o makes, when no word holds it
def Op.words(+o: Fl.Op, +env: Fl.Val) -> Nat:
  Fs.State.words(Fl.State{Fl.Code.op{o, Fl.Code.stuck{}}, env, Nil{}})

# o gives a value for a name of the node nd and the sort so, which stands for v
def Does(+o: Fl.Op, nd: Dr.Node, so: Dr.Sort, -x: R.Cx, +env: Fl.Val, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, w => R.P6(R.True(Fl.Op.is_fine(o, env)), {Fl.Op.run(o, env) == Some{w} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), w), v), Stores(so, v, w), Picks(nd, w), R.Ever(x, Op.words(o, env)))>

# The new table
# -------------

def env.last(env: Fl.Val, -w: Fl.Val) -> {Fl.Val.at(Fl.Val.snoc(env, w), Fl.Val.length(env)) == Some{w} : Maybe<&2, Fl.Val>}:
  match env:
    case Fl.Val.con{_, b}:
      env.last(b, w)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def stored.new(so: Dr.Sort, -j: Nat, -x: R.Cx, -i: Nat, -env: Fl.Val, -env2: Fl.Val, -v: Cd.Val, -w: Fl.Val, l: {Fl.Val.at(env2, j) == Some{w} : Maybe<&2, Fl.Val>}, h: R.Sorted(so, None{}, x, i, env, v), g: Stores(so, v, w)) -> R.Sorted(so, Some{Fl.Atom.loc{j}}, x, i, env2, v):
  match so:
    case Dr.Sort.num{+t}:
      match h:
        case (+z, (+e, (k, (_, f)))):
          match g:
            case (+y, (e2, s)):
              (z, (e, (k, (Equal.trans(Maybe<&2, Fl.Val>, Fl.Val.at(env2, j), Some{w}, Some{Fl.Number.val(z)}, l,
                (%V.num.one(y, z, Equal.trans(Cd.Val, D.K.num(y), v, D.K.num(z), Equal.sym(Cd.Val, v, D.K.num(y), e2), e)) : {Some{w} == Some{Fl.Number.val(_)} : Maybe<&2, Fl.Val>}; Equal.cong(Fl.Val, Maybe<&2, Fl.Val>, a => Some{a}, w, Fl.Number.val(y), s))), f))))
    case Dr.Sort.data{}:
      h
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}

def picked.new(nd: Dr.Node, -j: Nat, -env2: Fl.Val, -w: Fl.Val, l: {Fl.Val.at(env2, j) == Some{w} : Maybe<&2, Fl.Val>}, h: Picks(nd, w)) -> R.Picked(Some{Fl.Atom.loc{j}}, nd, env2):
  match nd:
    case Dr.Node.pick{+o, +a, +b, Dr.Sym.imm{+x}, Dr.Sym.imm{+y}}:
      match h:
        case (+c, e):
          (c, (%e : {Fl.Val.at(env2, j) == Some{_} : Maybe<&2, Fl.Val>}; l))
    case Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.nam{_}}:
      Unit{}
    case Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.con{_, _}}:
      Unit{}
    case Dr.Node.pick{_, _, _, Dr.Sym.nam{_}, _}:
      Unit{}
    case Dr.Node.pick{_, _, _, Dr.Sym.con{_, _}, _}:
      Unit{}
    case Dr.Node.any{}:
      Unit{}
    case Dr.Node.tup{_, _, _}:
      Unit{}
    case Dr.Node.row{_}:
      Unit{}
    case Dr.Node.ctor{_, _}:
      Unit{}
    case Dr.Node.norm{_}:
      Unit{}
    case Dr.Node.view{_, _}:
      Unit{}
    case Dr.Node.two{_, _, _}:
      Unit{}
    case Dr.Node.fun{_, _, _}:
      Unit{}
    case Dr.Node.pap{_, _, _}:
      Unit{}
    case Dr.Node.exp{_, _}:
      Unit{}
    case Dr.Node.part{_, _, _}:
      Unit{}
    case Dr.Node.rest{_, _}:
      Unit{}
    case Dr.Node.tail{_, _, _}:
      Unit{}
    case Dr.Node.open{_}:
      Unit{}
    case Dr.Node.prim{_, _, _}:
      Unit{}

# the entry of a name that is built with the next value w
def entry.new(+nd: Dr.Node, +so: Dr.Sort, +x: R.Cx, +i: Nat, +env: Fl.Val, +r: D.Rho(), +v: Cd.Val, +w: Fl.Val, c: R.True(Ks.Val.is_clean(v)), dw: R.Is(D.Val.den(R.Cx.env(x), w), v), k: R.Known(nd, R.Cx.env(x), env, r, v), g: R.Sorted(so, None{}, x, i, env, v),
  st: Stores(so, v, w), pk: Picks(nd, w)) -> R.EntOk(Dr.Ent{Some{Fl.Atom.loc{Fl.Val.length(env)}}, nd, so, None{}}, x, i, Fl.Val.snoc(env, w), r, v):
  +l = {env.last(env, w) : {Fl.Val.at(Fl.Val.snoc(env, w), Fl.Val.length(env)) == Some{w} : Maybe<&2, Fl.Val>}}
  +m = {Tk.snoc.more(env, w) : Tk.More(env, Fl.Val.snoc(env, w))}
  (c, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(Fl.Val.snoc(env, w), Fl.Val.length(env)), Some{w}, l) : R.Is(D.Vals.den(_, R.Cx.env(x)), v); dw),
    (Tn.known.grow(nd, R.Cx.env(x), env, Fl.Val.snoc(env, w), m, r, r, L.less.refl(r), v, k),
      (stored.new(so, Fl.Val.length(env), x, i, env, Fl.Val.snoc(env, w), v, w, l, g, st), (Unit{}, picked.new(nd, Fl.Val.length(env), Fl.Val.snoc(env, w), w, l, pk))))))

# the name i is at the next value
def put.ok(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +i: Nat, +w: Fl.Val, +nd: Dr.Node, +so: Dr.Sort, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v),
  k: R.EntOk(Dr.Ent{Some{Fl.Atom.loc{Fl.Val.length(env)}}, nd, so, None{}}, x, i, Fl.Val.snoc(env, w), r, v)) -> R.TabOk(Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent{Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, nd, so, None{}})), x, Fl.Val.snoc(env, w), r):
  match t:
    case Dr.Tab{+es, +m, +n}:
      match h:
        case (_, (_, (e, _))):
          %Equal.sym(Nat, n, Fl.Val.length(env), e) : R.TabOk(Dr.Tab.bind(Dr.Tab.set(Dr.Tab{es, m, n}, i, Dr.Ent{Some{Fl.Atom.loc{_}}, nd, so, None{}})), x, Fl.Val.snoc(env, w), r)
          T.tab.set(Dr.Tab.bind(Dr.Tab{es, m, n}), x, Fl.Val.snoc(env, w), r, T.tab.bind(Dr.Tab{es, m, n}, x, env, r, h, w), i, Dr.Ent{Some{Fl.Atom.loc{Fl.Val.length(env)}}, nd, so, None{}}, v, hi, k)

# The act
# -------

# Flow's step of an operation
def op.ran(+o: Fl.Op, +env: Fl.Val, +w: Fl.Val, f: R.True(Fl.Op.is_fine(o, env)), e: {Fl.Op.run(o, env) == Some{w} : Maybe<&2, Fl.Val>}) -> {R.Bind.ran(Dr.Bind.op{o}, env) == R.Ran.ok{Fl.Val.snoc(env, w)} : R.Ran}:
  %Equal.sym(Bool, Fl.Op.is_fine(o, env), True{}, f) : {R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.op{o, Fl.Code.stuck{}}, env, Nil{}})) == R.Ran.ok{Fl.Val.snoc(env, w)} : R.Ran}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Op.run(o, env), Some{w}, e) : {R.Ran.step(Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, v), Nil{}}})) == R.Ran.ok{Fl.Val.snoc(env, w)} : R.Ran}
  {==}

def built.act(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +nd: Dr.Node, +so: Dr.Sort, -up: Maybe<&2, Nat>, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), he: R.EntOk(Dr.Ent{None{}, nd, so, up}, x, i, env, r, v),
  +o: Fl.Op, d: Does(o, nd, so, x, env, v)) -> R.Act.is(Dr.Act.bind{Dr.Bind.op{o}, Dr.St.done(s, Dr.Tab.bind(Dr.Tab.set(Dr.St.tab(s), i, Dr.Ent{Some{Fl.Atom.loc{Dr.Tab.vals(Dr.St.tab(s))}}, nd, so, None{}})))}, x, env):
  match he:
    case (c, (_, (k, (g, _)))):
      match d:
        case (+w, (f, (e, (dw, (st, (pk, ev)))))):
          +t = Dr.St.tab(s)
          +ht = {tab.of(s, x, env, r, n, h) : R.TabOk(t, x, env, r)}
          +t2 = Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent{Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, nd, so, None{}}))
          ((%Equal.sym(R.Ran, R.Bind.ran(Dr.Bind.op{o}, env), R.Ran.ok{Fl.Val.snoc(env, w)}, op.ran(o, env, w, f, e)) : R.Ran.is(_, x, Dr.St.done(s, t2));
            (r, (n, done.ok(s, x, env, r, n, h, t2, Fl.Val.snoc(env, w), r, N.grown.refl(r), put.ok(t, x, env, r, ht, i, w, nd, so, v, hi, entry.new(nd, so, x, i, env, r, v, w, c, dw, k, g, st, pk)))))), ev)

# the operation o builds the name i, whose entry is that of the node nd
def built.ok(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v),
  q: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, nd, so, up} : Dr.Ent}, he: R.EntOk(Dr.Ent{None{}, nd, so, up}, x, i, env, r, v), +o: Fl.Op, d: Does(o, nd, so, x, env, v)) -> R.Act.is(Dr.St.built(s, Dr.St.tab(s), i, nd, o), x, env):
  +t = Dr.St.tab(s)
  %Equal.sym(Dr.Ent, Dr.Tab.at(t, i), Dr.Ent{None{}, nd, so, up}, q) :
    R.Act.is(Dr.Act.bind{Dr.Bind.op{o}, Dr.St.done(s, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent{Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, nd, Dr.Ent.sort(_), None{}})))}, x, env)
  built.act(s, x, env, r, n, h, i, nd, so, up, v, hi, he, o, d)

# another name must be built first
def task.ok(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +j: Nat, k: R.Named(r, j)) -> R.Act.is(Dr.Act.step{Dr.St.task(s, j)}, x, env):
  (r, (n, T.st.task(s, x, env, r, n, h, j, k)))

# mk makes an operation from the atoms g of the symbols ss
def got.ok(g: Dr.Got, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +q: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, nd, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, nd, so, up}, x, i, env, r, v), mk: List<&2, Fl.Atom> -> Fl.Op, -ss: List<&2, Dr.Sym>, -xs: Cd.Val, e: {Dr.Tab.atoms(Dr.St.tab(s), ss) == g : Dr.Got}, a: T.Got.is(g, x, env, r, xs),
  f: @+as: List<&2, Fl.Atom> -> @+e: {Dr.Tab.atoms(Dr.St.tab(s), ss) == Dr.Got.ok{as} : Dr.Got} -> @+a: Sigma<&2, &2, Fl.Val, vs => R.Atoms.are(R.Cx.env(x), env, as, vs, xs)> -> @+t: R.True(Ks.Val.are_terms(xs)) -> Does(mk(as), nd, so, x, env, v)) ->
  R.Act.is(Dr.St.build.got(g, s, i, nd, mk), x, env):
  match g:
    case Dr.Got.ok{+as}:
      match a:
        case (b, t):
          built.ok(s, x, env, r, n, h, i, nd, so, up, v, hi, q, he, mk(as), f(as, e, b, t))
    case Dr.Got.miss{+j}:
      task.ok(s, x, env, r, n, h, j, a)
    case Dr.Got.no{}:
      Unit{}

# Values at atoms
# ---------------

def is_nil(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      True{}
    case _:
      False{}

def nil.con(-G: Type, -y: Cd.Val, -ys: Cd.Val, h: R.Is(Some{Cd.Val.nil{}}, Cd.Val.con{y, ys})) -> G:
  K.ft(G, Equal.cong(Cd.Val, Bool, v => is_nil(v), Cd.Val.nil{}, Cd.Val.con{y, ys}, K.some.inj(Cd.Val, Cd.Val.nil{}, Cd.Val.con{y, ys}, h)))

# the values ys are at the atoms as
def Spread(-as: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, -ys: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, vs => R.Atoms.are(E, env, as, vs, ys)>

# the value y is at the first one of the atoms as, and ys at the others
def Cons(-as: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, -y: Cd.Val, -ys: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Atom, a => Sigma<&2, &2, List<&2, Fl.Atom>, bs => Sigma<&2, &2, Fl.Val, w =>
    R.P4({as == Con{a, bs} : List<&2, Fl.Atom>}, {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, w), y), Spread(bs, E, env, ys))>>>

def con.two(m: Maybe<&2, Cd.Val>, k: Maybe<&2, Cd.Val>, +a: Fl.Atom, +bs: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, +y: Cd.Val, +ys: Cd.Val, +w: Fl.Val, +us: Fl.Val, em: {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, ek: {Fl.Atom.vals(env, bs) == Some{us} : Maybe<&2, Fl.Val>},
  dm: {D.Val.den(E, w) == m : Maybe<&2, Cd.Val>}, dk: {D.Val.den(E, us) == k : Maybe<&2, Cd.Val>}, h: R.Is(Cd.Atom.vals.con(m, k), Cd.Val.con{y, ys})) -> Cons(Con{a, bs}, E, env, y, ys):
  match m k:
    case Some{+z} Some{+zs}:
      +e = {K.some.inj(Cd.Val, Cd.Val.con{z, zs}, Cd.Val.con{y, ys}, h) : {Cd.Val.con{z, zs} == Cd.Val.con{y, ys} : Cd.Val}}
      (a, (bs, (w, ({==}, (em, ((%Pt.con.hd(z, y, zs, ys, e) : R.Is(D.Val.den(E, w), _); dm), (us, (ek, (%Pt.con.tl(z, y, zs, ys, e) : R.Is(D.Val.den(E, us), _); dk)))))))))
    case Some{+z} None{}:
      K.no.use(Cons(Con{a, bs}, E, env, y, ys), Cd.Val.con{y, ys}, h)
    case None{} +k0:
      K.no.use(Cons(Con{a, bs}, E, env, y, ys), Cd.Val.con{y, ys}, h)

def con.at(m: Maybe<&2, Fl.Val>, k: Maybe<&2, Fl.Val>, +a: Fl.Atom, +bs: List<&2, Fl.Atom>, +E: D.Env, -env: Fl.Val, +y: Cd.Val, +ys: Cd.Val, +vs: Fl.Val, em: {Fl.Atom.val(env, a) == m : Maybe<&2, Fl.Val>}, ek: {Fl.Atom.vals(env, bs) == k : Maybe<&2, Fl.Val>},
  e: {Fl.Atom.vals.con(m, k) == Some{vs} : Maybe<&2, Fl.Val>}, h: R.Is(D.Val.den(E, vs), Cd.Val.con{y, ys})) -> Cons(Con{a, bs}, E, env, y, ys):
  match m k:
    case Some{+w} Some{+us}:
      con.two(D.Val.den(E, w), D.Val.den(E, us), a, bs, E, env, y, ys, w, us, em, ek, {==}, {==}, (%Equal.sym(Fl.Val, Fl.Val.con{w, us}, vs, K.some.inj(Fl.Val, Fl.Val.con{w, us}, vs, e)) : R.Is(D.Val.den(E, _), Cd.Val.con{y, ys}); h))
    case Some{+w} None{}:
      K.none.some(Fl.Val, Cons(Con{a, bs}, E, env, y, ys), vs, e)
    case None{} +k0:
      K.none.some(Fl.Val, Cons(Con{a, bs}, E, env, y, ys), vs, e)

def atoms.con(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, +y: Cd.Val, +ys: Cd.Val, h: Spread(as, E, env, Cd.Val.con{y, ys})) -> Cons(as, E, env, y, ys):
  match as:
    case Nil{}:
      match h:
        case (+vs, (e, d)):
          nil.con(Cons(Nil{}, E, env, y, ys), y, ys, (%Equal.sym(Fl.Val, Fl.Val.nil{}, vs, K.some.inj(Fl.Val, Fl.Val.nil{}, vs, e)) : R.Is(D.Val.den(E, _), Cd.Val.con{y, ys}); d))
    case Con{+a, +bs}:
      match h:
        case (+vs, (e, d)):
          con.at(Fl.Atom.val(env, a), Fl.Atom.vals(env, bs), a, bs, E, env, y, ys, vs, {==}, {==}, e, d)

def con.nil(m: Maybe<&2, Cd.Val>, k: Maybe<&2, Cd.Val>, -G: Type, h: R.Is(Cd.Atom.vals.con(m, k), Cd.Val.nil{})) -> G:
  match m k:
    case Some{+z} Some{+zs}:
      K.ff(G, Equal.cong(Cd.Val, Bool, v => is_nil(v), Cd.Val.con{z, zs}, Cd.Val.nil{}, K.some.inj(Cd.Val, Cd.Val.con{z, zs}, Cd.Val.nil{}, h)))
    case Some{+z} None{}:
      K.no.use(G, Cd.Val.nil{}, h)
    case None{} +k0:
      K.no.use(G, Cd.Val.nil{}, h)

def nil.at(m: Maybe<&2, Fl.Val>, k: Maybe<&2, Fl.Val>, -a: Fl.Atom, -bs: List<&2, Fl.Atom>, +E: D.Env, +vs: Fl.Val, e: {Fl.Atom.vals.con(m, k) == Some{vs} : Maybe<&2, Fl.Val>}, h: R.Is(D.Val.den(E, vs), Cd.Val.nil{})) -> {Con{a, bs} == Nil{} : List<&2, Fl.Atom>}:
  match m k:
    case Some{+w} Some{+us}:
      con.nil(D.Val.den(E, w), D.Val.den(E, us), {Con{a, bs} == Nil{} : List<&2, Fl.Atom>}, (%Equal.sym(Fl.Val, Fl.Val.con{w, us}, vs, K.some.inj(Fl.Val, Fl.Val.con{w, us}, vs, e)) : R.Is(D.Val.den(E, _), Cd.Val.nil{}); h))
    case Some{+w} None{}:
      K.none.some(Fl.Val, {Con{a, bs} == Nil{} : List<&2, Fl.Atom>}, vs, e)
    case None{} +k0:
      K.none.some(Fl.Val, {Con{a, bs} == Nil{} : List<&2, Fl.Atom>}, vs, e)

def atoms.nil(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, h: Spread(as, E, env, Cd.Val.nil{})) -> {as == Nil{} : List<&2, Fl.Atom>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +bs}:
      match h:
        case (+vs, (e, d)):
          nil.at(Fl.Atom.val(env, a), Fl.Atom.vals(env, bs), a, bs, E, vs, e, d)
