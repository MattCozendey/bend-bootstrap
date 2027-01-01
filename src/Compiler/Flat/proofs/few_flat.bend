# flat: Flat makes few blocks, with the labels of the naive code
# ===============================================================
#
# When a naive code names only labels of xs (Code.only), so do its plain blocks; and it has
# at most one block for each frame, function and thunk (Code.funs), and the first one.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Levels/impl.bend as Lv
import ../../Levels/proofs/all.bend as La
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Fa
import ./few_names.bend as N
import ./few_emit.bend as E
import ./few_select.bend as S
import ../../Flow/proofs/view.bend as Fv
import ../../Code/proofs/view.bend as Cv
import ../../../Shared/proofs/nums.bend as Nu

# The labels of naive codes
# -------------------------

def Atom.only(a: Cd.Atom, +xs: N.Keys()) -> Data:
  match a:
    case Cd.Atom.lab{+k}:
      N.In(xs, k)
    case _:
      Unit

# the atom a and P: an atom that is no label says nothing
def And(a: Cd.Atom, +xs: N.Keys(), P: Data) -> Data:
  match a:
    case Cd.Atom.lab{+k}:
      K.P2(N.In(xs, k), P)
    case _:
      P

def Ands(as: List<&2, Cd.Atom>, +xs: N.Keys(), P: Data) -> Data:
  match as:
    case Nil{}:
      P
    case Con{a, rest}:
      And(a, xs, Ands(rest, xs, P))

def Val.only(v: Cd.Val, +xs: N.Keys()) -> Data:
  match v:
    case Cd.Val.lab{+k}:
      N.In(xs, k)
    case Cd.Val.tup{_, a, b}:
      K.P2(Val.only(a, xs), Val.only(b, xs))
    case _:
      Unit

def Code.only(c: Cd.Code, +xs: N.Keys()) -> Data:
  match c:
    case Cd.Code.ret{a}:
      Atom.only(a, xs)
    case Cd.Code.lit{v}:
      Val.only(v, xs)
    case Cd.Code.eval{a}:
      Atom.only(a, xs)
    case Cd.Code.app{_, f, x}:
      And(f, xs, Atom.only(x, xs))
    case Cd.Code.apply{_, f, p}:
      And(f, xs, Atom.only(p, xs))
    case Cd.Code.min{a, b}:
      And(a, xs, Atom.only(b, xs))
    case Cd.Code.call{_, as}:
      Ands(as, xs, Unit)
    case Cd.Code.jump{_}:
      Unit
    case Cd.Code.push{f, as, d}:
      Ands(as, xs, K.P2(Code.only(f, xs), Code.only(d, xs)))
    case Cd.Code.clo{_, f, as, d}:
      Ands(as, xs, K.P2(Code.only(f, xs), Code.only(d, xs)))
    case Cd.Code.exp{f, as, d}:
      Ands(as, xs, K.P2(Code.only(f, xs), Code.only(d, xs)))
    case Cd.Code.tup{_, a, b, d}:
      And(a, xs, And(b, xs, Code.only(d, xs)))
    case Cd.Code.con{a, b, d}:
      And(a, xs, And(b, xs, Code.only(d, xs)))
    case Cd.Code.pap{_, _, a, d}:
      And(a, xs, Code.only(d, xs))
    case Cd.Code.open{a, d}:
      And(a, xs, Code.only(d, xs))
    case Cd.Code.split{_, a, d}:
      And(a, xs, Code.only(d, xs))
    case Cd.Code.unpair{a, d}:
      K.P2(S.Quans(xs), And(a, xs, Code.only(d, xs)))
    case Cd.Code.data{a, d}:
      And(a, xs, Code.only(d, xs))
    case Cd.Code.rfl{a, d}:
      And(a, xs, Code.only(d, xs))
    case Cd.Code.cut{as, d}:
      Ands(as, xs, Code.only(d, xs))
    case Cd.Code.mat{a, +k, h, m}:
      And(a, xs, K.P2(N.In(xs, k), K.P2(Code.only(h, xs), Code.only(m, xs))))
    case Cd.Code.case{a, +k, _, h, m}:
      And(a, xs, K.P2(N.In(xs, k), K.P2(S.Arm.only(k, xs), K.P2(Code.only(h, xs), Code.only(m, xs)))))
    case Cd.Code.more{a, h, m}:
      And(a, xs, K.P2(Code.only(h, xs), Code.only(m, xs)))
    case Cd.Code.stuck{}:
      Unit

# how many frames, functions and thunks c has
def Code.funs(c: Cd.Code) -> Nat:
  match c:
    case Cd.Code.push{f, _, d}:
      1n+Nat.add(Code.funs(f), Code.funs(d))
    case Cd.Code.clo{_, f, _, d}:
      1n+Nat.add(Code.funs(f), Code.funs(d))
    case Cd.Code.exp{f, _, d}:
      1n+Nat.add(Code.funs(f), Code.funs(d))
    case Cd.Code.tup{_, _, _, d}:
      Code.funs(d)
    case Cd.Code.con{_, _, d}:
      Code.funs(d)
    case Cd.Code.pap{_, _, _, d}:
      Code.funs(d)
    case Cd.Code.open{_, d}:
      Code.funs(d)
    case Cd.Code.split{_, _, d}:
      Code.funs(d)
    case Cd.Code.unpair{_, d}:
      Code.funs(d)
    case Cd.Code.data{_, d}:
      Code.funs(d)
    case Cd.Code.rfl{_, d}:
      Code.funs(d)
    case Cd.Code.cut{_, d}:
      Code.funs(d)
    case Cd.Code.mat{_, _, h, m}:
      Nat.add(Code.funs(h), Code.funs(m))
    case Cd.Code.case{_, _, _, h, m}:
      Nat.add(Code.funs(h), Code.funs(m))
    case Cd.Code.more{_, h, m}:
      Nat.add(Code.funs(h), Code.funs(m))
    case _:
      0n

def and.fst(a: Cd.Atom, -xs: N.Keys(), -P: Data, h: And(a, xs, P)) -> Atom.only(a, xs):
  Cv.atom.at.f(1n, Data, a, u => Atom.only(u, xs), _ => Unit, u => R => And(u, xs, P) -> R, _ => _ => Unit{}, {==}, +k => h0 => K.p2.fst(N.In(xs, k), P, h0))(h)

def and.snd(a: Cd.Atom, -xs: N.Keys(), -P: Data, h: And(a, xs, P)) -> P:
  Cv.atom.at.f(1n, Data, a, u => And(u, xs, P), _ => P, _ => R => R -> P, _ => h0 => h0, {==}, +k => h0 => K.p2.snd(N.In(xs, k), P, h0))(h)

def ands.fst(as: List<&2, Cd.Atom>, -xs: N.Keys(), -P: Data, +h: Ands(as, xs, P)) -> Ands(as, xs, Unit):
  match as:
    case Nil{}:
      Unit{}
    case Con{head, +tail}:
      Cv.atom.at.f(1n, Type, head, u => And(u, xs, Ands(tail, xs, P)) -> And(u, xs, Ands(tail, xs, Unit)),
        _ => Ands(tail, xs, P) -> Ands(tail, xs, Unit), _ => R => R,
        _ => h0 => ands.fst(tail, xs, P, h0), {==},
        +k => +h0 => (K.p2.fst(N.In(xs, k), Ands(tail, xs, P), h0), ands.fst(tail, xs, P, K.p2.snd(N.In(xs, k), Ands(tail, xs, P), h0))))(h)

def ands.snd(as: List<&2, Cd.Atom>, -xs: N.Keys(), -P: Data, h: Ands(as, xs, P)) -> P:
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      ands.snd(rest, xs, P, and.snd(a, xs, Ands(rest, xs, P), h))

# Environments
# ------------

def Sym.only(s: Fa.Sym, +xs: N.Keys()) -> Data:
  match s:
    case Fa.Sym.atom{a}:
      S.Atom.only(a, xs)
    case Fa.Sym.list{_, a, b}:
      K.P2(Sym.only(a, xs), Sym.only(b, xs))

def Env.only(env: Fa.Env(), +xs: N.Keys()) -> Data:
  La.Levels.all(Fa.Sym, s => Sym.only(s, xs), env)

def at(s: Fa.Sym, -xs: N.Keys(), h: Sym.only(s, xs)) -> S.Atom.only(Fa.Sym.at(s), xs):
  match s:
    case Fa.Sym.atom{_}:
      h
    case Fa.Sym.list{_, _, _}:
      Unit{}

def sym(+env: Fa.Env(), a: Cd.Atom, -xs: N.Keys(), h: Env.only(env, xs), g: Atom.only(a, xs)) -> Sym.only(Fa.Env.sym(env, a), xs):
  Cv.atom.at.f2(0n, 1n, Data, a, u => Sym.only(Fa.Env.sym(env, u), xs), _ => Unit, u => R => Atom.only(u, xs) -> R, _ => _ => Unit{}, {==},
    +i => _ => La.at(Fa.Sym, s => Sym.only(s, xs), env, i, Fa.Sym.imm(Fl.Val.nil{}), Unit{}, h),
    _ => g0 => g0)(g)

def atom(+env: Fa.Env(), +a: Cd.Atom, -xs: N.Keys(), h: Env.only(env, xs), g: Atom.only(a, xs)) -> S.Atom.only(Fa.Atom.flat(env, a), xs):
  at(Fa.Env.sym(env, a), xs, sym(env, a, xs, h, g))

def atoms(+env: Fa.Env(), as: List<&2, Cd.Atom>, -xs: N.Keys(), +h: Env.only(env, xs), +g: Ands(as, xs, Unit)) -> S.Atoms.only(Fa.Atoms.flat(env, as), xs):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      (atom(env, a, xs, h, and.fst(a, xs, Ands(rest, xs, Unit), g)), atoms(env, rest, xs, h, and.snd(a, xs, Ands(rest, xs, Unit), g)))

def push(+env: Fa.Env(), +s: Fa.Sym, -xs: N.Keys(), h: Env.only(env, xs), g: Sym.only(s, xs)) -> Env.only(Fa.Env.push(env, s), xs):
  La.push(Fa.Sym, s1 => Sym.only(s1, xs), env, s, g, h)

def levels(n: Nat, +i: Nat, +env: Fa.Env(), -xs: N.Keys(), h: Env.only(env, xs)) -> Env.only(Fa.Env.levels(n, i, env), xs):
  match n:
    case 0n:
      h
    case 1n+p:
      levels(p, 1n+i, Fa.Env.level(env, i), xs, push(env, Fa.Sym.atom{Fl.Atom.loc{i}}, xs, h, Unit{}))

def with(as: List<&2, Fl.Atom>, +env: Fa.Env(), -xs: N.Keys(), g: S.Atoms.only(as, xs), h: Env.only(env, xs)) -> Env.only(Fa.Env.with(as, env), xs):
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      (i, j) = g
      with(rest, Fa.Env.push(env, Fa.Sym.atom{a}), xs, j, push(env, Fa.Sym.atom{a}, xs, h, i))

def env.of(+as: List<&2, Fl.Atom>, -xs: N.Keys(), g: S.Atoms.only(as, xs)) -> Env.only(Fa.Env.of(as), xs):
  with(as, Lv.Levels.none(Fa.Sym), xs, g, {==})

def cut(as: List<&2, Cd.Atom>, +env: Fa.Env(), +new: Fa.Env(), -xs: N.Keys(), +h: Env.only(env, xs), g: Env.only(new, xs), +k: Ands(as, xs, Unit)) -> Env.only(Fa.Env.cut(as, env, new), xs):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      cut(rest, env, Fa.Env.push(new, Fa.Env.sym(env, a)), xs, h, push(new, Fa.Env.sym(env, a), xs, g, sym(env, a, xs, h, and.fst(a, xs, Ands(rest, xs, Unit), k))), and.snd(a, xs, Ands(rest, xs, Unit), k))

# Captured values
# ---------------

def Caps.only(r: Fa.Caps, +xs: N.Keys()) -> Data:
  match r:
    case Fa.Caps{as, env}:
      K.P2(S.Atoms.only(as, xs), S.Atoms.only(env, xs))

def known(r: Fa.Caps, -a: Fl.Atom, -xs: N.Keys(), x: S.Atom.only(a, xs), y: Caps.only(r, xs)) -> Caps.only(Fa.Caps.known(a, r), xs):
  match r:
    case Fa.Caps{as, env}:
      {\{Tuple: y1 => y2 => Tuple{y1, Tuple{x, y2}}} : Caps.only(Fa.Caps{as, env}, xs) -> Caps.only(Fa.Caps.known(a, Fa.Caps{as, env}), xs)}(y)

def caps.con(r: Fa.Caps, -j: Nat, -i: Nat, -xs: N.Keys(), y: Caps.only(r, xs)) -> Caps.only(Fa.Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, r), xs):
  match r:
    case Fa.Caps{as, env}:
      {\{Tuple: y1 => y2 => Tuple{Tuple{Unit{}, y1}, Tuple{Unit{}, y2}}} : Caps.only(Fa.Caps{as, env}, xs) -> Caps.only(Fa.Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, Fa.Caps{as, env}), xs)}(y)

def caps(as: List<&2, Fl.Atom>, +i: Nat, +last: List<&2, Fl.Atom>, -xs: N.Keys(), h: S.Atoms.only(as, xs), g: S.Atoms.only(last, xs)) -> Caps.only(Fa.Caps.of(as, i, last), xs):
  match as:
    case Nil{}:
      (Unit{}, g)
    case Con{Fl.Atom.imm{+v}, +rest}:
      (a, b) = h
      known(Fa.Caps.of(rest, i, last), Fl.Atom.imm{v}, xs, a, caps(rest, i, last, xs, b, g))
    case Con{Fl.Atom.loc{+j}, +rest}:
      (_, b) = h
      caps.con(Fa.Caps.of(rest, 1n+i, last), j, i, xs, caps(rest, 1n+i, last, xs, b, g))

# Constants
# ---------

# the value of a constant, when it is a number
def Opt.only(m: Maybe<&2, Fl.Val>, +xs: N.Keys()) -> Data:
  match m:
    case Some{v}:
      S.Val.only(v, xs)
    case None{}:
      Unit

def flat.val(v: Fl.Val, -xs: N.Keys(), h: S.Val.only(v, xs)) -> Opt.only(Fc.Val.flat(v), xs):
  Fv.val.at.f(4n, Data, v, u => Opt.only(Fc.Val.flat(u), xs), _ => Unit,
    u => R => S.Val.only(u, xs) -> R, _ => _ => Unit{}, {==},
    +k => +vs => h0 => Fv.val.at.f(11n, Data, vs, w => Opt.only(Fc.Val.flat(Fl.Val.ctor{k, w}), xs), _ => Unit,
      w => R => S.Val.only(Fl.Val.ctor{k, w}, xs) -> R, _ => _ => Unit{}, {==}, h1 => h1)(h0))(h)

def pack.nat(top: Bool, -n: Nat, -k: N.Key(), -vs: Fl.Val, -xs: N.Keys(), h: N.In(xs, k)) -> S.Val.only(Fl.Pack.nat(top, n, k, vs), xs):
  match top:
    case False{}:
      Unit{}
    case True{}:
      h

def pack.con.if(b: Maybe<&2, Bool>, -n: Nat, -w: Word(n), -k: N.Key(), -vs: Fl.Val, -xs: N.Keys(), h: N.In(xs, k)) -> S.Val.only(Fl.Pack.con.if(b, n, w, k, vs), xs):
  match b:
    case None{}:
      h
    case Some{value}:
      Unit{}

def pack.con(small: Bool, +j: N.Key(), -n: Nat, -w: Word(n), -k: N.Key(), -vs: Fl.Val, -xs: N.Keys(), h: N.In(xs, k)) -> S.Val.only(Fl.Pack.con(small, j, n, w, k, vs), xs):
  match small:
    case True{}:
      pack.con.if(Pg.Program.unbit(j), n, w, k, vs, xs, h)
    case False{}:
      h

def pack.u32(n: Nat, +w: Word(n), +k: N.Key(), -vs: Fl.Val, -xs: N.Keys(), h: N.In(xs, k)) -> S.Val.only(Fl.Pack.u32(n, w, k, vs), xs):
  Fv.pack.u32.elim(n, w, k, _ => _ => vs, _ => _ => r => S.Val.only(r, xs), _ => Unit{}, _ => _ => _ => h)

def pack.of(s: Nt.Special, +k: N.Key(), vs: Fl.Val, -xs: N.Keys(), h: N.In(xs, k)) -> S.Val.only(Fl.Val.pack.of(s, k, vs), xs):
  Fv.pack.elim(s, k, vs, _ => _ => r => N.In(xs, k) -> S.Val.only(r, xs),
    _ => Unit{}, +n => h0 => pack.nat(Nt.Nat.is_top(n), n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, xs, h0),
    _ => Unit{}, +j => +n => +w => h0 => pack.con(Nat.is_lt(n, Nu.n32()), j, n, w, k, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, xs, h0),
    +n => +w => h0 => pack.u32(n, w, k, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}, xs, h0),
    _ => _ => h0 => h0)(h)

def bind(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Maybe<&2, Fl.Val>, -xs: N.Keys(), h: @+v: Fl.Val -> Opt.only(f(v), xs)) -> Opt.only(Maybe.bind(&2, Fl.Val, Fl.Val, m, f), xs):
  match m:
    case None{}:
      Unit{}
    case Some{value}:
      h(value)

def number.if(s: Nt.Special, -v: Unit -> Maybe<&2, Fl.Val>, -xs: N.Keys(), h: Opt.only(v(Unit{}), xs)) -> Opt.only(Fc.Lit.number.if(s, v), xs):
  match s:
    case Nt.Special.zero{}:
      h
    case Nt.Special.succ{}:
      h
    case Nt.Special.wnil{}:
      h
    case Nt.Special.wcon{}:
      h
    case Nt.Special.u32{}:
      h
    case Nt.Special.none{}:
      Unit{}

def const(q: Bk.Quan, +k: N.Key(), +b: Cd.Val, -xs: N.Keys(), +h: N.In(xs, k)) -> Opt.only(Fc.Lit.const(Cd.Val.tup{q, Cd.Val.lab{k}, b}, False{}), xs):
  match q:
    case Bk.Quan.Q1{}:
      bind(Fc.Lit.const(b, True{}), vs => Fc.Val.flat(Fl.Val.pack(k, vs)), xs, +v => flat.val(Fl.Val.pack(k, v), xs, pack.of(Nt.Special.of(k), k, v, xs, h)))
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q2{}:
      Unit{}

# FACT: a number has no label but that of its constructor
def number(v: Cd.Val, -xs: N.Keys(), h: Val.only(v, xs)) -> Opt.only(Fc.Lit.number(v), xs):
  Cv.val.at.f(3n, Maybe<&2, Fl.Val>, v, u => Fc.Lit.number(u), _ => None{},
    u => m => Val.only(u, xs) -> Opt.only(m, xs), _ => _ => Unit{}, {==},
    +q => +a => +b => h0 => Cv.val.at.f(0n, Maybe<&2, Fl.Val>, a, x => Fc.Lit.number(Cd.Val.tup{q, x, b}), _ => None{},
      x => m => Val.only(Cd.Val.tup{q, x, b}, xs) -> Opt.only(m, xs), _ => _ => Unit{}, {==},
      +k => h1 => number.if(Nt.Special.of(k), u => Fc.Lit.const(Cd.Val.tup{q, Cd.Val.lab{k}, b}, False{}), xs, const(q, k, b, xs, K.p2.fst(N.In(xs, k), Val.only(b, xs), h1))))(h0))(h)

# what go gives for an atom with labels of xs
def Goes(-go: Fl.Atom -> Nat -> Fl.Code, -xs: N.Keys()) -> Type:
  @+a: Fl.Atom -> @+m: Nat -> S.Atom.only(a, xs) -> S.Code.only(go(a, m), xs)

def lit.or(x: Maybe<&2, Fl.Val>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code, -xs: N.Keys(), h: Opt.only(x, xs), g: Goes(go, xs), k: @w: Goes(go, xs) -> S.Code.only(rest(go), xs)) ->
  S.Code.only(Fa.Lit.or(x, n, go, rest), xs):
  match x:
    case Some{+v}:
      g(Fl.Atom.imm{v}, n, h)
    case None{}:
      k(g)

# the code of a constant, when the code that gets it has labels of xs
def lit(v: Cd.Val, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -xs: N.Keys(), +h: Val.only(v, xs), g: Goes(go, xs)) -> S.Code.only(Fa.Lit.code(v, n, go), xs):
  match v:
    case Cd.Val.lab{+k}:
      g(Fl.Atom.imm{Fl.Val.lab{k}}, n, h)
    case Cd.Val.tup{+q, +a, +b}:
      +ha = K.p2.fst(Val.only(a, xs), Val.only(b, xs), h)
      +hb = K.p2.snd(Val.only(a, xs), Val.only(b, xs), h)
      lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), n, go, go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})), xs, number(Cd.Val.tup{q, a, b}, xs, h), g,
        w => lit(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), xs, ha,
          +x => +n2 => hx => lit(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, xs, hb, +y => +n3 => hy => ((hx, hy), w(Fl.Atom.loc{n3}, 1n+n3, Unit{})))))
    case Cd.Val.rfl{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, Unit{})
    case Cd.Val.opq{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, Unit{})
    case Cd.Val.fun{_, _, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, Unit{})
    case Cd.Val.exp{_, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, Unit{})
    case Cd.Val.pap{_, _, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, Unit{})
    case Cd.Val.nil{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, Unit{})
    case Cd.Val.con{_, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, Unit{})

# Calls
# -----

# the code that makes the list of the values as
def list(as: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -xs: N.Keys(), h: S.Atoms.only(as, xs), g: Goes(go, xs)) -> S.Code.only(Fa.Atoms.list(as, n, go), xs):
  match as:
    case Nil{}:
      g(Fl.Atom.imm{Fl.Val.nil{}}, n, Unit{})
    case Con{+a, +rest}:
      (i, j) = h
      list(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)}, xs, j, +p => +m => y => ((i, y), g(Fl.Atom.loc{m}, 1n+m, Unit{})))

def Args.only(m: Maybe<&2, List<&2, Fl.Atom>>, +xs: N.Keys()) -> Data:
  match m:
    case Some{as}:
      S.Atoms.only(as, xs)
    case None{}:
      Unit

def args.con(ok: Bool, -x: Fl.Atom, r: Maybe<&2, List<&2, Fl.Atom>>, -xs: N.Keys(), h: S.Atom.only(x, xs), g: Args.only(r, xs)) -> Args.only(Fa.Atoms.fit.con(ok, x, r), xs):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      match r:
        case None{}:
          Unit{}
        case Some{value}:
          Tuple{h, g}

def args(ds: List<&2, Bool>, as: List<&2, Fl.Atom>, -xs: N.Keys(), h: S.Atoms.only(as, xs)) -> Args.only(Fa.Atoms.fit(ds, as), xs):
  match ds as:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      Unit{}
    case Con{_, _} Nil{}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.loc{_}, _}:
      Unit{}
    case Con{+d, +rest} Con{Fl.Atom.imm{+v}, Nil{}}:
      Fv.val.at.f(13n, Maybe<&2, List<&2, Fl.Atom>>, v, u => Fa.Atoms.fit(Con{d, rest}, Con{Fl.Atom.imm{u}, Nil{}}), _ => None{}, _ => m => Args.only(m, xs), _ => Unit{}, {==}, Unit{})
    case Con{+d, +rest} Con{Fl.Atom.imm{+v}, Con{+x, +as2}}:
      Fv.val.at.f(0n, Maybe<&2, List<&2, Fl.Atom>>, v, u => Fa.Atoms.fit(Con{d, rest}, Con{Fl.Atom.imm{u}, Con{x, as2}}), _ => None{},
        u => m => S.Atoms.only(Con{Fl.Atom.imm{u}, Con{x, as2}}, xs) -> Args.only(m, xs), _ => _ => Unit{}, {==},
        +q => +h0 =>
          +h2 = K.p2.snd(N.In(xs, q), K.P2(S.Atom.only(x, xs), S.Atoms.only(as2, xs)), h0)
          args.con(Sd.Name.is_eq(q, Cd.Name.quan(d)), x, Fa.Atoms.fit(rest, as2), xs,
            K.p2.fst(S.Atom.only(x, xs), S.Atoms.only(as2, xs), h2),
            args(rest, as2, xs, K.p2.snd(S.Atom.only(x, xs), S.Atoms.only(as2, xs), h2))))(h)

# FACT: a call names the labels of its values
def call(m: Maybe<&2, List<&2, Fl.Atom>>, +k: N.Key(), +as: List<&2, Fl.Atom>, +n: Nat, -xs: N.Keys(), x: Args.only(m, xs), h: S.Atoms.only(as, xs)) -> S.Code.only(Fa.Call.code(m, k, as, n), xs):
  match m:
    case Some{_}:
      (Unit{}, x)
    case None{}:
      list(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, xs, h, +p => +m => y => (Unit{}, (y, Unit{})))
