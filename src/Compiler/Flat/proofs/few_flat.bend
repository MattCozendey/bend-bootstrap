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
import ../../../Shared/proofs/split.bend as By
import ../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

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

def p2.only(-f: Cd.Code, -xs: N.Keys(), -d: Cd.Code) -> Data:
  K.P2(Code.only(f, xs), Code.only(d, xs))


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
  match a:
    case Cd.Atom.loc{_}:
      Unit{}
    case Cd.Atom.lab{_}:
      match h:
        case Tuple{fst, _}:
          fst
    case Cd.Atom.rfl{}:
      Unit{}
    case Cd.Atom.opq{}:
      Unit{}
    case Cd.Atom.nil{}:
      Unit{}
    case Cd.Atom.glo{_}:
      Unit{}
    case Cd.Atom.bad{}:
      Unit{}

def and.snd(a: Cd.Atom, -xs: N.Keys(), -P: Data, h: And(a, xs, P)) -> P:
  match a:
    case Cd.Atom.lab{_}:
      (_, p) = h
      p
    case Cd.Atom.loc{_}:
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

def ands.fst(as: List<&2, Cd.Atom>, -xs: N.Keys(), -P: Data, +h: Ands(as, xs, P)) -> Ands(as, xs, Unit):
  match as:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match head:
        case Cd.Atom.loc{_}:
          ands.fst(tail, xs, P, h)
        case Cd.Atom.lab{_}:
          match h:
            case Tuple{fst, snd}:
              Tuple{fst, ands.fst(tail, xs, P, snd)}
        case Cd.Atom.rfl{}:
          ands.fst(tail, xs, P, h)
        case Cd.Atom.opq{}:
          ands.fst(tail, xs, P, h)
        case Cd.Atom.nil{}:
          ands.fst(tail, xs, P, h)
        case Cd.Atom.glo{_}:
          ands.fst(tail, xs, P, h)
        case Cd.Atom.bad{}:
          ands.fst(tail, xs, P, h)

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

def sym(+env: Fa.Env(), a: Cd.Atom, -xs: N.Keys(), h: Env.only(env, xs), g: Atom.only(a, xs)) -> Sym.only(Fa.Env.sym(env, a), xs):
  match a:
    case Cd.Atom.loc{+i}:
      La.at(Fa.Sym, s => Sym.only(s, xs), env, i, Fa.Sym.imm(Fl.Val.nil{}), Unit{}, h)
    case Cd.Atom.lab{_}:
      g
    case Cd.Atom.rfl{}:
      Unit{}
    case Cd.Atom.opq{}:
      Unit{}
    case Cd.Atom.nil{}:
      Unit{}
    case Cd.Atom.glo{_}:
      Unit{}
    case Cd.Atom.bad{}:
      Unit{}

def atom(+env: Fa.Env(), +a: Cd.Atom, -xs: N.Keys(), h: Env.only(env, xs), g: Atom.only(a, xs)) -> S.Atom.only(Fa.Atom.flat(env, a), xs):
  {\{Fa.Sym.atom: _ => h2 => h2; \{Fa.Sym.list: _ => _ => _ => h2 => Unit{}; \{}}} : @s2: Fa.Sym -> @h2: Sym.only(s2, xs) -> S.Atom.only(Fa.Sym.at(s2), xs)}(Fa.Env.sym(env, a), sym(env, a, xs, h, g))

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
      with(rest, Te2.push.atom(env, a), xs, j, push(env, Fa.Sym.atom{a}, xs, h, i))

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
    case Fa.Caps{_, _}:
      {\{Tuple: y1 => y2 => Tuple{y1, Tuple{x, y2}}} : Caps.only(r, xs) -> Caps.only(Fa.Caps.known(a, r), xs)}(y)

def caps.con(r: Fa.Caps, -j: Nat, -i: Nat, -xs: N.Keys(), y: Caps.only(r, xs)) -> Caps.only(Fa.Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, r), xs):
  match r:
    case Fa.Caps{_, _}:
      {\{Tuple: y1 => y2 => Tuple{Tuple{Unit{}, y1}, Tuple{Unit{}, y2}}} : Caps.only(r, xs) -> Caps.only(Fa.Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, r), xs)}(y)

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

def pack.u32(n: Nat, -w: Word(n), -k: N.Key(), -vs: Fl.Val, -xs: N.Keys(), h: N.In(xs, k)) -> S.Val.only(Fl.Pack.u32(n, w, k, vs), xs):
  match n:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n:
      h
    case 6n:
      h
    case 7n:
      h
    case 8n:
      h
    case 9n:
      h
    case 10n:
      h
    case 11n:
      h
    case 12n:
      h
    case 13n:
      h
    case 14n:
      h
    case 15n:
      h
    case 16n:
      h
    case 17n:
      h
    case 18n:
      h
    case 19n:
      h
    case 20n:
      h
    case 21n:
      h
    case 22n:
      h
    case 23n:
      h
    case 24n:
      h
    case 25n:
      h
    case 26n:
      h
    case 27n:
      h
    case 28n:
      h
    case 29n:
      h
    case 30n:
      h
    case 31n:
      h
    case 32n:
      Unit{}
    case 33n+_:
      h

def pack.of(s: Nt.Special, -k: N.Key(), +vs: Fl.Val, -xs: N.Keys(), +h: N.In(xs, k)) -> S.Val.only(Fl.Val.pack.of(s, k, vs), xs):
  match s vs:
    case Nt.Special.zero{} Fl.Val.lab{_}:
      h
    case Nt.Special.zero{} Fl.Val.rfl{}:
      h
    case Nt.Special.zero{} Fl.Val.opq{}:
      h
    case Nt.Special.zero{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.zero{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.zero{} Fl.Val.nat{_}:
      h
    case Nt.Special.zero{} Fl.Val.u32{_}:
      h
    case Nt.Special.zero{} Fl.Val.word{_, _}:
      h
    case Nt.Special.zero{} Fl.Val.odd{_}:
      h
    case Nt.Special.zero{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.zero{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.zero{} Fl.Val.nil{}:
      Unit{}
    case Nt.Special.zero{} Fl.Val.con{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.lab{_}:
      h
    case Nt.Special.succ{} Fl.Val.rfl{}:
      h
    case Nt.Special.succ{} Fl.Val.opq{}:
      h
    case Nt.Special.succ{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.succ{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.nat{_}:
      h
    case Nt.Special.succ{} Fl.Val.u32{_}:
      h
    case Nt.Special.succ{} Fl.Val.word{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.odd{_}:
      h
    case Nt.Special.succ{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.succ{} Fl.Val.nil{}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.lab{_}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.rfl{}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.opq{}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.lab{_}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.rfl{}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.opq{}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.tup{_, _, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.ctor{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.nat{_}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.u32{_}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.word{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.odd{_}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.fun{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.exp{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{+n}, Fl.Val.nil{}}:
      By.bool(Nt.Nat.is_top(n), top => S.Val.only(Fl.Pack.nat(top, n, k, vs), xs), h, Unit{})
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.con{_, _}}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.u32{_}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.word{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.odd{_}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nil{}, _}:
      h
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      h
    case Nt.Special.wnil{} Fl.Val.lab{_}:
      h
    case Nt.Special.wnil{} Fl.Val.rfl{}:
      h
    case Nt.Special.wnil{} Fl.Val.opq{}:
      h
    case Nt.Special.wnil{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.wnil{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.wnil{} Fl.Val.nat{_}:
      h
    case Nt.Special.wnil{} Fl.Val.u32{_}:
      h
    case Nt.Special.wnil{} Fl.Val.word{_, _}:
      h
    case Nt.Special.wnil{} Fl.Val.odd{_}:
      h
    case Nt.Special.wnil{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.wnil{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.wnil{} Fl.Val.nil{}:
      Unit{}
    case Nt.Special.wnil{} Fl.Val.con{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.lab{_}:
      h
    case Nt.Special.wcon{} Fl.Val.rfl{}:
      h
    case Nt.Special.wcon{} Fl.Val.opq{}:
      h
    case Nt.Special.wcon{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.wcon{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.nat{_}:
      h
    case Nt.Special.wcon{} Fl.Val.u32{_}:
      h
    case Nt.Special.wcon{} Fl.Val.word{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.odd{_}:
      h
    case Nt.Special.wcon{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.wcon{} Fl.Val.nil{}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.lab{_}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.rfl{}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.opq{}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.lab{_}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.rfl{}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.opq{}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nat{_}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.u32{_}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.word{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.odd{_}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.fun{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.exp{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.lab{_}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.rfl{}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.opq{}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.tup{_, _, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.ctor{_, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.nat{_}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.u32{_}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.word{_, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.odd{_}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.fun{_, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.exp{_, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.nil{}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.lab{_}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.rfl{}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.opq{}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.tup{_, _, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.ctor{_, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.nat{_}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.u32{_}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.lab{_}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.rfl{}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.opq{}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.tup{_, _, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.ctor{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.nat{_}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.u32{_}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.word{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.odd{_}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.fun{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.exp{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{+j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{+n, +w}, Fl.Val.nil{}}}:
      By.bool(Nat.is_lt(n, 32n), small => S.Val.only(Fl.Pack.con(small, j, n, w, k, vs), xs), By.maybe(Bool, Pg.Program.unbit(j), b => S.Val.only(Fl.Pack.con.if(b, n, w, k, vs), xs), h, _ => Unit{}), h)
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.con{_, _}}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.odd{_}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.fun{_, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.exp{_, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.nil{}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.con{_, _}, _}}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.con{_, _}}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.nat{_}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.u32{_}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.word{_, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.odd{_}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.nil{}, _}:
      h
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.lab{_}:
      h
    case Nt.Special.u32{} Fl.Val.rfl{}:
      h
    case Nt.Special.u32{} Fl.Val.opq{}:
      h
    case Nt.Special.u32{} Fl.Val.tup{_, _, _}:
      h
    case Nt.Special.u32{} Fl.Val.ctor{_, _}:
      h
    case Nt.Special.u32{} Fl.Val.nat{_}:
      h
    case Nt.Special.u32{} Fl.Val.u32{_}:
      h
    case Nt.Special.u32{} Fl.Val.word{_, _}:
      h
    case Nt.Special.u32{} Fl.Val.odd{_}:
      h
    case Nt.Special.u32{} Fl.Val.fun{_, _}:
      h
    case Nt.Special.u32{} Fl.Val.exp{_, _}:
      h
    case Nt.Special.u32{} Fl.Val.nil{}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.lab{_}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.rfl{}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.opq{}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.nat{_}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.u32{_}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.lab{_}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.rfl{}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.opq{}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.tup{_, _, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.ctor{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.nat{_}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.u32{_}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.word{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.odd{_}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.fun{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.exp{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{+n, +w}, Fl.Val.nil{}}:
      pack.u32(n, w, k, vs, xs, h)
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.con{_, _}}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.odd{_}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.nil{}, _}:
      h
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      h
    case Nt.Special.none{} _:
      h

def const(q: Bk.Quan, +k: N.Key(), +b: Cd.Val, -xs: N.Keys(), +h: N.In(xs, k)) -> Opt.only(Fc.Lit.const(Te.tup.lab(q, k, b), False{}), xs):
  match q:
    case Bk.Quan.Q1{}:
      By.maybe(Fl.Val, Fc.Lit.const(b, True{}), m => Opt.only(Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))), xs), Unit{}, +value => {\{Fl.Val.lab: _ => h2 => Unit{}; \{Fl.Val.rfl: h2 => Unit{}; \{Fl.Val.opq: h2 => Unit{}; \{Fl.Val.tup: _ => _ => _ => h2 => Unit{}; \{Fl.Val.ctor: _ => \{Fl.Val.lab: _ => h2 => Unit{}; \{Fl.Val.rfl: h2 => Unit{}; \{Fl.Val.opq: h2 => Unit{}; \{Fl.Val.tup: _ => _ => _ => h2 => Unit{}; \{Fl.Val.ctor: _ => _ => h2 => Unit{}; \{Fl.Val.nat: _ => h2 => Unit{}; \{Fl.Val.u32: _ => h2 => Unit{}; \{Fl.Val.word: _ => _ => h2 => Unit{}; \{Fl.Val.odd: _ => h2 => Unit{}; \{Fl.Val.fun: _ => _ => h2 => Unit{}; \{Fl.Val.exp: _ => _ => h2 => Unit{}; \{Fl.Val.nil: h2 => h2; \{Fl.Val.con: _ => _ => h2 => Unit{}; \{}}}}}}}}}}}}}}; \{Fl.Val.nat: _ => h2 => Unit{}; \{Fl.Val.u32: _ => h2 => Unit{}; \{Fl.Val.word: _ => _ => h2 => Unit{}; \{Fl.Val.odd: _ => h2 => Unit{}; \{Fl.Val.fun: _ => _ => h2 => Unit{}; \{Fl.Val.exp: _ => _ => h2 => Unit{}; \{Fl.Val.nil: h2 => Unit{}; \{Fl.Val.con: _ => _ => h2 => Unit{}; \{}}}}}}}}}}}}}} : @v2: Fl.Val -> @h2: S.Val.only(v2, xs) -> Opt.only(Fc.Val.flat(v2), xs)}(Fl.Val.pack(k, value), pack.of(Nt.Special.of(k), k, value, xs, h)))
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q2{}:
      Unit{}

# FACT: a number has no label but that of its constructor
def number(v: Cd.Val, -xs: N.Keys(), h: Val.only(v, xs)) -> Opt.only(Fc.Lit.number(v), xs):
  match v:
    case Cd.Val.tup{+q, Cd.Val.lab{+k}, +b}:
      (i, _) = h
      {\{Nt.Special.zero: const(q, k, b, xs, i); \{Nt.Special.succ: const(q, k, b, xs, i); \{Nt.Special.wnil: const(q, k, b, xs, i); \{Nt.Special.wcon: const(q, k, b, xs, i); \{Nt.Special.u32: const(q, k, b, xs, i); \{Nt.Special.none: Unit{}; \{}}}}}}} : @s2: Nt.Special -> Opt.only(Fc.Lit.number.if(s2, u => Fc.Lit.const(v, False{})), xs)}(Nt.Special.of(k))
    case Cd.Val.tup{_, Cd.Val.rfl{}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.opq{}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.tup{_, _, _}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.fun{_, _, _}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.exp{_, _}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.pap{_, _, _}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.nil{}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.con{_, _}, _}:
      Unit{}
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

# what go gives for an atom with labels of xs
def Goes(-go: Fl.Atom -> Nat -> Fl.Code, -xs: N.Keys()) -> Type:
  @+a: Fl.Atom -> @+m: Nat -> S.Atom.only(a, xs) -> S.Code.only(go(a, m), xs)

# the code of a constant, when the code that gets it has labels of xs
def lit(v: Cd.Val, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -xs: N.Keys(), +h: Val.only(v, xs), g: Goes(go, xs)) -> S.Code.only(Fa.Lit.code(v, n, go), xs):
  match v:
    case Cd.Val.lab{+k}:
      g(Fl.Atom.imm{Fl.Val.lab{k}}, n, h)
    case Cd.Val.tup{+q, +a, +b}:
      +ha = K.p2.fst(Val.only(a, xs), Val.only(b, xs), h)
      +hb = K.p2.snd(Val.only(a, xs), Val.only(b, xs), h)
      {\{Some: v2 => h2 => g(Fl.Atom.imm{v2}, n, h2); \{None: h2 => lit(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), xs, ha, x => n2 => hx => lit(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, xs, hb, y => +n3 => hy => ((hx, hy), g(Fl.Atom.loc{n3}, 1n+n3, Unit{})))); \{}}} : @x2: Maybe<&2, Fl.Val> -> @h2: Opt.only(x2, xs) -> S.Code.only(Fa.Lit.or(x2, n, go, go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)}))), xs)}(Fc.Lit.number(v), number(v, xs, h))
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
      list(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)}, xs, j, p => +m => y => ((i, y), g(Fl.Atom.loc{m}, 1n+m, Unit{})))

def Args.only(m: Maybe<&2, List<&2, Fl.Atom>>, +xs: N.Keys()) -> Data:
  match m:
    case Some{as}:
      S.Atoms.only(as, xs)
    case None{}:
      Unit

def args(ds: List<&2, Bool>, as: List<&2, Fl.Atom>, -xs: N.Keys(), h: S.Atoms.only(as, xs)) -> Args.only(Fa.Atoms.fit(ds, as), xs):
  match ds as:
    case _ Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      Unit{}
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.lab{+q}}, Con{+x, +as2}}:
      (_, h2) = h
      (i, j) = h2
      {\{False: r2 => g2 => Unit{}; \{True: \{None: g2 => Unit{}; \{Some: _ => g2 => Tuple{i, g2}; \{}}}; \{}}} : @ok2: Bool -> @r2: Maybe<&2, List<&2, Fl.Atom>> -> @g2: Args.only(r2, xs) -> Args.only(Fa.Atoms.fit.con(ok2, x, r2), xs)}(Sd.Name.is_eq(q, Cd.Name.quan(d)), Fa.Atoms.fit(rest, as2), args(rest, as2, xs, j))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.lab{_}}, Nil{}}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.loc{_}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.rfl{}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.opq{}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.tup{_, _, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.ctor{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nat{_}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.u32{_}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.word{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.odd{_}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.fun{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.exp{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nil{}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.con{_, _}}, _}:
      Unit{}

# FACT: a call names the labels of its values
def call(m: Maybe<&2, List<&2, Fl.Atom>>, +k: N.Key(), +as: List<&2, Fl.Atom>, +n: Nat, -xs: N.Keys(), x: Args.only(m, xs), h: S.Atoms.only(as, xs)) -> S.Code.only(Fa.Call.code(m, k, as, n), xs):
  match m:
    case Some{_}:
      (Unit{}, x)
    case None{}:
      list(as, n, p => m => Te2.jump.tree(k, p), xs, h, p => m => y => (Unit{}, (y, Unit{})))
