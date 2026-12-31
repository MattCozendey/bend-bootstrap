# frames in time: a joined code pushes the frames of its home
# ===========================================================
#
# ../../../../Compiler/Select/proofs/join_jumps.bend says this of the jumps. Q: the home; B: its blocks.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ./hoist_spec.bend as H
import ./framed_kit.bend as Kt

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Atms() -> Data:
  List<&2, Fl.Atom>

# the frames of c are fine
def Ok(+c: Fl.Code, +Q: Nt.Home, +B: Bls()) -> Data:
  T(H.Code.is_framed(c, Q, B))

def both(-a: Bool, -b: Bool, x: T(a), y: T(b)) -> T(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, x) : T(Bool.and(_, b))
  y

# Parts of a joined code
# ----------------------

def ops(os: List<&2, Fl.Op>, -c: Fl.Code, +Q: Nt.Home, +B: Bls(), w: Ok(c, Q, B)) -> Ok(Sl.Ops.code(os, c), Q, B):
  match os:
    case Nil{}:
      w
    case Con{o, +rest}:
      ops(rest, c, Q, B, w)

# the frames that a joined code holds back
def Fit(ws: List<&2, Sl.Held>, +Q: Nt.Home, +B: Bls()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Sl.Held{f, as}, rest}:
      K.P2(T(H.Push.is_framed(f, List.length(&2, Fl.Atom, as), Q, B)), Fit(rest, Q, B))

def helds(ws: List<&2, Sl.Held>, +c: Fl.Code, +Q: Nt.Home, +B: Bls(), v: Fit(ws, Q, B), w: Ok(c, Q, B)) -> Ok(Sl.Helds.code(ws, c), Q, B):
  match ws:
    case Nil{}:
      w
    case Con{Sl.Held{+f, +as}, +rest}:
      (i, j) = v
      helds(rest, Fl.Code.push{f, as, c}, Q, B, j, K.and.i(H.Push.is_framed(f, List.length(&2, Fl.Atom, as), Q, B), H.Code.is_framed(c, Q, B), i, w))

def got(g: Sl.Got, +Q: Nt.Home, +B: Bls(), -go: List<&2, Fl.Atom> -> Nat -> Fl.Code, k: @+as: Atms() -> @+m: Nat -> Ok(go(as, m), Q, B)) -> Ok(Sl.Got.code(g, go), Q, B):
  match g:
    case Sl.Got{+as, +os, +n}:
      ops(os, go(as, n), Q, B, k(as, n))

# g has r atoms
def Len(g: Sl.Got, +r: Nat) -> Data:
  match g:
    case Sl.Got{+as, _, _}:
      {List.length(&2, Fl.Atom, as) == r : Nat}

def got.len(g: Sl.Got, +Q: Nt.Home, +B: Bls(), +r: Nat, l: Len(g, r), -go: List<&2, Fl.Atom> -> Nat -> Fl.Code, k: @+as: Atms() -> @+m: Nat -> @+e: {List.length(&2, Fl.Atom, as) == r : Nat} -> Ok(go(as, m), Q, B)) -> Ok(Sl.Got.code(g, go), Q, B):
  match g:
    case Sl.Got{+as, +os, +n}:
      ops(os, go(as, n), Q, B, k(as, n, l))

def len.one(g: Sl.Got, +a: Fl.Atom, +os: List<&2, Fl.Op>, +r: Nat, l: Len(g, r)) -> Len(Sl.Got.before([a], os, g), 1n+r):
  match g:
    case Sl.Got{+as, _, _}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Fl.Atom, as), r, l)

def len.sym(s: Sl.Sym, +n: Nat, +as: Atms(), +env: List<&2, Sl.Sym>, +r: Nat, k: @+m: Nat -> Len(Sl.Gots.of(as, env, m), r)) -> Len(Sl.Got.then(Sl.Sym.got(s, n), m => Sl.Gots.of(as, env, m)), 1n+r):
  match s:
    case Sl.Sym.atom{+a}:
      len.one(Sl.Gots.of(as, env, n), a, Nil{}, r, k(n))
    case Sl.Sym.ctor{+c, +cs}:
      len.one(Sl.Gots.of(as, env, 1n+n), Sl.Loc(n), [Fl.Op.ctor{c, cs}], r, k(1n+n))

# as many atoms as before
def len.of(as: Atms(), +env: List<&2, Sl.Sym>, +n: Nat) -> Len(Sl.Gots.of(as, env, n), List.length(&2, Fl.Atom, as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      len.sym(Sl.Env.sym(env, a), n, rest, env, List.length(&2, Fl.Atom, rest), m => len.of(rest, env, m))

def sym(s: Sl.Sym, +Q: Nt.Home, +B: Bls(), -f: List<&2, Word(8n)> -> List<&2, Fl.Atom> -> Fl.Code, -g: Unit -> Fl.Code, x: @+k: List<&2, Word(8n)> -> @+as: Atms() -> Ok(f(k, as), Q, B), y: Ok(g(Unit{}), Q, B)) -> Ok(Sl.Sym.code(s, f, g), Q, B):
  match s:
    case Sl.Sym.ctor{+k, +as}:
      x(k, as)
    case Sl.Sym.atom{_}:
      y

def pick(a: Bool, b: Bool, +Q: Nt.Home, +B: Bls(), -h: Unit -> Fl.Code, -o: Unit -> Fl.Code, -m: Unit -> Fl.Code, x: Ok(h(Unit{}), Q, B), y: Ok(o(Unit{}), Q, B), z: Ok(m(Unit{}), Q, B)) -> Ok(Sl.Arm.pick(a, b, h, o, m), Q, B):
  match a b:
    case True{} True{}:
      x
    case True{} False{}:
      y
    case False{} _:
      z

def bool(b: Bool, +Q: Nt.Home, +B: Bls(), -h: Unit -> Fl.Code, -m: Unit -> Fl.Code, x: Ok(h(Unit{}), Q, B), y: Ok(m(Unit{}), Q, B)) -> Ok(Sl.Bool.code(b, h, m), Q, B):
  match b:
    case True{}:
      x
    case False{}:
      y

# The codes of the home
# ---------------------

def Good(b: Maybe<&2, Fl.Block>, +Q: Nt.Home, +B: Bls()) -> Data:
  match b:
    case None{}:
      Unit
    case Some{+x}:
      T(Kt.Block.codes(x, Q, B))

def Cod(c: Maybe<&2, Fl.Code>, +Q: Nt.Home, +B: Bls()) -> Data:
  match c:
    case None{}:
      Unit
    case Some{+x}:
      Ok(x, Q, B)

# the frames of each block
def All(all: Bls(), +Q: Nt.Home, +B: Bls()) -> Data:
  match all:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(T(Kt.Block.codes(b, Q, B)), All(rest, Q, B))

def all.get(all: Bls(), u: Nat, +Q: Nt.Home, +B: Bls(), g: All(all, Q, B)) -> Good(List.get(&2, Fl.Block, all, u), Q, B):
  match all u:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} 0n:
      (x, _) = g
      x
    case Con{+b, +rest} 1n+(+p):
      (_, y) = g
      all.get(rest, p, Q, B, y)

def at.if(z: Bool, +b: Maybe<&2, Fl.Block>, +Q: Nt.Home, +B: Bls(), g: Good(b, Q, B)) -> Good(Sl.Block.at.if(z, b), Q, B):
  match z:
    case True{}:
      g
    case False{}:
      Unit{}

def at(+all: Bls(), +f: Nt.Fn, +h: Nt.Home, +Q: Nt.Home, +B: Bls(), g: All(all, Q, B)) -> Good(Sl.Block.at(all, f, h), Q, B):
  at.if(Nt.Fn.is_eq(f, Nt.Home.fn(h, Sl.Fn.num(f))), List.get(&2, Fl.Block, all, Sl.Fn.num(f)), Q, B, all.get(all, Sl.Fn.num(f), Q, B, g))

def frame.if(z: Bool, +c: Fl.Code, +Q: Nt.Home, +B: Bls(), w: Ok(c, Q, B)) -> Cod(Sl.Frame.code.if(z, c), Q, B):
  match z:
    case True{}:
      w
    case False{}:
      Unit{}

def frame(b: Maybe<&2, Fl.Block>, +n: Nat, +Q: Nt.Home, +B: Bls(), g: Good(b, Q, B)) -> Cod(Sl.Frame.code(b, n), Q, B):
  match b:
    case None{}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.frame{}, +m, +c}}:
      frame.if(Nat.is_eq(m, n), c, Q, B, g)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Unit{}

def ret(c: Maybe<&2, Fl.Code>, +Q: Nt.Home, +B: Bls(), -old: Fl.Code, -go: Fl.Code -> Fl.Code, o: Ok(old, Q, B), g: Cod(c, Q, B), k: @+d: Fl.Code -> @+w: Ok(d, Q, B) -> Ok(go(d), Q, B)) -> Ok(Sl.Ret.code(c, old, go), Q, B):
  match c:
    case Some{+c0}:
      k(c0, g)
    case None{}:
      o

def held(ws: List<&2, Sl.Held>, +Q: Nt.Home, +B: Bls(), -old: Fl.Code, +h: Nt.Home, +all: Bls(), +g: All(all, Q, B), -go: Fl.Code -> List<&2, Fl.Atom> -> List<&2, Sl.Held> -> Fl.Code, o: Ok(old, Q, B),
  v: Fit(ws, Q, B), k: @+d: Fl.Code -> @+as: Atms() -> @+rest: List<&2, Sl.Held> -> @+v: Fit(rest, Q, B) -> @+w: Ok(d, Q, B) -> Ok(go(d, as, rest), Q, B)) -> Ok(Sl.Held.code(ws, old, h, all, go), Q, B):
  match ws:
    case Nil{}:
      o
    case Con{Sl.Held{+f, +as}, +rest}:
      (_, v2) = v
      ret(Sl.Frame.code(Sl.Block.at(all, f, h), 1n+List.length(&2, Fl.Atom, as)), Q, B, old, c => go(c, as, rest), o, frame(Sl.Block.at(all, f, h), 1n+List.length(&2, Fl.Atom, as), Q, B, at(all, f, h, Q, B, g)), d => w => k(d, as, rest, v2, w))

def next(x: Sl.Next, +n: Nat, +m: Fl.Code, +Q: Nt.Home, +B: Bls(), -go: List<&2, Sl.Known> -> Sl.Sym -> Nat -> Fl.Code, +w: Ok(m, Q, B), k: @+a: List<&2, Sl.Known> -> @+s: Sl.Sym -> @+i: Nat -> Ok(go(a, s, i), Q, B)) -> Ok(Sl.Next.code(x, n, m, go), Q, B):
  match x:
    case Sl.Next.jump{}:
      w
    case Sl.Next.size{+a}:
      both(H.Code.is_framed(go([Sl.Known.u32{n}], Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), Q, B), H.Code.is_framed(m, Q, B), k([Sl.Known.u32{n}], Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), w)
    case Sl.Next.get{+a, _, _}:
      both(H.Code.is_framed(go(Nil{}, Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), Q, B), H.Code.is_framed(m, Q, B), k(Nil{}, Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), w)
    case Sl.Next.set{_, _, _, _}:
      -c = go(Nil{}, Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n)), 2n+n)
      both(Bool.and(H.Code.is_framed(c, Q, B), H.Code.is_framed(m, Q, B)), H.Code.is_framed(m, Q, B), both(H.Code.is_framed(c, Q, B), H.Code.is_framed(m, Q, B), k(Nil{}, Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n)), 2n+n), w), w)

# The joined code
# ---------------

def join(~limits: Cfg.Limits, z: Nat, c: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: Bls(), +Q: Nt.Home, +B: Bls(), +g: All(all, Q, B), +vv: Fit(ws, Q, B), +w: Ok(c, Q, B)) -> Ok(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), Q, B):
  match z c:
    case +z0 Fl.Code.op{+o, +d}:
      got(Sl.Gots.of(Sl.Op.atoms(o), env, n), Q, B, +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)}, as => m => join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all, Q, B, g, vv, w))
    case +z0 Fl.Code.push{+f, +bs, +d}:
      got.len(Sl.Gots.of(bs, env, n), Q, B, List.length(&2, Fl.Atom, bs), len.of(bs, env, n), +as => +m => Sl.Code.join(~limits, z0, d, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all), as => m => e => join(~limits, z0, d, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all, Q, B, g,
        ((%Equal.sym(Nat, List.length(&2, Fl.Atom, as), List.length(&2, Fl.Atom, bs), e) : T(H.Push.is_framed(f, _, Q, B)); K.and.l(H.Push.is_framed(f, List.length(&2, Fl.Atom, bs), Q, B), H.Code.is_framed(d, Q, B), w)), vv), K.and.r(H.Push.is_framed(f, List.length(&2, Fl.Atom, bs), Q, B), H.Code.is_framed(d, Q, B), w)))
    case +z0 Fl.Code.norm{+a, +d}:
      sym(Sl.Env.sym(env, a), Q, B, k => as => Sl.Code.join(~limits, z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}), k => as => join(~limits, z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all, Q, B, g, vv, w), got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, Q, B, g, vv, w)))
    case +z0 Fl.Code.arm{+a, +k, +r, +x, +o, +y}:
      sym(Sl.Env.sym(env, a), Q, B, j => as => Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}), j => as => pick(Sd.Name.same(j, k), Nat.is_eq(List.length(&2, Fl.Atom, as), r), Q, B, u => Sl.Code.join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all), u => Sl.Code.join(~limits, z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all), join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), Bool.and(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B)), w)), join(~limits, z0, o, n, env, ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B), K.and.r(H.Code.is_framed(x, Q, B), Bool.and(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B)), w))), join(~limits, z0, y, n, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B), K.and.r(H.Code.is_framed(x, Q, B), Bool.and(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B)), w)))), got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Q, B), Bool.and(H.Code.is_framed(Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B)), join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), Bool.and(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B)), w)), K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B), join(~limits, z0, o, m, env, ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B), K.and.r(H.Code.is_framed(x, Q, B), Bool.and(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B)), w))), join(~limits, z0, y, m, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B), K.and.r(H.Code.is_framed(x, Q, B), Bool.and(H.Code.is_framed(o, Q, B), H.Code.is_framed(y, Q, B)), w)))))))
    case +z0 Fl.Code.open{+a, +d}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.open{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, Q, B, g, vv, w))
    case +z0 Fl.Code.split{+q, +a, +d}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.split{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, Q, B, g, vv, w))
    case +z0 Fl.Code.unpair{+a, +d}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all, Q, B, g, vv, w))
    case +z0 Fl.Code.pair{+q, +a, +d}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.pair{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, Q, B, g, vv, w))
    case +z0 Fl.Code.data{+a, +d}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}), as => m => bool(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), Q, B, u => Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}, join(~limits, z0, d, m, env, ks, ws, h, all, Q, B, g, vv, w), join(~limits, z0, d, m, env, ks, ws, h, all, Q, B, g, vv, w)))
    case +z0 Fl.Code.rfl{+a, +d}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}, as => m => join(~limits, z0, d, m, env, ks, ws, h, all, Q, B, g, vv, w))
    case +z0 Fl.Code.mat{+a, +k, +x, +y}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), k, Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B), join(~limits, z0, x, m, env, ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w))))
    case +z0 Fl.Code.more{+a, +x, +y}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B), join(~limits, z0, x, m, env, ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w))))
    case +z0 Fl.Code.num{+t, +a, +x, +y}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Sl.Bool.code(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}), as => m => bool(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), Q, B, u => Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, join(~limits, z0, x, m, env, ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)), K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B), join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)))))
    case +z0 Fl.Code.test{+r, +a, +b, +x, +y}:
      got(Sl.Gots.of([a, b], env, n), Q, B, +as => +m => Fl.Code.test{r, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B), join(~limits, z0, x, m, env, ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w))))
    case +z0 Fl.Code.len{+a, +x, +y}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w))))
    case +z0 Fl.Code.at{+a, +k, +i, +x, +y}:
      got(Sl.Gots.of([a, k, i], env, n), Q, B, +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w))))
    case +z0 Fl.Code.put{+a, +k, +i, +v, +x, +y}:
      got(Sl.Gots.of([a, k, i, v], env, n), Q, B, +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(H.Code.is_framed(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Q, B), H.Code.is_framed(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), Q, B), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, Q, B, g, vv, K.and.l(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, Q, B, g, vv, K.and.r(H.Code.is_framed(x, Q, B), H.Code.is_framed(y, Q, B), w))))
    case 0n Fl.Code.ret{+a}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, Q, B, vv, {==}))
    case 1n+(+p) Fl.Code.ret{+a}:
      sym(Sl.Env.sym(env, a), Q, B, k => as => Sl.Held.code(ws, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), k => as => held(ws, Q, B, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, g, f => bs => rest => Sl.Code.join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all), got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, Q, B, vv, {==})), vv, f => bs => rest => v3 => w3 => join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all, Q, B, g, v3, w3)), got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, Q, B, vv, {==})))
    case 0n Fl.Code.jump{+f, +xs}:
      got.len(Sl.Gots.of(xs, env, n), Q, B, List.length(&2, Fl.Atom, xs), len.of(xs, env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.jump{f, as}), as => m => e => helds(ws, Fl.Code.jump{f, as}, Q, B, vv, {==}))
    case 1n+(+p) Fl.Code.jump{+f, +xs}:
      got.len(Sl.Gots.of(xs, env, n), Q, B, List.length(&2, Fl.Atom, xs), len.of(xs, env, n), +as => +m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), as, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, as}), js => s => +i => Sl.Code.join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), as => m => e => next(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), as, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, as}), Q, B, js => s => +i => Sl.Code.join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all), helds(ws, Fl.Code.jump{f, as}, Q, B, vv, {==}), js => s => i => join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all, Q, B, g, vv, {==})))
    case _ Fl.Code.eval{+a}:
      got(Sl.Gots.of([a], env, n), Q, B, +as => +m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}, Q, B, vv, {==}))
    case _ Fl.Code.app{+d, +f, +x}:
      got(Sl.Gots.of([f, x], env, n), Q, B, +as => +m => Sl.Helds.code(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, Q, B, vv, {==}))
    case _ Fl.Code.apply{+t, +f, +p}:
      got(Sl.Gots.of([f, p], env, n), Q, B, +as => +m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, Q, B, vv, {==}))
    case _ Fl.Code.min{+a, +b}:
      got(Sl.Gots.of([a, b], env, n), Q, B, +as => +m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, Q, B, vv, {==}))
    case _ Fl.Code.stuck{}:
      helds(ws, Fl.Code.stuck{}, Q, B, vv, {==})

# the first instruction of a walk
def walk(t: Sl.Walk, +c: Fl.Code, +Q: Nt.Home, +B: Bls(), w: Ok(c, Q, B)) -> Ok(Sl.Walk.code(t, c), Q, B):
  match t:
    case Sl.Walk.size{_, _}:
      w
    case Sl.Walk.get{_, _}:
      w
    case Sl.Walk.set{_, _}:
      w
    case Sl.Walk.new{_, _}:
      w
    case Sl.Walk.none{}:
      w

# LAW: the frames of a joined block
def block(~limits: Cfg.Limits, b: Fl.Block, +h: Nt.Home, +all: Bls(), +Q: Nt.Home, +B: Bls(), +g: All(all, Q, B), +w: T(Kt.Block.codes(b, Q, B))) -> T(Kt.Block.codes(Sl.Block.join(~limits, b, h, all), Q, B)):
  match b:
    case Fl.Block{+f, +k, +n, +c}:
      +d = Sl.Code.join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all)
      walk(Sl.Walk.of(h, all, Fl.Block{f, k, n, c}), d, Q, B, join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all, Q, B, g, Unit{}, w))
