# Joined codes push no hook
# =========================
#
# FACT block: when no code of a home pushes a frame of the hook, no joined code of it does. As Select/proofs/join_jumps.bend does it for the jumps; the
# frames that a joined code holds are such frames too.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ./frames_over.bend as Fo
import ./hook_free.bend as Hk
import ./free_recode.bend as A

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Atms() -> Data:
  List<&2, Fl.Atom>

def Ok(+c: Fl.Code) -> Data:
  T(Hk.Code.free(c))

def Ok.all(+bs: Bls()) -> Data:
  T(Hk.Blocks.free(bs))

def Helds.free(ws: List<&2, Sl.Held>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{Sl.Held{f, _}, rest}:
      Hk.Fn.free(f) && Helds.free(rest)

def Ok.held(+ws: List<&2, Sl.Held>) -> Data:
  T(Helds.free(ws))

# Parts of a joined code
# ----------------------

def both(-a: Bool, -b: Bool, x: T(a), y: T(b)) -> T(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, x) : T(Bool.and(_, b))
  y

def ops(os: List<&2, Fl.Op>, -c: Fl.Code, w: Ok(c)) -> Ok(Sl.Ops.code(os, c)):
  match os:
    case Nil{}:
      w
    case Con{o, +rest}:
      ops(rest, c, w)

def helds(ws: List<&2, Sl.Held>, +c: Fl.Code, +e: Ok.held(ws), +w: Ok(c)) -> Ok(Sl.Helds.code(ws, c)):
  match ws:
    case Nil{}:
      w
    case Con{Sl.Held{+f, +as}, +rest}:
      helds(rest, Fl.Code.push{f, as, c}, K.and.r(Hk.Fn.free(f), Helds.free(rest), e), K.and.i(Hk.Fn.free(f), Hk.Code.free(c), K.and.l(Hk.Fn.free(f), Helds.free(rest), e), w))

def got(g: Sl.Got, -go: List<&2, Fl.Atom> -> Nat -> Fl.Code, k: @+as: Atms() -> @+m: Nat -> Ok(go(as, m))) -> Ok(Sl.Got.code(g, go)):
  match g:
    case Sl.Got{+as, +os, +n}:
      ops(os, go(as, n), k(as, n))

def sym(s: Sl.Sym, -f: List<&2, Word(8n)> -> List<&2, Fl.Atom> -> Fl.Code, -g: Unit -> Fl.Code, x: @+k: List<&2, Word(8n)> -> @+as: Atms() -> Ok(f(k, as)), y: Ok(g(Unit{}))) -> Ok(Sl.Sym.code(s, f, g)):
  match s:
    case Sl.Sym.ctor{+k, +as}:
      x(k, as)
    case Sl.Sym.atom{_}:
      y

def pick(a: Bool, b: Bool, -h: Unit -> Fl.Code, -o: Unit -> Fl.Code, -m: Unit -> Fl.Code, x: Ok(h(Unit{})), y: Ok(o(Unit{})), z: Ok(m(Unit{}))) -> Ok(Sl.Arm.pick(a, b, h, o, m)):
  match a b:
    case True{} True{}:
      x
    case True{} False{}:
      y
    case False{} _:
      z

def bool(b: Bool, -h: Unit -> Fl.Code, -m: Unit -> Fl.Code, x: Ok(h(Unit{})), y: Ok(m(Unit{}))) -> Ok(Sl.Bool.code(b, h, m)):
  match b:
    case True{}:
      x
    case False{}:
      y

# The codes of the home
# ---------------------

def Cod(c: Maybe<&2, Fl.Code>) -> Data:
  match c:
    case None{}:
      Unit
    case Some{+x}:
      Ok(x)

def all.get(all: Bls(), u: Nat, +g: Ok.all(all)) -> T(Fo.May.free(List.get(&2, Fl.Block, all, u))):
  match all u:
    case Nil{} _:
      {==}
    case Con{+b, +rest} 0n:
      K.and.l(Hk.Block.free(b), Hk.Blocks.free(rest), g)
    case Con{+b, +rest} 1n+(+p):
      all.get(rest, p, K.and.r(Hk.Block.free(b), Hk.Blocks.free(rest), g))

def at.if(z: Bool, +b: Maybe<&2, Fl.Block>, g: T(Fo.May.free(b))) -> T(Fo.May.free(Sl.Block.at.if(z, b))):
  match z:
    case True{}:
      g
    case False{}:
      {==}

def at(+all: Bls(), +f: Nt.Fn, +h: Nt.Home, +g: Ok.all(all)) -> T(Fo.May.free(Sl.Block.at(all, f, h))):
  at.if(Nt.Fn.is_eq(f, Nt.Home.fn(h, Sl.Fn.num(f))), List.get(&2, Fl.Block, all, Sl.Fn.num(f)), all.get(all, Sl.Fn.num(f), g))

def frame.if(z: Bool, +c: Fl.Code, w: Ok(c)) -> Cod(Sl.Frame.code.if(z, c)):
  match z:
    case True{}:
      w
    case False{}:
      Unit{}

def frame(b: Maybe<&2, Fl.Block>, +n: Nat, g: T(Fo.May.free(b))) -> Cod(Sl.Frame.code(b, n)):
  match b:
    case None{}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.frame{}, +m, +c}}:
      frame.if(Nat.is_eq(m, n), c, g)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Unit{}

def ret(c: Maybe<&2, Fl.Code>, -old: Fl.Code, -go: Fl.Code -> Fl.Code, o: Ok(old), g: Cod(c), k: @+d: Fl.Code -> @+w: Ok(d) -> Ok(go(d))) -> Ok(Sl.Ret.code(c, old, go)):
  match c:
    case Some{+c0}:
      k(c0, g)
    case None{}:
      o

def held(ws: List<&2, Sl.Held>, -old: Fl.Code, +h: Nt.Home, +all: Bls(), +g: Ok.all(all), +e: Ok.held(ws), -go: Fl.Code -> List<&2, Fl.Atom> -> List<&2, Sl.Held> -> Fl.Code, o: Ok(old),
  k: @+d: Fl.Code -> @+as: Atms() -> @+rest: List<&2, Sl.Held> -> @+r: Ok.held(rest) -> @+w: Ok(d) -> Ok(go(d, as, rest))) -> Ok(Sl.Held.code(ws, old, h, all, go)):
  match ws:
    case Nil{}:
      o
    case Con{Sl.Held{+f, +as}, +rest}:
      ret(Sl.Frame.code(Sl.Block.at(all, f, h), 1n+List.length(&2, Fl.Atom, as)), old, c => go(c, as, rest), o, frame(Sl.Block.at(all, f, h), 1n+List.length(&2, Fl.Atom, as), at(all, f, h, g)), d => w => k(d, as, rest, K.and.r(Hk.Fn.free(f), Helds.free(rest), e), w))

def next(x: Sl.Next, +n: Nat, +m: Fl.Code, -go: List<&2, Sl.Known> -> Sl.Sym -> Nat -> Fl.Code, +w: Ok(m), k: @+a: List<&2, Sl.Known> -> @+s: Sl.Sym -> @+i: Nat -> Ok(go(a, s, i))) -> Ok(Sl.Next.code(x, n, m, go)):
  match x:
    case Sl.Next.jump{}:
      w
    case Sl.Next.size{+a}:
      both(Hk.Code.free(go([Sl.Known.u32{n}], Sl.Sym.pair(a, Sl.Loc(n)), 1n+n)), Hk.Code.free(m), k([Sl.Known.u32{n}], Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), w)
    case Sl.Next.get{+a, _, _}:
      both(Hk.Code.free(go(Nil{}, Sl.Sym.pair(a, Sl.Loc(n)), 1n+n)), Hk.Code.free(m), k(Nil{}, Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), w)
    case Sl.Next.set{_, _, _, _}:
      -c = go(Nil{}, Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n)), 2n+n)
      both(Bool.and(Hk.Code.free(c), Hk.Code.free(m)), Hk.Code.free(m), both(Hk.Code.free(c), Hk.Code.free(m), k(Nil{}, Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n)), 2n+n), w), w)

# The joined code
# ---------------

def join(~limits: Cfg.Limits, z: Nat, c: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: Bls(), +g: Ok.all(all), +e: Ok.held(ws), +w: Ok(c)) -> Ok(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all)):
  match z c:
    case +z0 Fl.Code.op{+o, +d}:
      got(Sl.Gots.of(Sl.Op.atoms(o), env, n), +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)}, as => m => join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all, g, e, w))
    case +z0 Fl.Code.push{+f, +bs, +d}:
      got(Sl.Gots.of(bs, env, n), +as => +m => Sl.Code.join(~limits, z0, d, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all), as => m => join(~limits, z0, d, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all, g, K.and.i(Hk.Fn.free(f), Helds.free(ws), K.and.l(Hk.Fn.free(f), Hk.Code.free(d), w), e), K.and.r(Hk.Fn.free(f), Hk.Code.free(d), w)))
    case +z0 Fl.Code.norm{+a, +d}:
      sym(Sl.Env.sym(env, a), k => as => Sl.Code.join(~limits, z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}), k => as => join(~limits, z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all, g, e, w), got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, g, e, w)))
    case +z0 Fl.Code.arm{+a, +k, +r, +x, +o, +y}:
      sym(Sl.Env.sym(env, a), j => as => Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}), j => as => pick(Sd.Name.same(j, k), Nat.is_eq(List.length(&2, Fl.Atom, as), r), u => Sl.Code.join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all), u => Sl.Code.join(~limits, z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all), join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(o), K.and.l(Bool.and(Hk.Code.free(x), Hk.Code.free(o)), Hk.Code.free(y), A.arm.l(Hk.Code.free(x), Hk.Code.free(o), Hk.Code.free(y), w)))), join(~limits, z0, o, n, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(o), K.and.l(Bool.and(Hk.Code.free(x), Hk.Code.free(o)), Hk.Code.free(y), A.arm.l(Hk.Code.free(x), Hk.Code.free(o), Hk.Code.free(y), w)))), join(~limits, z0, y, n, env, ks, ws, h, all, g, e, K.and.r(Bool.and(Hk.Code.free(x), Hk.Code.free(o)), Hk.Code.free(y), A.arm.l(Hk.Code.free(x), Hk.Code.free(o), Hk.Code.free(y), w)))), got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => A.arm.r(Hk.Code.free(Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), K.and.i(Bool.and(Hk.Code.free(Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all))), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), K.and.i(Hk.Code.free(Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all)), join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(o), K.and.l(Bool.and(Hk.Code.free(x), Hk.Code.free(o)), Hk.Code.free(y), A.arm.l(Hk.Code.free(x), Hk.Code.free(o), Hk.Code.free(y), w)))), join(~limits, z0, o, m, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(o), K.and.l(Bool.and(Hk.Code.free(x), Hk.Code.free(o)), Hk.Code.free(y), A.arm.l(Hk.Code.free(x), Hk.Code.free(o), Hk.Code.free(y), w))))), join(~limits, z0, y, m, env, ks, ws, h, all, g, e, K.and.r(Bool.and(Hk.Code.free(x), Hk.Code.free(o)), Hk.Code.free(y), A.arm.l(Hk.Code.free(x), Hk.Code.free(o), Hk.Code.free(y), w)))))))
    case +z0 Fl.Code.open{+a, +d}:
      got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.open{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, g, e, w))
    case +z0 Fl.Code.split{+q, +a, +d}:
      got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.split{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, g, e, w))
    case +z0 Fl.Code.unpair{+a, +d}:
      got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all, g, e, w))
    case +z0 Fl.Code.pair{+q, +a, +d}:
      got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.pair{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, g, e, w))
    case +z0 Fl.Code.data{+a, +d}:
      got(Sl.Gots.of([a], env, n), +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}), as => m => bool(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}, join(~limits, z0, d, m, env, ks, ws, h, all, g, e, w), join(~limits, z0, d, m, env, ks, ws, h, all, g, e, w)))
    case +z0 Fl.Code.rfl{+a, +d}:
      got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}, as => m => join(~limits, z0, d, m, env, ks, ws, h, all, g, e, w))
    case +z0 Fl.Code.mat{+a, +k, +x, +y}:
      got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), k, Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Hk.Code.free(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), join(~limits, z0, x, m, env, ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(y), w)), join(~limits, z0, y, m, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(y), w))))
    case +z0 Fl.Code.more{+a, +x, +y}:
      got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Hk.Code.free(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), join(~limits, z0, x, m, env, ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(y), w)), join(~limits, z0, y, m, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(y), w))))
    case +z0 Fl.Code.num{+t, +a, +x, +y}:
      got(Sl.Gots.of([a], env, n), +as => +m => Sl.Bool.code(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}), as => m => bool(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, join(~limits, z0, x, m, env, ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(y), w)), K.and.i(Hk.Code.free(Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(y), w)), join(~limits, z0, y, m, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(y), w)))))
    case +z0 Fl.Code.test{+r, +a, +b, +x, +y}:
      got(Sl.Gots.of([a, b], env, n), +as => +m => Fl.Code.test{r, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Hk.Code.free(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), join(~limits, z0, x, m, env, ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(y), w)), join(~limits, z0, y, m, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(y), w))))
    case +z0 Fl.Code.len{+a, +x, +y}:
      got(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Hk.Code.free(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(y), w)), join(~limits, z0, y, m, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(y), w))))
    case +z0 Fl.Code.at{+a, +k, +i, +x, +y}:
      got(Sl.Gots.of([a, k, i], env, n), +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Hk.Code.free(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(y), w)), join(~limits, z0, y, m, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(y), w))))
    case +z0 Fl.Code.put{+a, +k, +i, +v, +x, +y}:
      got(Sl.Gots.of([a, k, i, v], env, n), +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Hk.Code.free(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)), Hk.Code.free(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, g, e, K.and.l(Hk.Code.free(x), Hk.Code.free(y), w)), join(~limits, z0, y, m, env, ks, ws, h, all, g, e, K.and.r(Hk.Code.free(x), Hk.Code.free(y), w))))
    case 0n Fl.Code.ret{+a}:
      got(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, e, {==}))
    case 1n+(+p) Fl.Code.ret{+a}:
      sym(Sl.Env.sym(env, a), k => as => Sl.Held.code(ws, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), k => as => held(ws, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, g, e, f => bs => rest => Sl.Code.join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all), got(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, e, {==})), f => bs => rest => r => v => join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all, g, r, v)), got(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, e, {==})))
    case 0n Fl.Code.jump{+f, +xs}:
      got(Sl.Gots.of(xs, env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.jump{f, as}), as => m => helds(ws, Fl.Code.jump{f, as}, e, {==}))
    case 1n+(+p) Fl.Code.jump{+f, +xs}:
      got(Sl.Gots.of(xs, env, n), +as => +m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), as, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, as}), js => s => +i => Sl.Code.join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), as => m => next(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), as, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, as}), js => s => +i => Sl.Code.join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all), helds(ws, Fl.Code.jump{f, as}, e, {==}), js => s => i => join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all, g, e, {==})))
    case _ Fl.Code.eval{+a}:
      got(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}, e, {==}))
    case _ Fl.Code.app{+d, +f, +x}:
      got(Sl.Gots.of([f, x], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, e, {==}))
    case _ Fl.Code.apply{+t, +f, +p}:
      got(Sl.Gots.of([f, p], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, e, {==}))
    case _ Fl.Code.min{+a, +b}:
      got(Sl.Gots.of([a, b], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, e, {==}))
    case _ Fl.Code.stuck{}:
      helds(ws, Fl.Code.stuck{}, e, {==})

# the first instruction of a walk
def walk(t: Sl.Walk, +c: Fl.Code, w: Ok(c)) -> Ok(Sl.Walk.code(t, c)):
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

# FACT: the pushes of a joined block
def block(~limits: Cfg.Limits, b: Fl.Block, +h: Nt.Home, +all: Bls(), +g: Ok.all(all), +w: T(Hk.Block.free(b))) -> T(Hk.Block.free(Sl.Block.join(~limits, b, h, all))):
  match b:
    case Fl.Block{+f, +k, +n, +c}:
      +d = Sl.Code.join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all)
      walk(Sl.Walk.of(h, all, Fl.Block{f, k, n, c}), d, join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all, g, {==}, w))
