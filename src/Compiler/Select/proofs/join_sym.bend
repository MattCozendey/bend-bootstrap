# selection: what the joined code knows
# =====================================
#
# The levels of the old code, the frames that no code has made yet, and the facts on levels
# (join_env.bend: e and g).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./join_env.bend as E

# Levels
# ------

def Tupled(+vs: Fl.Val) -> Fl.Val:
  Fl.Val.ctor{Sl.Name.tuple(), vs}

# the value v is what s says in g. A constructor that has no cell yet is a pair
def Is(s: Sl.Sym, +g: Fl.Val, +v: Fl.Val) -> Data:
  match s:
    case Sl.Sym.atom{+a}:
      {Fl.Atom.val(g, a) == Some{v} : E.Mv()}
    case Sl.Sym.ctor{+k, +as}:
      K.P2({k == Sl.Name.tuple() : List<&2, Word(8n)>}, Hp.Ex(Fl.Val, +vs => K.P2({Fl.Atom.vals(g, as) == Some{vs} : E.Mv()}, K.P2({v == Tupled(vs) : Fl.Val}, E.T(Fl.Atoms.are_terms(g, as))))))

def is.ext(s: Sl.Sym, +g: Fl.Val, +g2: Fl.Val, +v: Fl.Val, +x: E.Ext(g, g2), h: Is(s, g, v)) -> Is(s, g2, v):
  match s:
    case Sl.Sym.atom{+a}:
      E.ext.val(g, g2, a, v, x, h)
    case Sl.Sym.ctor{+k, +as}:
      match h:
        case Tuple{p, Tuple{+vs, Tuple{q, Tuple{r, t}}}}:
          +y = {E.vals.self(as, g, g2, x) : E.Vals(as, g, as, g2)}
          (p, (vs, (E.vals.hold(as, g, as, g2, vs, y, q), (r, E.terms.hold(as, g, as, g2, y, t)))))

def Syms() -> Data:
  List<&2, Sl.Sym>

def Envs(env: Syms(), +g: Fl.Val, e: Fl.Val) -> Data:
  match env e:
    case Con{s, rest} Fl.Val.con{+v, e1}:
      K.P2(Is(s, g, v), Envs(rest, g, e1))
    case Nil{} Fl.Val.con{_, _}:
      Empty
    case Con{_, _} _:
      Empty
    case Nil{} _:
      Unit

def envs.ext(env: Syms(), +g: Fl.Val, +g2: Fl.Val, e: Fl.Val, +x: E.Ext(g, g2), h: Envs(env, g, e)) -> Envs(env, g2, e):
  match env e:
    case Con{+s, +rest} Fl.Val.con{+v, +e1}:
      (p, q) = h
      (is.ext(s, g, g2, v, x, p), envs.ext(rest, g, g2, e1, x, q))
    case Nil{} Fl.Val.con{+v, +e1}:
      Empty.absurd(Envs(Nil{}, g2, Fl.Val.con{v, e1}), h)
    case Con{+s, +rest} Fl.Val.lab{_}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.rfl{}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.opq{}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.tup{_, _, _}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.ctor{_, _}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.nat{_}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.u32{_}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.word{_, _}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.odd{_}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.fun{_, _}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.exp{_, _}:
      Empty.absurd(Empty, h)
    case Con{+s, +rest} Fl.Val.nil{}:
      Empty.absurd(Empty, h)
    case Nil{} Fl.Val.lab{_}:
      Unit{}
    case Nil{} Fl.Val.rfl{}:
      Unit{}
    case Nil{} Fl.Val.opq{}:
      Unit{}
    case Nil{} Fl.Val.tup{_, _, _}:
      Unit{}
    case Nil{} Fl.Val.ctor{_, _}:
      Unit{}
    case Nil{} Fl.Val.nat{_}:
      Unit{}
    case Nil{} Fl.Val.u32{_}:
      Unit{}
    case Nil{} Fl.Val.word{_, _}:
      Unit{}
    case Nil{} Fl.Val.odd{_}:
      Unit{}
    case Nil{} Fl.Val.fun{_, _}:
      Unit{}
    case Nil{} Fl.Val.exp{_, _}:
      Unit{}
    case Nil{} Fl.Val.nil{}:
      Unit{}

def envs.app(env: Syms(), e: Fl.Val, +more: Syms(), +vs: Fl.Val, +g: Fl.Val, h: Envs(env, g, e), k: Envs(more, g, vs)) -> Envs(List.append(&2, Sl.Sym, env, more), g, Fl.Val.append(e, vs)):
  match env e:
    case Con{+s, +rest} Fl.Val.con{+v, +e1}:
      (p, q) = h
      (p, envs.app(rest, e1, more, vs, g, q, k))
    case Nil{} Fl.Val.con{+v, +e1}:
      Empty.absurd(Envs(more, g, Fl.Val.con{v, Fl.Val.append(e1, vs)}), h)
    case Con{+s, +rest} Fl.Val.lab{_}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.rfl{}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.opq{}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.tup{_, _, _}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.ctor{_, _}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.nat{_}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.u32{_}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.word{_, _}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.odd{_}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.fun{_, _}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.exp{_, _}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Con{+s, +rest} Fl.Val.nil{}:
      Empty.absurd(Envs(Con{s, List.append(&2, Sl.Sym, rest, more)}, g, vs), h)
    case Nil{} Fl.Val.lab{_}:
      k
    case Nil{} Fl.Val.rfl{}:
      k
    case Nil{} Fl.Val.opq{}:
      k
    case Nil{} Fl.Val.tup{_, _, _}:
      k
    case Nil{} Fl.Val.ctor{_, _}:
      k
    case Nil{} Fl.Val.nat{_}:
      k
    case Nil{} Fl.Val.u32{_}:
      k
    case Nil{} Fl.Val.word{_, _}:
      k
    case Nil{} Fl.Val.odd{_}:
      k
    case Nil{} Fl.Val.fun{_, _}:
      k
    case Nil{} Fl.Val.exp{_, _}:
      k
    case Nil{} Fl.Val.nil{}:
      k

# what a level is
def May(m: Maybe<&2, Fl.Val>, s: Sl.Sym, +g: Fl.Val) -> Data:
  match m:
    case Some{+v}:
      Is(s, g, v)
    case None{}:
      {s == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}

def level.at(env: Syms(), e: Fl.Val, i: Nat, +g: Fl.Val, h: Envs(env, g, e)) -> May(Fl.Val.at(e, i), Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, env, i), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}), g):
  match env e i:
    case Con{+s, +rest} Fl.Val.con{+v, +e1} 0n:
      (p, _) = h
      p
    case Con{+s, +rest} Fl.Val.con{+v, +e1} 1n+(+j):
      (_, q) = h
      level.at(rest, e1, j, g, q)
    case Nil{} Fl.Val.con{+v, +e1} +j:
      Empty.absurd(May(Fl.Val.at(Fl.Val.con{v, e1}, j), Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Nil{}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}), g), h)
    case Con{+s, +rest} Fl.Val.lab{_} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.rfl{} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.opq{} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.tup{_, _, _} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.ctor{_, _} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.nat{_} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.u32{_} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.word{_, _} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.odd{_} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.fun{_, _} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.exp{_, _} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Con{+s, +rest} Fl.Val.nil{} +j:
      Empty.absurd({Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, Con{s, rest}, j), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}) == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)
    case Nil{} Fl.Val.lab{_} 0n:
      {==}
    case Nil{} Fl.Val.rfl{} 0n:
      {==}
    case Nil{} Fl.Val.opq{} 0n:
      {==}
    case Nil{} Fl.Val.tup{_, _, _} 0n:
      {==}
    case Nil{} Fl.Val.ctor{_, _} 0n:
      {==}
    case Nil{} Fl.Val.nat{_} 0n:
      {==}
    case Nil{} Fl.Val.u32{_} 0n:
      {==}
    case Nil{} Fl.Val.word{_, _} 0n:
      {==}
    case Nil{} Fl.Val.odd{_} 0n:
      {==}
    case Nil{} Fl.Val.fun{_, _} 0n:
      {==}
    case Nil{} Fl.Val.exp{_, _} 0n:
      {==}
    case Nil{} Fl.Val.nil{} 0n:
      {==}
    case Nil{} Fl.Val.lab{_} 1n+_:
      {==}
    case Nil{} Fl.Val.rfl{} 1n+_:
      {==}
    case Nil{} Fl.Val.opq{} 1n+_:
      {==}
    case Nil{} Fl.Val.tup{_, _, _} 1n+_:
      {==}
    case Nil{} Fl.Val.ctor{_, _} 1n+_:
      {==}
    case Nil{} Fl.Val.nat{_} 1n+_:
      {==}
    case Nil{} Fl.Val.u32{_} 1n+_:
      {==}
    case Nil{} Fl.Val.word{_, _} 1n+_:
      {==}
    case Nil{} Fl.Val.odd{_} 1n+_:
      {==}
    case Nil{} Fl.Val.fun{_, _} 1n+_:
      {==}
    case Nil{} Fl.Val.exp{_, _} 1n+_:
      {==}
    case Nil{} Fl.Val.nil{} 1n+_:
      {==}

def level(a: Fl.Atom, +env: Syms(), +e: Fl.Val, +g: Fl.Val, h: Envs(env, g, e)) -> May(Fl.Atom.val(e, a), Sl.Env.sym(env, a), g):
  match a:
    case Fl.Atom.loc{+i}:
      level.at(env, e, i, g, h)
    case Fl.Atom.imm{_}:
      {==}

def level.is(+a: Fl.Atom, +env: Syms(), +e: Fl.Val, +g: Fl.Val, +v: Fl.Val, h: Envs(env, g, e), x: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}) -> Is(Sl.Env.sym(env, a), g, v):
  %x : May(_, Sl.Env.sym(env, a), g)
  level(a, env, e, g, h)

# r levels more, which g has at its end
def envs.locs(r: Nat, vs: Fl.Val, +g: Fl.Val, n: Nat, +l: {Fl.Val.length(g) == n : Nat}, m: {r == Fl.Val.length(vs) : Nat}) -> Envs(Sl.Syms.atoms(Sl.Locs.from(r, n)), Fl.Val.append(g, vs), vs):
  match r vs:
    case 1n+(+p) Fl.Val.con{+v, +vs1}:
      ((%l : {Fl.Val.at(Fl.Val.append(g, Fl.Val.con{v, vs1}), _) == Some{v} : E.Mv()}; E.at.app(g, v, vs1)),
        (%E.app.snoc(g, v, vs1) : Envs(Sl.Syms.atoms(Sl.Locs.from(p, 1n+n)), _, vs1);
        envs.locs(p, vs1, Fl.Val.snoc(g, v), 1n+n, Equal.trans(Nat, Fl.Val.length(Fl.Val.snoc(g, v)), 1n+Fl.Val.length(g), 1n+n, E.len.snoc(g, v), Equal.cong(Nat, Nat, x => 1n+x, Fl.Val.length(g), n, l)), K.succ.inj(p, Fl.Val.length(vs1), m))))
    case 0n Fl.Val.con{+v, +vs1}:
      K.zero.succ(Envs(Nil{}, Fl.Val.append(g, Fl.Val.con{v, vs1}), Fl.Val.con{v, vs1}), Fl.Val.length(vs1), m)
    case 0n Fl.Val.lab{_}:
      Unit{}
    case 0n Fl.Val.rfl{}:
      Unit{}
    case 0n Fl.Val.opq{}:
      Unit{}
    case 0n Fl.Val.tup{_, _, _}:
      Unit{}
    case 0n Fl.Val.ctor{_, _}:
      Unit{}
    case 0n Fl.Val.nat{_}:
      Unit{}
    case 0n Fl.Val.u32{_}:
      Unit{}
    case 0n Fl.Val.word{_, _}:
      Unit{}
    case 0n Fl.Val.odd{_}:
      Unit{}
    case 0n Fl.Val.fun{_, _}:
      Unit{}
    case 0n Fl.Val.exp{_, _}:
      Unit{}
    case 0n Fl.Val.nil{}:
      Unit{}
    case 1n+(+p) Fl.Val.lab{_}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.rfl{}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.opq{}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.tup{_, _, _}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.ctor{_, _}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.nat{_}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.u32{_}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.word{_, _}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.odd{_}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.fun{_, _}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.exp{_, _}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))
    case 1n+(+p) Fl.Val.nil{}:
      K.zero.succ(Empty, p, Equal.sym(Nat, 1n+p, 0n, m))

# the fields of a pair are levels
def envs.atoms(as: List<&2, Fl.Atom>, +g: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(g, as) == Some{vs} : E.Mv()}) -> Envs(Sl.Syms.atoms(as), g, vs):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : Envs(Nil{}, g, _)
      Unit{}
    case Con{+a, +as1}:
      E.cons.some(Fl.Atom.val(g, a), Fl.Atom.vals(g, as1), vs, Envs(Sl.Syms.atoms(Con{a, as1}), g, vs), h, x => xs => p => q => r =>
        (%Equal.sym(Fl.Val, vs, Fl.Val.con{x, xs}, r) : Envs(Sl.Syms.atoms(Con{a, as1}), g, _); (p, envs.atoms(as1, g, xs, q))))

def atoms.len(as: List<&2, Fl.Atom>, +g: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(g, as) == Some{vs} : E.Mv()}) -> {List.length(&2, Fl.Atom, as) == Fl.Val.length(vs) : Nat}:
  match as:
    case Nil{}:
      Equal.cong(Fl.Val, Nat, x => Fl.Val.length(x), Fl.Val.nil{}, vs, K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h))
    case Con{+a, +as1}:
      E.cons.some(Fl.Atom.val(g, a), Fl.Atom.vals(g, as1), vs, {1n+List.length(&2, Fl.Atom, as1) == Fl.Val.length(vs) : Nat}, h, x => xs => p => q => r =>
        (%Equal.sym(Fl.Val, vs, Fl.Val.con{x, xs}, r) : {1n+List.length(&2, Fl.Atom, as1) == Fl.Val.length(_) : Nat}; Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Atom, as1), Fl.Val.length(xs), atoms.len(as1, g, xs, q))))

# Frames
# ------

def Frs() -> Data:
  List<&2, Fl.Frame>

# F: the frames of the old code, G: those of the joined one, which lack the frames ws
def Helds(ws: List<&2, Sl.Held>, +g: Fl.Val, +G: Frs(), +F: Frs()) -> Data:
  match ws:
    case Nil{}:
      {G == F : Frs()}
    case Con{Sl.Held{+f, +as}, rest}:
      Hp.Ex(Fl.Val, +vs => Hp.Ex(Frs(), +F1 => K.P2({Fl.Atom.vals(g, as) == Some{vs} : E.Mv()}, K.P2({F == Con{Fl.Frame{f, vs}, F1} : Frs()}, Helds(rest, g, G, F1)))))

def helds.ext(ws: List<&2, Sl.Held>, +g: Fl.Val, +g2: Fl.Val, +G: Frs(), +F: Frs(), +x: E.Ext(g, g2), h: Helds(ws, g, G, F)) -> Helds(ws, g2, G, F):
  match ws:
    case Nil{}:
      h
    case Con{Sl.Held{+f, +as}, +rest}:
      match h:
        case Tuple{+vs, Tuple{+F1, Tuple{p, Tuple{q, r}}}}:
          (vs, (F1, (E.vals.hold(as, g, as, g2, vs, E.vals.self(as, g, g2, x), p), (q, helds.ext(rest, g, g2, G, F1, x, r)))))

# Operations
# ----------

def val2(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +v: Fl.Val, -G: Type, h: {Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => f(x, y))) == Some{v} : E.Mv()},
  k: @+x: Fl.Val -> @+y: Fl.Val -> @p: {a == Some{x} : E.Mv()} -> @q: {b == Some{y} : E.Mv()} -> G) -> G:
  match a b:
    case Some{+x} Some{+y}:
      k(x, y, {==}, {==})
    case Some{+x} None{}:
      E.none.at(G, v, h)
    case None{} +b0:
      E.none.at(G, v, h)

def Atms() -> Data:
  List<&2, Fl.Atom>

def nth(as: List<&2, Fl.Atom>, +e: Fl.Val, bs: List<&2, Fl.Atom>, +g: Fl.Val, i: Nat, h: E.Vals(as, e, bs, g)) -> E.Hold(Fl.Atom.val(e, Sl.Atoms.nth(as, i)), g, Sl.Atoms.nth(bs, i)):
  match as bs i:
    case Nil{} Nil{} 0n:
      {==}
    case Nil{} Nil{} 1n+_:
      {==}
    case Con{+a, +as1} Con{+b, +bs1} 0n:
      (p, _) = h
      E.held.of(a, e, b, g, p)
    case Con{+a, +as1} Con{+b, +bs1} 1n+(+j):
      (_, q) = h
      nth(as1, e, bs1, g, j, q)
    case Nil{} Con{+b, +bs1} +j:
      Empty.absurd(E.Hold(Fl.Atom.val(e, Sl.Atoms.nth(Nil{}, j)), g, Sl.Atoms.nth(Con{b, bs1}, j)), h)
    case Con{+a, +as1} Nil{} +j:
      Empty.absurd(E.Hold(Fl.Atom.val(e, Sl.Atoms.nth(Con{a, as1}, j)), g, Sl.Atoms.nth(Nil{}, j)), h)

# the second atom, which holds the size of an array
def nth.kept(-e: Fl.Val, -g: Fl.Val, as: List<&2, Fl.Atom>, bs: List<&2, Fl.Atom>, i: Nat, h: E.Vals(as, e, bs, g)) -> E.Kept(Sl.Atoms.nth(as, i), Sl.Atoms.nth(bs, i)):
  match as bs i:
    case Nil{} Nil{} 0n:
      {==}
    case Nil{} Nil{} 1n+_:
      {==}
    case Con{+a, +as1} Con{+b, +bs1} 0n:
      match h:
        case Tuple{Tuple{_, k}, _}:
          k
    case Con{+a, +as1} Con{+b, +bs1} 1n+(+j):
      (_, q) = h
      nth.kept(e, g, as1, bs1, j, q)
    case Nil{} Con{+b, +bs1} +j:
      Empty.absurd(E.Kept(Sl.Atoms.nth(Nil{}, j), Sl.Atoms.nth(Con{b, bs1}, j)), h)
    case Con{+a, +as1} Nil{} +j:
      Empty.absurd(E.Kept(Sl.Atoms.nth(Con{a, as1}, j), Sl.Atoms.nth(Nil{}, j)), h)

def two.hold(a: Maybe<&2, Fl.Val>, b: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +g: Fl.Val, +b0: Fl.Atom, +b1: Fl.Atom, +v: Fl.Val, h0: E.Hold(a, g, b0), h1: E.Hold(b, g, b1),
  r: {Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => f(x, y))) == Some{v} : E.Mv()}) -> {Fl.Atom.val2(g, b0, b1, f) == Some{v} : E.Mv()}:
  match a b:
    case Some{+x} Some{+y}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b0), Some{x}, h0) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(g, b1), y0 => f(x0, y0))) == Some{v} : E.Mv()}
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b1), Some{y}, h1) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, y0 => f(x, y0)) == Some{v} : E.Mv()}
      r
    case Some{+x} None{}:
      E.none.at({Fl.Atom.val2(g, b0, b1, f) == Some{v} : E.Mv()}, v, r)
    case None{} +c:
      E.none.at({Fl.Atom.val2(g, b0, b1, f) == Some{v} : E.Mv()}, v, r)

def one.hold(a: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val, +g: Fl.Val, +b0: Fl.Atom, +v: Fl.Val, h0: E.Hold(a, g, b0), r: {Maybe.map(&2, Fl.Val, Fl.Val, f, a) == Some{v} : E.Mv()}) ->
  {Maybe.map(&2, Fl.Val, Fl.Val, f, Fl.Atom.val(g, b0)) == Some{v} : E.Mv()}:
  match a:
    case Some{+x}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b0), Some{x}, h0) : {Maybe.map(&2, Fl.Val, Fl.Val, f, _) == Some{v} : E.Mv()}
      r
    case None{}:
      E.none.at({Maybe.map(&2, Fl.Val, Fl.Val, f, Fl.Atom.val(g, b0)) == Some{v} : E.Mv()}, v, r)

def map.hold(-f: Fl.Val -> Fl.Val, +as: List<&2, Fl.Atom>, +e: Fl.Val, +bs: List<&2, Fl.Atom>, +g: Fl.Val, +v: Fl.Val, h: E.Vals(as, e, bs, g), +r: {Maybe.map(&2, Fl.Val, Fl.Val, f, Fl.Atom.vals(e, as)) == Some{v} : E.Mv()}) ->
  {Maybe.map(&2, Fl.Val, Fl.Val, f, Fl.Atom.vals(g, bs)) == Some{v} : E.Mv()}:
  E.opt(Fl.Val, Fl.Atom.vals(e, as), {Maybe.map(&2, Fl.Val, Fl.Val, f, Fl.Atom.vals(g, bs)) == Some{v} : E.Mv()},
    n => E.none.at({Maybe.map(&2, Fl.Val, Fl.Val, f, Fl.Atom.vals(g, bs)) == Some{v} : E.Mv()}, v, (%n : {Maybe.map(&2, Fl.Val, Fl.Val, f, _) == Some{v} : E.Mv()}; r)),
    +vs => +y => (%Equal.sym(E.Mv(), Fl.Atom.vals(g, bs), Some{vs}, E.vals.hold(as, e, bs, g, vs, h, y)) : {Maybe.map(&2, Fl.Val, Fl.Val, f, _) == Some{v} : E.Mv()}; (%y : {Maybe.map(&2, Fl.Val, Fl.Val, f, _) == Some{v} : E.Mv()}; r)))

def pick.go(c: Bool, +e: Fl.Val, +g: Fl.Val, +x: Fl.Atom, +y: Fl.Atom, +x1: Fl.Atom, +y1: Fl.Atom, +v: Fl.Val, hx: E.Hold(Fl.Atom.val(e, x), g, x1), hy: E.Hold(Fl.Atom.val(e, y), g, y1), r: {Fl.Atom.val(e, Fl.Pick.atom(c, x, y)) == Some{v} : E.Mv()}) ->
  {Fl.Atom.val(g, Fl.Pick.atom(c, x1, y1)) == Some{v} : E.Mv()}:
  match c:
    case True{}:
      E.hold.of(Fl.Atom.val(e, x), g, x1, v, hx, r)
    case False{}:
      E.hold.of(Fl.Atom.val(e, y), g, y1, v, hy, r)

def pick.hold(+r: Nt.Rel, a: Maybe<&2, Fl.Val>, b: Maybe<&2, Fl.Val>, +e: Fl.Val, +g: Fl.Val, +a1: Fl.Atom, +b1: Fl.Atom, +x: Fl.Atom, +y: Fl.Atom, +x1: Fl.Atom, +y1: Fl.Atom, +v: Fl.Val, ha: E.Hold(a, g, a1), hb: E.Hold(b, g, b1),
  +hx: E.Hold(Fl.Atom.val(e, x), g, x1), +hy: E.Hold(Fl.Atom.val(e, y), g, y1), +q: {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, a, b), c => Fl.Atom.val(e, Fl.Pick.atom(c, x, y))) == Some{v} : E.Mv()}) ->
  {Fl.Op.run(Fl.Op.pick{r, a1, b1, x1, y1}, g) == Some{v} : E.Mv()}:
  match a b:
    case Some{+u} Some{+w}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, a1), Some{u}, ha) : {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, _, Fl.Atom.val(g, b1)), c => Fl.Atom.val(g, Fl.Pick.atom(c, x1, y1))) == Some{v} : E.Mv()}
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b1), Some{w}, hb) : {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, Some{u}, _), c => Fl.Atom.val(g, Fl.Pick.atom(c, x1, y1))) == Some{v} : E.Mv()}
      E.opt(Bool, Fl.Rel.run(r, u, w), {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.run(r, u, w), c => Fl.Atom.val(g, Fl.Pick.atom(c, x1, y1))) == Some{v} : E.Mv()},
        n => E.none.at({Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.run(r, u, w), c => Fl.Atom.val(g, Fl.Pick.atom(c, x1, y1))) == Some{v} : E.Mv()}, v, (%n : {Maybe.bind(&2, Bool, Fl.Val, _, c => Fl.Atom.val(e, Fl.Pick.atom(c, x, y))) == Some{v} : E.Mv()}; q)),
        +c => +z => (%Equal.sym(Maybe<&2, Bool>, Fl.Rel.run(r, u, w), Some{c}, z) : {Maybe.bind(&2, Bool, Fl.Val, _, c0 => Fl.Atom.val(g, Fl.Pick.atom(c0, x1, y1))) == Some{v} : E.Mv()};
          pick.go(c, e, g, x, y, x1, y1, v, hx, hy, (%z : {Maybe.bind(&2, Bool, Fl.Val, _, c0 => Fl.Atom.val(e, Fl.Pick.atom(c0, x, y))) == Some{v} : E.Mv()}; q))))
    case Some{+u} None{}:
      E.none.at({Fl.Op.run(Fl.Op.pick{r, a1, b1, x1, y1}, g) == Some{v} : E.Mv()}, v, q)
    case None{} +c:
      E.none.at({Fl.Op.run(Fl.Op.pick{r, a1, b1, x1, y1}, g) == Some{v} : E.Mv()}, v, q)

# o does the same with other atoms of the same values
def op.hold(o: Fl.Op, +e: Fl.Val, +bs: List<&2, Fl.Atom>, +g: Fl.Val, +v: Fl.Val, +h: E.Vals(Sl.Op.atoms(o), e, bs, g), r: {Fl.Op.run(o, e) == Some{v} : E.Mv()}) -> {Fl.Op.run(Sl.Op.on(o, bs), g) == Some{v} : E.Mv()}:
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      two.hold(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.tup{q, x, y}}, g, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n), v, nth([a, b], e, bs, g, 0n, h), nth([a, b], e, bs, g, 1n, h), r)
    case Fl.Op.con{+a, +b}:
      two.hold(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.con{x, y}}, g, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n), v, nth([a, b], e, bs, g, 0n, h), nth([a, b], e, bs, g, 1n, h), r)
    case Fl.Op.ctor{+k, +as}:
      map.hold(vs => Fl.Val.pack(k, vs), as, e, bs, g, v, h, r)
    case Fl.Op.fun{+f, +as}:
      map.hold(vs => Fl.Val.fun{f, vs}, as, e, bs, g, v, h, r)
    case Fl.Op.exp{+f, +as}:
      map.hold(vs => Fl.Val.exp{f, vs}, as, e, bs, g, v, h, r)
    case Fl.Op.prim{+p, +a, +b}:
      two.hold(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Prim.run(p, x, y), g, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n), v, nth([a, b], e, bs, g, 0n, h), nth([a, b], e, bs, g, 1n, h), r)
    case Fl.Op.pick{+r0, +a, +b, +x, +y}:
      pick.hold(r0, Fl.Atom.val(e, a), Fl.Atom.val(e, b), e, g, Sl.Atoms.nth(bs, 0n), Sl.Atoms.nth(bs, 1n), x, y, Sl.Atoms.nth(bs, 2n), Sl.Atoms.nth(bs, 3n), v, nth([a, b, x, y], e, bs, g, 0n, h), nth([a, b, x, y], e, bs, g, 1n, h), nth([a, b, x, y], e, bs, g, 2n, h), nth([a, b, x, y], e, bs, g, 3n, h), r)
    case Fl.Op.whole{+x}:
      one.hold(Fl.Atom.val(e, x), w => Fl.Val.whole(w), g, Sl.Atoms.nth(bs, 0n), v, nth([x], e, bs, g, 0n, h), r)

def on.self(o: Fl.Op) -> {Sl.Op.on(o, Sl.Op.atoms(o)) == o : Fl.Op}:
  match o:
    case Fl.Op.tup{_, _, _}:
      {==}
    case Fl.Op.con{_, _}:
      {==}
    case Fl.Op.whole{_}:
      {==}
    case Fl.Op.ctor{_, _}:
      {==}
    case Fl.Op.fun{_, _}:
      {==}
    case Fl.Op.exp{_, _}:
      {==}
    case Fl.Op.prim{_, _, _}:
      {==}
    case Fl.Op.pick{_, _, _, _, _}:
      {==}

def op.ext(+o: Fl.Op, +g: Fl.Val, +g2: Fl.Val, +v: Fl.Val, x: E.Ext(g, g2), r: {Fl.Op.run(o, g) == Some{v} : E.Mv()}) -> {Fl.Op.run(o, g2) == Some{v} : E.Mv()}:
  %on.self(o) : {Fl.Op.run(_, g2) == Some{v} : E.Mv()}
  op.hold(o, g, Sl.Op.atoms(o), g2, v, E.vals.self(Sl.Op.atoms(o), g, g2, x), r)

def number.hold(+e: Fl.Val, +a: Fl.Atom, +g: Fl.Val, +b: Fl.Atom, m: Maybe<&2, Fl.Val>, +q: {Fl.Atom.val(e, a) == m : E.Mv()}, h: E.Hold(m, g, b), t: E.T(Fl.Atom.is_number(e, a))) -> E.T(Fl.Atom.is_number(g, b)):
  match m:
    case Some{+v}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, h) : E.T(Maybe.is_some(&2, Nt.Number, Fl.Val.number(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))))
      (%q : E.T(Maybe.is_some(&2, Nt.Number, Fl.Val.number(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))); t)
    case None{}:
      K.ff(E.T(Fl.Atom.is_number(g, b)), (%q : E.T(Maybe.is_some(&2, Nt.Number, Fl.Val.number(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))); t))

def second.hold(b: Bool, +e: Fl.Val, +a: Fl.Atom, +g: Fl.Val, +a1: Fl.Atom, h: E.Hold(Fl.Atom.val(e, a), g, a1), t: E.T(Fl.Second.is_fine(b, e, a))) -> E.T(Fl.Second.is_fine(b, g, a1)):
  match b:
    case True{}:
      number.hold(e, a, g, a1, Fl.Atom.val(e, a), {==}, h, t)
    case False{}:
      {==}

def op.fine(o: Fl.Op, +e: Fl.Val, +bs: List<&2, Fl.Atom>, +g: Fl.Val, +h: E.Vals(Sl.Op.atoms(o), e, bs, g), +t: E.T(Fl.Op.is_fine(o, e))) -> E.T(Fl.Op.is_fine(Sl.Op.on(o, bs), g)):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      K.and.i(Fl.Atom.is_term(g, Sl.Atoms.nth(bs, 0n)), Fl.Atom.is_term(g, Sl.Atoms.nth(bs, 1n)), E.term.hold(e, a, g, Sl.Atoms.nth(bs, 0n), nth([a, b], e, bs, g, 0n, h), K.and.l(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), t)),
        E.term.hold(e, b, g, Sl.Atoms.nth(bs, 1n), nth([a, b], e, bs, g, 1n, h), K.and.r(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), t)))
    case Fl.Op.con{+a, +b}:
      E.term.hold(e, a, g, Sl.Atoms.nth(bs, 0n), nth([a, b], e, bs, g, 0n, h), t)
    case Fl.Op.ctor{+k, +as}:
      E.terms.hold(as, e, bs, g, h, t)
    case Fl.Op.fun{+f, +as}:
      {==}
    case Fl.Op.exp{+f, +as}:
      {==}
    case Fl.Op.prim{+p, +a, +b}:
      second.hold(Nt.Prim.is_two(p), e, b, g, Sl.Atoms.nth(bs, 1n), nth([a, b], e, bs, g, 1n, h), t)
    case Fl.Op.pick{+r0, +a, +b, +x, +y}:
      second.hold(Nt.Rel.is_two(r0), e, b, g, Sl.Atoms.nth(bs, 1n), nth([a, b, x, y], e, bs, g, 1n, h), t)
    case Fl.Op.whole{+x}:
      E.term.hold(e, x, g, Sl.Atoms.nth(bs, 0n), nth([x], e, bs, g, 0n, h), t)

# Facts
# -----

def Knowns(ks: List<&2, Sl.Known>, +g: Fl.Val) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Sl.Known.op{+i, +o}, rest}:
      K.P2(Hp.Ex(Fl.Val, +v => K.P2({Fl.Val.at(g, i) == Some{v} : E.Mv()}, {Fl.Op.run(o, g) == Some{v} : E.Mv()})), Knowns(rest, g))
    case Con{Sl.Known.u32{+i}, rest}:
      K.P2(Hp.Ex(U32, +x => {Fl.Val.at(g, i) == Some{Fl.Val.u32{x}} : E.Mv()}), Knowns(rest, g))

def knowns.ext(ks: List<&2, Sl.Known>, +g: Fl.Val, +g2: Fl.Val, +x: E.Ext(g, g2), h: Knowns(ks, g)) -> Knowns(ks, g2):
  match ks:
    case Nil{}:
      Unit{}
    case Con{Sl.Known.op{+i, +o}, +rest}:
      match h:
        case Tuple{Tuple{+v, Tuple{p, q}}, r}:
          ((v, (E.ext.at(g, g2, i, v, x, p), op.ext(o, g, g2, v, x, q))), knowns.ext(rest, g, g2, x, r))
    case Con{Sl.Known.u32{+i}, +rest}:
      match h:
        case Tuple{Tuple{+n, p}, r}:
          ((n, E.ext.at(g, g2, i, Fl.Val.u32{n}, x, p)), knowns.ext(rest, g, g2, x, r))
