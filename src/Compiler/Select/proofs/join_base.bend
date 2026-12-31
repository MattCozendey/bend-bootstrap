# selection: levels that an instruction binds
# ===========================================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./join_spec.bend as Js
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ./join_run.bend as Rn
import ./join_last.bend as La

# Codes
# -----

def At(+c: Fl.Code, +e: Fl.Val, +F: Y.Frs()) -> Fl.Step:
  Fl.Step.next{Fl.State{c, e, F}}

# the rest c of the old code goes with what joining makes of it
def Ih(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +c: Fl.Code, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs()) -> Type:
  @+n: Nat -> @+env: Y.Syms() -> @+ks: La.Ks() -> @+ws: La.Hs() -> @+e: Fl.Val -> @+g: Fl.Val -> @+F: Y.Frs() -> @+i: La.Inv(n, env, ks, ws, e, g, F, G) ->
    Rn.Seg(~limits, p, At(c, e, F), At(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G))

# New levels
# ----------

# as many levels more as vs has values
def inv.app(-p: Fs.Prog, +r: Nat, +vs: Fl.Val, +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +m: {r == Fl.Val.length(vs) : Nat}) -> La.Inv(Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, Fl.Val.append(e, vs), Fl.Val.append(g, vs), F, G):
  +l = {La.inv.len(n, env, ks, ws, e, g, F, G, i) : {Fl.Val.length(g) == n : Nat}}
  +x = {E.ext.app(g, vs) : E.Ext(g, Fl.Val.append(g, vs))}
  (Equal.trans(Nat, Fl.Val.length(Fl.Val.append(g, vs)), Nat.add(Fl.Val.length(g), Fl.Val.length(vs)), Nat.add(r, n), E.len.app(g, vs),
      (%Equal.sym(Nat, r, Fl.Val.length(vs), m) : {Nat.add(Fl.Val.length(g), Fl.Val.length(vs)) == Nat.add(_, n) : Nat}; %l : {Nat.add(Fl.Val.length(g), Fl.Val.length(vs)) == Nat.add(Fl.Val.length(vs), _) : Nat}; K.add.comm(Fl.Val.length(g), Fl.Val.length(vs)))),
    (Y.envs.app(env, e, Sl.Syms.atoms(Sl.Locs.from(r, n)), vs, Fl.Val.append(g, vs), Y.envs.ext(env, g, Fl.Val.append(g, vs), e, x, La.inv.env(n, env, ks, ws, e, g, F, G, i)), Y.envs.locs(r, vs, g, n, l, m)),
      (Y.knowns.ext(ks, g, Fl.Val.append(g, vs), x, La.inv.ks(n, env, ks, ws, e, g, F, G, i)), Y.helds.ext(ws, g, Fl.Val.append(g, vs), G, F, x, La.inv.ws(n, env, ks, ws, e, g, F, G, i)))))

def One(+x: Fl.Val) -> Fl.Val:
  Fl.Val.con{x, Fl.Val.nil{}}

def Snoc2(+g: Fl.Val, +x: Fl.Val, +y: Fl.Val) -> Fl.Val:
  Fl.Val.snoc(Fl.Val.snoc(g, x), y)

def Snoc3(+g: Fl.Val, +x: Fl.Val, +y: Fl.Val, +w: Fl.Val) -> Fl.Val:
  Fl.Val.snoc(Snoc2(g, x, y), w)

def app.two(+g: Fl.Val, +x: Fl.Val, +y: Fl.Val) -> {Fl.Val.append(g, Fl.Val.con{x, One(y)}) == Snoc2(g, x, y) : Fl.Val}:
  %E.app.snoc(g, x, One(y)) : {_ == Snoc2(g, x, y) : Fl.Val}
  E.snoc.app(Fl.Val.snoc(g, x), y)

def app.three(+g: Fl.Val, +x: Fl.Val, +y: Fl.Val, +w: Fl.Val) -> {Fl.Val.append(g, Fl.Val.con{x, Fl.Val.con{y, One(w)}}) == Snoc3(g, x, y, w) : Fl.Val}:
  %E.app.snoc(g, x, Fl.Val.con{y, One(w)}) : {_ == Snoc3(g, x, y, w) : Fl.Val}
  app.two(Fl.Val.snoc(g, x), y, w)

def inv.one(-p: Fs.Prog, +G: Y.Frs(), +x: Fl.Val, +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G)) -> La.Inv(1n+n, Sl.Syms.more(env, 1n, n), ks, ws, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, G):
  %E.snoc.app(e, x) : La.Inv(1n+n, Sl.Syms.more(env, 1n, n), ks, ws, _, Fl.Val.snoc(g, x), F, G)
  %E.snoc.app(g, x) : La.Inv(1n+n, Sl.Syms.more(env, 1n, n), ks, ws, Fl.Val.append(e, One(x)), _, F, G)
  inv.app(p, 1n, One(x), G, n, env, ks, ws, e, g, F, i, {==})

def inv.two(-p: Fs.Prog, +G: Y.Frs(), +x: Fl.Val, +y: Fl.Val, +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G)) -> La.Inv(2n+n, Sl.Syms.more(env, 2n, n), ks, ws, Snoc2(e, x, y), Snoc2(g, x, y), F, G):
  %app.two(e, x, y) : La.Inv(2n+n, Sl.Syms.more(env, 2n, n), ks, ws, _, Snoc2(g, x, y), F, G)
  %app.two(g, x, y) : La.Inv(2n+n, Sl.Syms.more(env, 2n, n), ks, ws, Fl.Val.append(e, Fl.Val.con{x, One(y)}), _, F, G)
  inv.app(p, 2n, Fl.Val.con{x, One(y)}, G, n, env, ks, ws, e, g, F, i, {==})

def inv.three(-p: Fs.Prog, +G: Y.Frs(), +x: Fl.Val, +y: Fl.Val, +w: Fl.Val, +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G)) -> La.Inv(3n+n, Sl.Syms.more(env, 3n, n), ks, ws, Snoc3(e, x, y, w), Snoc3(g, x, y, w), F, G):
  %app.three(e, x, y, w) : La.Inv(3n+n, Sl.Syms.more(env, 3n, n), ks, ws, _, Snoc3(g, x, y, w), F, G)
  %app.three(g, x, y, w) : La.Inv(3n+n, Sl.Syms.more(env, 3n, n), ks, ws, Fl.Val.append(e, Fl.Val.con{x, Fl.Val.con{y, One(w)}}), _, F, G)
  inv.app(p, 3n, Fl.Val.con{x, Fl.Val.con{y, One(w)}}, G, n, env, ks, ws, e, g, F, i, {==})

# levels of the old code that the new one does not need
def inv.more(+more: Y.Syms(), +vs: Fl.Val, +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), h: Y.Envs(more, g, vs)) -> La.Inv(n, List.append(&2, Sl.Sym, env, more), ks, ws, Fl.Val.append(e, vs), g, F, G):
  (La.inv.len(n, env, ks, ws, e, g, F, G, i), (Y.envs.app(env, e, more, vs, g, La.inv.env(n, env, ks, ws, e, g, F, G, i), h), (La.inv.ks(n, env, ks, ws, e, g, F, G, i), La.inv.ws(n, env, ks, ws, e, g, F, G, i))))

def inv.knows(+k2: La.Ks(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), h: Y.Knowns(k2, g)) -> La.Inv(n, env, k2, ws, e, g, F, G):
  (La.inv.len(n, env, ks, ws, e, g, F, G, i), (La.inv.env(n, env, ks, ws, e, g, F, G, i), (h, La.inv.ws(n, env, ks, ws, e, g, F, G, i))))

# Atoms
# -----

# the atoms as of an instruction, in the new code
def gotten(~limits: Cfg.Limits, +p: Fs.Prog, +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +as: Y.Atms(), +s: Fl.Step, go: List<&2, Fl.Atom> -> Nat -> Fl.Code,
  k: @+m: Nat -> @+g1: Fl.Val -> @+bs: Y.Atms() -> @+j: La.Inv(m, env, ks, ws, e, g1, F, G) -> @+v: E.Vals(as, e, bs, g1) -> Rn.Seg(~limits, p, s, At(go(bs, m), g1, G))) -> Rn.Seg(~limits, p, s, At(Sl.Got.code(Sl.Gots.of(as, env, n), go), g, G)):
  +l = {La.inv.len(n, env, ks, ws, e, g, F, G, i) : {Fl.Val.length(g) == n : Nat}}
  Rn.got(~limits, Sl.Gots.of(as, env, n), p, s, go, as, e, g, G, G.gots(as, env, n, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i), l),
    g1 => bs => m => x => l1 => v => k(m, g1, bs, La.inv.ext(n, env, ks, ws, e, g, F, G, i, m, g1, x, l1), v))
