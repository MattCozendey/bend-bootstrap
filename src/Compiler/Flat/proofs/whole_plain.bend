# flat: the plain blocks of whole code (Cd.Def.whole)
# ====================================================
#
# Cd.Code.whole changes only the pair quantity Q2 to Q1. None of the static invariants of
# Flat (Calm, Cost, Under, Code.only, Code.funs, Bytes.cost, Saves, Slim) inspects that
# quantity, so every plain-block law lifts directly to whole code.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ./plain.bend as Pl
import ./spec.bend as Sp
import ./good.bend as G
import ./calm.bend as Cm
import ./sides.bend as Si
import ./names.bend as Na
import ./jumps.bend as Pj
import ./cost.bend as C
import ./asks.bend as A
import ./room.bend as Pr
import ./bytes.bend as By
import ./few_names.bend as Fn
import ./few_select.bend as Fs2
import ./few_flat.bend as Ff

# Whole wrapper
# -------------

def Code.with(fd: Bool, c: Cd.Code) -> Cd.Code:
  match fd:
    case True{}:
      Cd.Code.whole(c)
    case False{}:
      c

def Def.with(fd: Bool, d: Cd.Def) -> Cd.Def:
  match fd:
    case True{}:
      Cd.Def.whole(d)
    case False{}:
      d

def Blocks(fd: Bool, s: Nt.Side, sg: Nm.Trie<Nv.Sig>, ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> List<&2, Fl.Block>:
  Pl.Side.blocks(s, ns, Pl.Def.args(d), Def.with(fd, Nv.Def.code(sg, d)))

# Calm, goods, names, jumps
# -------------------------

def calm.whole(c: Cd.Code, +sg: G.Sigs, h: G.Calm(c, sg)) -> G.Calm(Cd.Code.whole(c), sg):
  match c:
    case Cd.Code.call{_, _}:
      h
    case Cd.Code.jump{_}:
      h
    case Cd.Code.push{+f, _, +d}:
      (a, (b, e)) = h
      (a, (calm.whole(f, sg, b), calm.whole(d, sg, e)))
    case Cd.Code.clo{_, +f, _, +d}:
      (a, (b, e)) = h
      (a, (calm.whole(f, sg, b), calm.whole(d, sg, e)))
    case Cd.Code.exp{+f, _, +d}:
      (a, (b, e)) = h
      (a, (calm.whole(f, sg, b), calm.whole(d, sg, e)))
    case Cd.Code.tup{_, _, _, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.con{_, _, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.pap{_, _, _, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.open{_, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.split{_, _, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.unpair{_, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.data{_, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.rfl{_, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.cut{_, +d}:
      calm.whole(d, sg, h)
    case Cd.Code.mat{_, _, +x, +y}:
      (a, b) = h
      (calm.whole(x, sg, a), calm.whole(y, sg, b))
    case Cd.Code.case{_, _, _, +x, +y}:
      (a, b) = h
      (calm.whole(x, sg, a), calm.whole(y, sg, b))
    case Cd.Code.more{_, +x, +y}:
      (a, b) = h
      (calm.whole(x, sg, a), calm.whole(y, sg, b))
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

def def.calm.whole(d: Cd.Def, +sg: G.Sigs, h: Cm.Def.calm(d, sg)) -> Cm.Def.calm(Cd.Def.whole(d), sg):
  match d:
    case Cd.Def.fun{_, _, +c}:
      calm.whole(c, sg, h)
    case Cd.Def.run{_, +c}:
      calm.whole(c, sg, h)

def def.calm.with(fd: Bool, +d: Cd.Def, +sg: G.Sigs, h: Cm.Def.calm(d, sg)) -> Cm.Def.calm(Def.with(fd, d), sg):
  match fd:
    case True{}:
      def.calm.whole(d, sg, h)
    case False{}:
      h

def self.with(fd: Bool, d: Cd.Def, -sg: G.Sigs, h: Si.Self(d, sg)) -> Si.Self(Def.with(fd, d), sg):
  match fd d:
    case False{} _:
      h
    case True{} Cd.Def.fun{_, _, _}:
      h
    case True{} Cd.Def.run{_, _}:
      h

def last.with(fd: Bool, s: Nt.Side, ds: List<&2, Bool>, d: Cd.Def, -sg: G.Sigs, -ns: Nm.Trie<Fc.Info>, h: Si.Last(s, ds, d, sg, ns)) -> Si.Last(s, ds, Def.with(fd, d), sg, ns):
  match fd s ds d:
    case False{} _ _ _:
      h
    case True{} Nt.Side.value{} Con{_, _} Cd.Def.fun{_, _, _}:
      h
    case True{} Nt.Side.value{} Con{_, _} Cd.Def.run{_, _}:
      h
    case True{} Nt.Side.value{} Nil{} Cd.Def.fun{_, _, _}:
      h
    case True{} Nt.Side.value{} Nil{} Cd.Def.run{_, _}:
      h
    case True{} Nt.Side.call{} _ Cd.Def.fun{_, _, _}:
      h
    case True{} Nt.Side.call{} _ Cd.Def.run{_, _}:
      h
    case True{} Nt.Side.tree{} _ Cd.Def.fun{_, _, _}:
      h
    case True{} Nt.Side.tree{} _ Cd.Def.run{_, _}:
      h

def name.with(fd: Bool, d: Cd.Def) -> {Cd.Def.name(Def.with(fd, d)) == Cd.Def.name(d) : List<&2, Word(8n)>}:
  match fd d:
    case False{} _:
      {==}
    case True{} Cd.Def.fun{_, _, _}:
      {==}
    case True{} Cd.Def.run{_, _}:
      {==}

def goods(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def) -> G.Goods(Blocks(fd, s, sg, ns, d), G.Sigs{True{}, sg}, ns):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +takes = Nv.Term.is_fun(v)
      +n = Nv.Term.arity(v)
      +g = Nv.Sig.of(takes, n)
      +c = Nv.Def.code.of(g, sg, k, v)
      Si.side.good(s, Def.with(fd, c), Fc.Def.args(takes, v), G.Sigs{True{}, sg}, ns,
        def.calm.with(fd, c, G.Sigs{True{}, sg}, Cm.def.of(True{}, g, sg, k, v)),
        self.with(fd, c, G.Sigs{True{}, sg}, Si.self.any(g, sg, k, v)),
        Si.args.few(takes, v),
        last.with(fd, s, Fc.Def.args(takes, v), c, G.Sigs{True{}, sg}, ns, Si.last.any(takes, n, s, sg, ns, k, v)))

def names(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def) -> G.Ok(Fs.Blocks.are_of(Blocks(fd, s, sg, ns, d), Nt.Home.def{s, Sp.Def.name(d)}, 0n)):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +g = Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))
      +c = Nv.Def.code.of(g, sg, k, v)
      +en = Equal.trans(List<&2, Word(8n)>, Cd.Def.name(Def.with(fd, c)), Cd.Def.name(c), k, name.with(fd, c), Na.code.name(g, sg, k, v))
      %en : G.Ok(Fs.Blocks.are_of(Pl.Side.blocks(s, ns, Fc.Def.args(Nv.Term.is_fun(v), v), Def.with(fd, c)), Nt.Home.def{s, _}, 0n))
      Na.side.is(s, ns, Fc.Def.args(Nv.Term.is_fun(v), v), Def.with(fd, c))

def jumps(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def,
  own: {Nm.Trie.get(Nv.Sig, Sp.Def.name(d), sg) == Nm.Trie.get(Nv.Sig, Sp.Def.name(d), Nv.Sigs.of([d])) : Maybe<&2, Nv.Sig>},
  args: {Pl.Own.takes(s, Nm.Trie.get(Fc.Info, Sp.Def.name(d), ns), List.length(&2, Bool, Pl.Def.args(d))) == True{} : Bool}) ->
  G.Ok(Pl.Jumps.are_known(Pl.Blocks.jumps(Blocks(fd, s, sg, ns, d)), Blocks(fd, s, sg, ns, d), sg, ns)):
  match d:
    case Bk.Def{+k, +T, +v, +x}:
      +takes = Nv.Term.is_fun(v)
      +n = Nv.Term.arity(v)
      +g = Nv.Sig.of(takes, n)
      +c = Nv.Def.code.of(g, sg, k, v)
      +e = Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([Bk.Def{k, T, v, x}])), Some{g}, own, Np.get.same(Nv.Sig, k, Some{g}, Nm.Trie.empty{}))
      +bs = Blocks(fd, s, sg, ns, Bk.Def{k, T, v, x})
      Pj.blocks.known(bs, bs, sg, ns,
        Si.side.good(s, Def.with(fd, c), Fc.Def.args(takes, v), G.Sigs{False{}, sg}, ns,
          def.calm.with(fd, c, G.Sigs{False{}, sg}, Cm.def.of(False{}, g, sg, k, v)),
          self.with(fd, c, G.Sigs{False{}, sg}, Pj.self.known(g, sg, k, v, e)),
          Si.args.few(takes, v),
          last.with(fd, s, Fc.Def.args(takes, v), c, G.Sigs{False{}, sg}, ns, Pj.last.known(takes, n, s, sg, ns, k, v, e, args))))

# Cost, under, room, fits
# -----------------------

def pairs.whole(v: Cd.Val) -> {C.Val.pairs(Cd.Val.whole(v)) == C.Val.pairs(v) : Nat}:
  match v:
    case Cd.Val.tup{_, +a, +b}:
      %Equal.sym(Nat, C.Val.pairs(Cd.Val.whole(a)), C.Val.pairs(a), pairs.whole(a)) : {1n+Nat.add(_, C.Val.pairs(Cd.Val.whole(b))) == 1n+Nat.add(C.Val.pairs(a), C.Val.pairs(b)) : Nat}
      %Equal.sym(Nat, C.Val.pairs(Cd.Val.whole(b)), C.Val.pairs(b), pairs.whole(b)) : {1n+Nat.add(C.Val.pairs(a), _) == 1n+Nat.add(C.Val.pairs(a), C.Val.pairs(b)) : Nat}
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def bool.t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def bool.ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : bool.t(_); Unit{} : Empty))

def add2.eq(+a: Nat, +b: Nat, +c: Nat, +d: Nat, e1: {a == b : Nat}, e2: {c == d : Nat}) -> {Nat.add(a, c) == Nat.add(b, d) : Nat}:
  %Equal.sym(Nat, a, b, e1) : {Nat.add(_, c) == Nat.add(b, d) : Nat}
  %Equal.sym(Nat, c, d, e2) : {Nat.add(b, _) == Nat.add(b, d) : Nat}
  {==}

def Code.depth(c: Cd.Code) -> Nat:
  match c:
    case Cd.Code.open{_, d}:
      1n+Code.depth(d)
    case Cd.Code.split{_, _, d}:
      1n+Code.depth(d)
    case Cd.Code.con{_, _, d}:
      1n+Code.depth(d)
    case Cd.Code.cut{_, d}:
      1n+Code.depth(d)
    case Cd.Code.push{_, _, d}:
      1n+Code.depth(d)
    case Cd.Code.clo{_, _, _, d}:
      1n+Code.depth(d)
    case Cd.Code.exp{_, _, d}:
      1n+Code.depth(d)
    case Cd.Code.tup{_, _, _, d}:
      1n+Code.depth(d)
    case Cd.Code.pap{_, _, _, d}:
      1n+Code.depth(d)
    case Cd.Code.unpair{_, d}:
      1n+Code.depth(d)
    case Cd.Code.data{_, d}:
      1n+Code.depth(d)
    case Cd.Code.rfl{_, d}:
      1n+Code.depth(d)
    case Cd.Code.mat{_, _, h, m}:
      1n+Nat.max(Code.depth(h), Code.depth(m))
    case Cd.Code.more{_, h, m}:
      1n+Nat.max(Code.depth(h), Code.depth(m))
    case Cd.Code.case{_, _, _, h, m}:
      1n+Nat.max(Code.depth(h), Code.depth(m))
    case _:
      0n

def le.refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      le.refl(p)

def le.drop(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+p 1n+q:
      le.drop(p, q, h)

def le.max.l(a: Nat, b: Nat, m: Nat, h: {Nat.is_le(Nat.max(a, b), m) == True{} : Bool}) -> {Nat.is_le(a, m) == True{} : Bool}:
  match a b m:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+_:
      {==}
    case 1n+_ 0n _:
      h
    case 1n+_ 1n+_ 0n:
      h
    case 1n+p 1n+q 1n+r:
      le.max.l(p, q, r, h)

def le.max.r(a: Nat, b: Nat, m: Nat, h: {Nat.is_le(Nat.max(a, b), m) == True{} : Bool}) -> {Nat.is_le(b, m) == True{} : Bool}:
  match a b m:
    case 0n _ _:
      h
    case 1n+_ 0n 0n:
      {==}
    case 1n+_ 0n 1n+_:
      {==}
    case 1n+_ 1n+_ 0n:
      h
    case 1n+p 1n+q 1n+r:
      le.max.r(p, q, r, h)

def CostZero.at(b: Bool, +c: Cd.Code, +near: Bool) -> Data:
  match b:
    case True{}:
      {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}
    case False{}:
      Unit

type FlatOk<c: Cd.Code, near: Bool, a1: Cd.Atom, a2: Cd.Atom, a3: Cd.Atom, a4: Cd.Atom, as: List<&2, Cd.Atom>, env: List<&2, By.Know>, nw: Nat, k: Nat, x: Nat, m: Nat, y: Nat> is Data:
  FlatOk{
    takes: {C.Code.takes(Cd.Code.whole(c)) == C.Code.takes(c) : Bool},
    front: {C.Code.is_front(Cd.Code.whole(c)) == C.Code.is_front(c) : Bool},
    is_ret: {By.Code.is_ret(Cd.Code.whole(c)) == By.Code.is_ret(c) : Bool},
    bc3: {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, Cd.Code.cut{as, c}}}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, Cd.Code.cut{as, c}}}, env, nw, k, x, m, y) : Nat},
    bc2: {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, c}}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, c}}, env, nw, k, x, m, y) : Nat},
    bc1: {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, c}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, c}, env, nw, k, x, m, y) : Nat},
    bc0: {By.Block.cost(Cd.Code.whole(c), env, nw, k, x, m, y) == By.Block.cost(c, env, nw, k, x, m, y) : Nat},
    cz: CostZero.at(Nat.is_le(Code.depth(c), 0n), c, near),
    funs: {Ff.Code.funs(Cd.Code.whole(c)) == Ff.Code.funs(c) : Nat},
    saves: {By.Code.saves(Cd.Code.whole(c)) == By.Code.saves(c) : Nat}
  }

def flat.get(-R: Data, -c: Cd.Code, -near: Bool, -a1: Cd.Atom, -a2: Cd.Atom, -a3: Cd.Atom, -a4: Cd.Atom, -as: List<&2, Cd.Atom>, -env: List<&2, By.Know>, -nw: Nat, -k: Nat, -x: Nat, -m: Nat, -y: Nat,
  ok: FlatOk<c, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>,
  go: @+_: {C.Code.takes(Cd.Code.whole(c)) == C.Code.takes(c) : Bool} ->
      @+_: {C.Code.is_front(Cd.Code.whole(c)) == C.Code.is_front(c) : Bool} ->
      @+_: {By.Code.is_ret(Cd.Code.whole(c)) == By.Code.is_ret(c) : Bool} ->
      @+_: {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, Cd.Code.cut{as, c}}}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, Cd.Code.cut{as, c}}}, env, nw, k, x, m, y) : Nat} ->
      @+_: {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, c}}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, c}}, env, nw, k, x, m, y) : Nat} ->
      @+_: {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, c}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, c}, env, nw, k, x, m, y) : Nat} ->
      @+_: {By.Block.cost(Cd.Code.whole(c), env, nw, k, x, m, y) == By.Block.cost(c, env, nw, k, x, m, y) : Nat} ->
      @+_: CostZero.at(Nat.is_le(Code.depth(c), 0n), c, near) ->
      @+_: {Ff.Code.funs(Cd.Code.whole(c)) == Ff.Code.funs(c) : Nat} ->
      @+_: {By.Code.saves(Cd.Code.whole(c)) == By.Code.saves(c) : Nat} -> R) -> R:
  match ok:
    case FlatOk{+t, +fr, +ir, +b3, +b2, +b1, +b0, +cz, +fn, +sv}:
      go(t, fr, ir, b3, b2, b1, b0, cz, fn, sv)

def flat.ok(c: Cd.Code, +near: Bool, +a1: Cd.Atom, +a2: Cd.Atom, +a3: Cd.Atom, +a4: Cd.Atom, +as: List<&2, Cd.Atom>, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat) ->
  FlatOk<c, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>:
  match c:
    case Cd.Code.ret{_}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Cd.Code.eval{_}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Cd.Code.app{_, _, _}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Cd.Code.apply{_, _, _}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Cd.Code.min{_, _}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Cd.Code.call{_, _}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Cd.Code.jump{_}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Cd.Code.stuck{}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Cd.Code.lit{+v}:
      FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Equal.cong(Nat, Nat, z => Nat.double(z), C.Val.pairs(Cd.Val.whole(v)), C.Val.pairs(v), pairs.whole(v)), {==}, {==}}
    case Cd.Code.push{+f, +bs, +d}:
      flat.get(FlatOk<Cd.Code.push{f, bs, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, f, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(f, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +ff => +_ =>
        flat.get(FlatOk<Cd.Code.push{f, bs, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
          +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +_ =>
          FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(Cd.Code.whole(d))), Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)), add2.eq(Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(f), Ff.Code.funs(Cd.Code.whole(d)), Ff.Code.funs(d), ff, fd)), {==}}))
    case Cd.Code.clo{+q, +f, +bs, +d}:
      flat.get(FlatOk<Cd.Code.clo{q, f, bs, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, f, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(f, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +ff => +_ =>
        flat.get(FlatOk<Cd.Code.clo{q, f, bs, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
          +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +sd =>
          FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(Cd.Code.whole(d))), Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)), add2.eq(Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(f), Ff.Code.funs(Cd.Code.whole(d)), Ff.Code.funs(d), ff, fd)), Equal.cong(Nat, Nat, z => Nat.max(1n, z), By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), sd)}))
    case Cd.Code.exp{+f, +bs, +d}:
      flat.get(FlatOk<Cd.Code.exp{f, bs, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, f, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(f, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +ff => +_ =>
        flat.get(FlatOk<Cd.Code.exp{f, bs, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
          +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +sd =>
          FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(Cd.Code.whole(d))), Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)), add2.eq(Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(f), Ff.Code.funs(Cd.Code.whole(d)), Ff.Code.funs(d), ff, fd)), Equal.cong(Nat, Nat, z => Nat.max(1n, z), By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), sd)}))
    case Cd.Code.tup{+q, +u, +v, +d}:
      flat.get(FlatOk<Cd.Code.tup{q, u, v, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +_ =>
        FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, fd, {==}})
    case Cd.Code.pap{+j, +q, +u, +d}:
      flat.get(FlatOk<Cd.Code.pap{j, q, u, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +_ =>
        FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, fd, {==}})
    case Cd.Code.split{+q, +u, +d}:
      flat.get(FlatOk<Cd.Code.split{q, u, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +_ =>
        FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, fd, {==}})
    case Cd.Code.unpair{+u, +d}:
      flat.get(FlatOk<Cd.Code.unpair{u, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +_ =>
        FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, fd, {==}})
    case Cd.Code.data{+u, +d}:
      flat.get(FlatOk<Cd.Code.data{u, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +sd =>
        FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, fd, Equal.cong(Nat, Nat, z => 1n+z, By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), sd)})
    case Cd.Code.rfl{+u, +d}:
      flat.get(FlatOk<Cd.Code.rfl{u, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +sd =>
        FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, fd, Equal.cong(Nat, Nat, z => 1n+z, By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), sd)})
    case Cd.Code.open{+u, +d}:
      flat.get(FlatOk<Cd.Code.open{u, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +td => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fd => +sd =>
        FlatOk{{==}, Equal.cong(Bool, Bool, b => C.Atom.is_loc(u, 1n) && b, C.Code.takes(Cd.Code.whole(d)), C.Code.takes(d), td), {==}, {==}, {==}, {==}, {==}, Unit{}, fd, Equal.cong(Nat, Nat, z => Nat.max(1n, z), By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), sd)})
    case Cd.Code.cut{+bs, +d}:
      flat.get(FlatOk<Cd.Code.cut{bs, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, a3, a4, bs, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, a3, a4, bs, env, nw, k, x, m, y),
        +_ => +_ => +_ => +b3 => +_ => +_ => +_ => +_ => +fd => +sd =>
        FlatOk{{==}, {==}, {==}, {==}, b3, {==}, {==}, Unit{}, fd, sd})
    case Cd.Code.con{+u, +v, +d}:
      flat.get(FlatOk<Cd.Code.con{u, v, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, a1, a2, u, v, as, env, nw, k, x, m, y, flat.ok(d, near, a1, a2, u, v, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +b2 => +_ => +_ => +_ => +fd => +_ =>
        flat.get(FlatOk<Cd.Code.con{u, v, d}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, d, near, u, v, a3, a4, as, env, nw, k, x, m, y, flat.ok(d, near, u, v, a3, a4, as, env, nw, k, x, m, y),
          +_ => +_ => +_ => +_ => +_ => +b1 => +_ => +_ => +_ => +_ =>
          FlatOk{{==}, {==}, {==}, {==}, {==}, b2, b1, Unit{}, fd, {==}}))
    case Cd.Code.mat{+u, +j, +h, +r}:
      flat.get(FlatOk<Cd.Code.mat{u, j, h, r}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, h, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(h, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fh => +sh =>
        flat.get(FlatOk<Cd.Code.mat{u, j, h, r}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, r, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(r, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
          +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fr => +sr =>
          FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, add2.eq(Ff.Code.funs(Cd.Code.whole(h)), Ff.Code.funs(h), Ff.Code.funs(Cd.Code.whole(r)), Ff.Code.funs(r), fh, fr), Equal.cong(Nat, Nat, z => 2n+z, Nat.add(By.Code.saves(Cd.Code.whole(h)), By.Code.saves(Cd.Code.whole(r))), Nat.add(By.Code.saves(h), By.Code.saves(r)), add2.eq(By.Code.saves(Cd.Code.whole(h)), By.Code.saves(h), By.Code.saves(Cd.Code.whole(r)), By.Code.saves(r), sh, sr))}))
    case Cd.Code.more{+u, +h, +r}:
      flat.get(FlatOk<Cd.Code.more{u, h, r}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, h, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(h, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fh => +sh =>
        flat.get(FlatOk<Cd.Code.more{u, h, r}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, r, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(r, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
          +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fr => +sr =>
          FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, add2.eq(Ff.Code.funs(Cd.Code.whole(h)), Ff.Code.funs(h), Ff.Code.funs(Cd.Code.whole(r)), Ff.Code.funs(r), fh, fr), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(By.Code.saves(Cd.Code.whole(h)), By.Code.saves(Cd.Code.whole(r))), Nat.add(By.Code.saves(h), By.Code.saves(r)), add2.eq(By.Code.saves(Cd.Code.whole(h)), By.Code.saves(h), By.Code.saves(Cd.Code.whole(r)), By.Code.saves(r), sh, sr))}))
    case Cd.Code.case{+u, +j, +n, +h, +r}:
      flat.get(FlatOk<Cd.Code.case{u, j, n, h, r}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, h, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(h, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
        +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fh => +_ =>
        flat.get(FlatOk<Cd.Code.case{u, j, n, h, r}, near, a1, a2, a3, a4, as, env, nw, k, x, m, y>, r, near, a1, a2, a3, a4, as, env, nw, k, x, m, y, flat.ok(r, near, a1, a2, a3, a4, as, env, nw, k, x, m, y),
          +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +fr => +_ =>
          FlatOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, add2.eq(Ff.Code.funs(Cd.Code.whole(h)), Ff.Code.funs(h), Ff.Code.funs(Cd.Code.whole(r)), Ff.Code.funs(r), fh, fr), {==}}))

def front.whole(c: Cd.Code) -> {C.Code.is_front(Cd.Code.whole(c)) == C.Code.is_front(c) : Bool}:
  flat.get({C.Code.is_front(Cd.Code.whole(c)) == C.Code.is_front(c) : Bool}, c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n,
    flat.ok(c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n),
    +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def is_ret.whole(c: Cd.Code) -> {By.Code.is_ret(Cd.Code.whole(c)) == By.Code.is_ret(c) : Bool}:
  flat.get({By.Code.is_ret(Cd.Code.whole(c)) == By.Code.is_ret(c) : Bool}, c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n,
    flat.ok(c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n),
    +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def block.cost.whole(c: Cd.Code, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat) ->
  {By.Block.cost(Cd.Code.whole(c), env, nw, k, x, m, y) == By.Block.cost(c, env, nw, k, x, m, y) : Nat}:
  flat.get({By.Block.cost(Cd.Code.whole(c), env, nw, k, x, m, y) == By.Block.cost(c, env, nw, k, x, m, y) : Nat}, c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, env, nw, k, x, m, y,
    flat.ok(c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, env, nw, k, x, m, y),
    +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => +_ => +_ => e)

def code.funs.whole(c: Cd.Code) -> {Ff.Code.funs(Cd.Code.whole(c)) == Ff.Code.funs(c) : Nat}:
  flat.get({Ff.Code.funs(Cd.Code.whole(c)) == Ff.Code.funs(c) : Nat}, c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n,
    flat.ok(c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n),
    +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => e)

def saves.whole(c: Cd.Code) -> {By.Code.saves(Cd.Code.whole(c)) == By.Code.saves(c) : Nat}:
  flat.get({By.Code.saves(Cd.Code.whole(c)) == By.Code.saves(c) : Nat}, c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n,
    flat.ok(c, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n),
    +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => e)

def cost.zero.of(b: Bool, +c: Cd.Code, +near: Bool, +cz: CostZero.at(b, c, near), hd: {b == True{} : Bool}) -> {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}:
  match b:
    case True{}:
      cz
    case False{}:
      bool.ff({C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}, hd)

def cost.zero(+c: Cd.Code, +near: Bool, hd: {Nat.is_le(Code.depth(c), 0n) == True{} : Bool}) -> {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}:
  flat.get({C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}, c, near, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n,
    flat.ok(c, near, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Nil{}, Nil{}, 0n, 0n, 0n, 0n, 0n),
    +_ => +_ => +_ => +_ => +_ => +_ => +_ => +cz => +_ => +_ => cost.zero.of(Nat.is_le(Code.depth(c), 0n), c, near, cz, hd))

type OpenRed<c: Cd.Code, near: Bool, a1: Cd.Atom, qd: Bool, a3: Cd.Atom, c1: Cd.Atom, c2: Cd.Atom, c3: Cd.Atom, c4: Cd.Atom, a5: Cd.Atom, c5: Cd.Atom> is Data:
  OpenRed{
    w0: {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, c}), near) == C.Code.cost(Cd.Code.whole(c), False{}) : Nat},
    r0: {C.Code.cost(Cd.Code.open{a1, c}, near) == C.Code.cost(c, False{}) : Nat},
    w1: {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}), near) == Nat.add(32n, C.Code.cost(Cd.Code.whole(c), False{})) : Nat},
    r1: {C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}, near) == Nat.add(32n, C.Code.cost(c, False{})) : Nat},
    w2: {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}), near) == Nat.add(32n, 2n+C.Code.cost(Cd.Code.whole(c), False{})) : Nat},
    r2: {C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}, near) == Nat.add(32n, 2n+C.Code.cost(c, False{})) : Nat},
    w3: {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}), near) == Nat.add(32n, 2n+2n+C.Code.cost(Cd.Code.whole(c), False{})) : Nat},
    r3: {C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}, near) == Nat.add(32n, 2n+2n+C.Code.cost(c, False{})) : Nat},
    w4: {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}), near) == Nat.add(32n, 2n+2n+2n+C.Code.cost(Cd.Code.whole(c), False{})) : Nat},
    r4: {C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}, near) == Nat.add(32n, 2n+2n+2n+C.Code.cost(c, False{})) : Nat}
  }

def open.eq(+a: Nat, +b: Nat, +x: Nat, +y: Nat, f: Nat -> Nat, w: {a == f(x) : Nat}, e: {x == y : Nat}, r: {b == f(y) : Nat}) -> {a == b : Nat}:
  Equal.trans(Nat, a, f(y), b, Equal.trans(Nat, a, f(x), f(y), w, Equal.cong(Nat, Nat, f, x, y, e)), Equal.sym(Nat, b, f(y), r))

def open.d0(+near: Bool, +c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom,
  e: {C.Code.cost(Cd.Code.whole(c), False{}) == C.Code.cost(c, False{}) : Nat}, r: OpenRed<c, near, a1, qd, a3, c1, c2, c3, c4, a5, c5>) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, c}), near) == C.Code.cost(Cd.Code.open{a1, c}, near) : Nat}:
  match r:
    case OpenRed{+w0, +r0, +_, +_, +_, +_, +_, +_, +_, +_}:
      open.eq(C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, c}), near), C.Code.cost(Cd.Code.open{a1, c}, near), C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), z => z, w0, e, r0)

def open.d1(+near: Bool, +c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom,
  e: {C.Code.cost(Cd.Code.whole(c), False{}) == C.Code.cost(c, False{}) : Nat}, r: OpenRed<c, near, a1, qd, a3, c1, c2, c3, c4, a5, c5>) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}), near) == C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}, near) : Nat}:
  match r:
    case OpenRed{+_, +_, +w1, +r1, +_, +_, +_, +_, +_, +_}:
      open.eq(C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}), near), C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}, near), C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), z => Nat.add(32n, z), w1, e, r1)

def open.d2(+near: Bool, +c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom,
  e: {C.Code.cost(Cd.Code.whole(c), False{}) == C.Code.cost(c, False{}) : Nat}, r: OpenRed<c, near, a1, qd, a3, c1, c2, c3, c4, a5, c5>) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}), near) == C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}, near) : Nat}:
  match r:
    case OpenRed{+_, +_, +_, +_, +w2, +r2, +_, +_, +_, +_}:
      open.eq(C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}), near), C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}, near), C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), z => Nat.add(32n, 2n+z), w2, e, r2)

def open.d3(+near: Bool, +c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom,
  e: {C.Code.cost(Cd.Code.whole(c), False{}) == C.Code.cost(c, False{}) : Nat}, r: OpenRed<c, near, a1, qd, a3, c1, c2, c3, c4, a5, c5>) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}), near) == C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}, near) : Nat}:
  match r:
    case OpenRed{+_, +_, +_, +_, +_, +_, +w3, +r3, +_, +_}:
      open.eq(C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}), near), C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}, near), C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), z => Nat.add(32n, 2n+2n+z), w3, e, r3)

def open.d4(+near: Bool, +c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom,
  e: {C.Code.cost(Cd.Code.whole(c), False{}) == C.Code.cost(c, False{}) : Nat}, r: OpenRed<c, near, a1, qd, a3, c1, c2, c3, c4, a5, c5>) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}), near) == C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}, near) : Nat}:
  match r:
    case OpenRed{+_, +_, +_, +_, +_, +_, +_, +_, +w4, +r4}:
      open.eq(C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}), near), C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}, near), C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), z => Nat.add(32n, 2n+2n+2n+z), w4, e, r4)

def by.open(-P: @-c: Cd.Code -> Type, c: Cd.Code, +near: Bool,
  +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom,
  f_split: @+q: Bool -> @+a: Cd.Atom -> @+d: Cd.Code -> P(Cd.Code.split{q, a, d}),
  f_con: @+x: Cd.Atom -> @+y: Cd.Atom -> @+d: Cd.Code -> P(Cd.Code.con{x, y, d}),
  f_cut: @+as: List<&2, Cd.Atom> -> @+d: Cd.Code -> P(Cd.Code.cut{as, d}),
  f_other: @+u: Cd.Code -> OpenRed<u, near, a1, qd, a3, c1, c2, c3, c4, a5, c5> -> P(u)) -> P(c):
  match c:
    case Cd.Code.split{+q, +a, +d}:
      f_split(q, a, d)
    case Cd.Code.con{+x, +y, +d}:
      f_con(x, y, d)
    case Cd.Code.cut{+as, +d}:
      f_cut(as, d)
    case Cd.Code.ret{+x}:
      f_other(Cd.Code.ret{x}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.lit{+x}:
      f_other(Cd.Code.lit{x}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.eval{+x}:
      f_other(Cd.Code.eval{x}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.app{+x0, +x1, +x2}:
      f_other(Cd.Code.app{x0, x1, x2}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.apply{+x0, +x1, +x2}:
      f_other(Cd.Code.apply{x0, x1, x2}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.min{+x0, +x1}:
      f_other(Cd.Code.min{x0, x1}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.call{+x0, +x1}:
      f_other(Cd.Code.call{x0, x1}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.jump{+x0}:
      f_other(Cd.Code.jump{x0}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.push{+x0, +x1, +x2}:
      f_other(Cd.Code.push{x0, x1, x2}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      f_other(Cd.Code.clo{x0, x1, x2, x3}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.exp{+x0, +x1, +x2}:
      f_other(Cd.Code.exp{x0, x1, x2}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      f_other(Cd.Code.tup{x0, x1, x2, x3}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      f_other(Cd.Code.pap{x0, x1, x2, x3}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.open{+x0, +x1}:
      f_other(Cd.Code.open{x0, x1}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.unpair{+x0, +x1}:
      f_other(Cd.Code.unpair{x0, x1}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.data{+x0, +x1}:
      f_other(Cd.Code.data{x0, x1}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.rfl{+x0, +x1}:
      f_other(Cd.Code.rfl{x0, x1}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      f_other(Cd.Code.mat{x0, x1, x2, x3}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      f_other(Cd.Code.case{x0, x1, x2, x3, x4}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.more{+x0, +x1, +x2}:
      f_other(Cd.Code.more{x0, x1, x2}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})
    case Cd.Code.stuck{}:
      f_other(Cd.Code.stuck{}, OpenRed{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})

def cost.open.cut.twin(near: Bool, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom, +u0: Cd.Atom, +a9: Cd.Atom, +u2: Cd.Atom, +d5: Cd.Code,
  ht: {C.Code.cost(Cd.Code.whole(d5), True{}) == C.Code.cost(d5, True{}) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, Cd.Code.cut{Con{u0, Con{a9, Con{u2, Nil{}}}}, d5}}}}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, Cd.Code.cut{Con{u0, Con{a9, Con{u2, Nil{}}}}, d5}}}}}}, near) : Nat}:
  match near:
    case True{}:
      %Equal.sym(Bool, C.Code.is_front(Cd.Code.whole(d5)), C.Code.is_front(d5), front.whole(d5)) :
        {Nat.add(C.Twin.cost(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && _), C.Code.cost(Cd.Code.whole(d5), True{})) == Nat.add(C.Twin.cost(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && C.Code.is_front(d5)), C.Code.cost(d5, True{})) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(C.Twin.cost(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && C.Code.is_front(d5)), z), C.Code.cost(Cd.Code.whole(d5), True{}), C.Code.cost(d5, True{}), ht)
    case False{}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d5), True{}), C.Code.cost(d5, True{}), ht)

def cost.open.cut.as(+near: Bool, as: List<&2, Cd.Atom>, +d: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(d), p) == True{} : Bool},
  ih: @+u: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(u), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(u), n) == C.Code.cost(u, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, Cd.Code.cut{as, d}}}}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, Cd.Code.cut{as, d}}}}}}, near) : Nat}:
  match as:
    case Con{+u0, Con{+a9, Con{+u2, Nil{}}}}:
      cost.open.cut.twin(near, a1, qd, a3, c1, c2, c3, c4, a5, c5, u0, a9, u2, d, ih(d, True{}, hd))
    case Nil{}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Con{_, Nil{}}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Con{_, Con{_, Nil{}}}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Con{_, Con{_, Con{_, Con{_, _}}}}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))

def cost.open.cut(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}, near) : Nat}:
  by.open(u => {Nat.is_le(Code.depth(u), p) == True{} : Bool} -> (@+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
      {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, u}}}}}), near) ==
       C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, u}}}}}, near) : Nat},
    c, near, a1, qd, a3, c1, c2, c3, c4, a5, c5,
    +q => +a => +d => hd0 => ih0 => Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.split{q, a, d}), False{}), C.Code.cost(Cd.Code.split{q, a, d}, False{}), ih0(Cd.Code.split{q, a, d}, False{}, hd0)),
    +x => +y => +d => hd0 => ih0 => Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.con{x, y, d}), False{}), C.Code.cost(Cd.Code.con{x, y, d}, False{}), ih0(Cd.Code.con{x, y, d}, False{}, hd0)),
    +as => +d => hd0 => ih0 => cost.open.cut.as(near, as, d, a1, qd, a3, c1, c2, c3, c4, a5, c5, p, le.drop(Code.depth(d), p, hd0), ih0),
    +u => r => hd0 => ih0 => open.d4(near, u, a1, qd, a3, c1, c2, c3, c4, a5, c5, ih0(u, False{}, hd0), r))(hd, ih)

def cost.open.c3(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}, near) : Nat}:
  by.open(u => {Nat.is_le(Code.depth(u), p) == True{} : Bool} -> (@+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
      {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, u}}}}), near) ==
       C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, u}}}}, near) : Nat},
    c, near, a1, qd, a3, c1, c2, c3, c4, Cd.Atom.bad{}, Cd.Atom.bad{},
    +q => +a => +d => hd0 => ih0 => Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.split{q, a, d}), False{}), C.Code.cost(Cd.Code.split{q, a, d}, False{}), ih0(Cd.Code.split{q, a, d}, False{}, hd0)),
    +a5 => +c5 => +d => hd0 => ih0 => cost.open.cut(near, d, a1, qd, a3, c1, c2, c3, c4, a5, c5, p, le.drop(Code.depth(d), p, hd0), ih0),
    +as => +d => hd0 => ih0 => Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.cut{as, d}), False{}), C.Code.cost(Cd.Code.cut{as, d}, False{}), ih0(Cd.Code.cut{as, d}, False{}, hd0)),
    +u => r => hd0 => ih0 => open.d3(near, u, a1, qd, a3, c1, c2, c3, c4, Cd.Atom.bad{}, Cd.Atom.bad{}, ih0(u, False{}, hd0), r))(hd, ih)

def cost.open.c2(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}, near) : Nat}:
  by.open(u => {Nat.is_le(Code.depth(u), p) == True{} : Bool} -> (@+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
      {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, u}}}), near) ==
       C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, u}}}, near) : Nat},
    c, near, a1, qd, a3, c1, c2, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{},
    +q => +a => +d => hd0 => ih0 => Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.split{q, a, d}), False{}), C.Code.cost(Cd.Code.split{q, a, d}, False{}), ih0(Cd.Code.split{q, a, d}, False{}, hd0)),
    +c3 => +c4 => +d => hd0 => ih0 => cost.open.c3(near, d, a1, qd, a3, c1, c2, c3, c4, p, le.drop(Code.depth(d), p, hd0), ih0),
    +as => +d => hd0 => ih0 => Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.cut{as, d}), False{}), C.Code.cost(Cd.Code.cut{as, d}, False{}), ih0(Cd.Code.cut{as, d}, False{}, hd0)),
    +u => r => hd0 => ih0 => open.d2(near, u, a1, qd, a3, c1, c2, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, ih0(u, False{}, hd0), r))(hd, ih)

def cost.open.c1(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}, near) : Nat}:
  by.open(u => {Nat.is_le(Code.depth(u), p) == True{} : Bool} -> (@+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
      {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, u}}), near) ==
       C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, u}}, near) : Nat},
    c, near, a1, qd, a3, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{},
    +q => +a => +d => hd0 => ih0 => Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.split{q, a, d}), False{}), C.Code.cost(Cd.Code.split{q, a, d}, False{}), ih0(Cd.Code.split{q, a, d}, False{}, hd0)),
    +c1 => +c2 => +d => hd0 => ih0 => cost.open.c2(near, d, a1, qd, a3, c1, c2, p, le.drop(Code.depth(d), p, hd0), ih0),
    +as => +d => hd0 => ih0 => Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.cut{as, d}), False{}), C.Code.cost(Cd.Code.cut{as, d}, False{}), ih0(Cd.Code.cut{as, d}, False{}, hd0)),
    +u => r => hd0 => ih0 => open.d1(near, u, a1, qd, a3, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, ih0(u, False{}, hd0), r))(hd, ih)

def cost.open.true(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, c}), near) == C.Code.cost(Cd.Code.open{a1, c}, near) : Nat}:
  by.open(u => {Nat.is_le(Code.depth(u), p) == True{} : Bool} -> (@+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
      {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, u}), near) == C.Code.cost(Cd.Code.open{a1, u}, near) : Nat},
    c, near, a1, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{},
    +qd => +a3 => +d => hd0 => ih0 => cost.open.c1(near, d, a1, qd, a3, p, le.drop(Code.depth(d), p, hd0), ih0),
    +x => +y => +d => hd0 => ih0 => ih0(Cd.Code.con{x, y, d}, False{}, hd0),
    +as => +d => hd0 => ih0 => ih0(Cd.Code.cut{as, d}, False{}, hd0),
    +u => r => hd0 => ih0 => open.d0(near, u, a1, False{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, Cd.Atom.bad{}, ih0(u, False{}, hd0), r))(hd, ih)

def cost.whole.go(fuel: Nat, c: Cd.Code, +near: Bool, hd: {Nat.is_le(Code.depth(c), fuel) == True{} : Bool}) ->
  {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}:
  match fuel:
    case 0n:
      cost.zero(c, near, hd)
    case 1n+(+p):
      match c:
        case Cd.Code.open{+a1, +d}:
          cost.open.true(near, d, a1, p, hd, +x => +n => hx => cost.whole.go(p, x, n, hx))
        case Cd.Code.lit{+v}:
          Equal.cong(Nat, Nat, z => Nat.double(z), C.Val.pairs(Cd.Val.whole(v)), C.Val.pairs(v), pairs.whole(v))
        case Cd.Code.call{_, _}:
          {==}
        case Cd.Code.push{_, +as, +d}:
          Equal.cong(Nat, Nat, z => Nat.add(2n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
        case Cd.Code.clo{_, _, +as, +d}:
          Equal.cong(Nat, Nat, z => Nat.add(1n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
        case Cd.Code.exp{_, +as, +d}:
          Equal.cong(Nat, Nat, z => Nat.add(1n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
        case Cd.Code.tup{_, _, _, +d}:
          Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
        case Cd.Code.con{_, _, +d}:
          Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
        case Cd.Code.pap{_, _, _, +d}:
          Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
        case Cd.Code.split{_, _, +d}:
          Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
        case Cd.Code.unpair{_, +d}:
          Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
        case Cd.Code.data{_, +d}:
          cost.whole.go(p, d, False{}, hd)
        case Cd.Code.rfl{_, +d}:
          cost.whole.go(p, d, False{}, hd)
        case Cd.Code.mat{_, _, +h, +m}:
          +hd1 = hd
          %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(h), False{}), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, le.max.l(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(_, C.Code.cost(Cd.Code.whole(m), False{})) == Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{})) : Nat}
          %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(m), False{}), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, le.max.r(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(C.Code.cost(h, False{}), _) == Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{})) : Nat}
          {==}
        case Cd.Code.more{_, +h, +m}:
          +hd1 = hd
          %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(h), False{}), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, le.max.l(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(_, C.Code.cost(Cd.Code.whole(m), False{})) == Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{})) : Nat}
          %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(m), False{}), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, le.max.r(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(C.Code.cost(h, False{}), _) == Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{})) : Nat}
          {==}
        case Cd.Code.case{_, +k, +r, +h, +m}:
          +hd1 = hd
          %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(h), False{}), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, le.max.l(Code.depth(h), Code.depth(m), p, hd1))) :
            {Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), _), C.Code.cost(Cd.Code.whole(m), False{}))) == Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), C.Code.cost(h, False{})), C.Code.cost(m, False{}))) : Nat}
          %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(m), False{}), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, le.max.r(Code.depth(h), Code.depth(m), p, hd1))) :
            {Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), C.Code.cost(h, False{})), _)) == Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), C.Code.cost(h, False{})), C.Code.cost(m, False{}))) : Nat}
          {==}
        case Cd.Code.cut{Con{_, Con{_, Con{_, Nil{}}}}, +d}:
          cost.whole.go(p, d, True{}, hd)
        case Cd.Code.cut{Nil{}, +d}:
          cost.whole.go(p, d, False{}, hd)
        case Cd.Code.cut{Con{_, Nil{}}, +d}:
          cost.whole.go(p, d, False{}, hd)
        case Cd.Code.cut{Con{_, Con{_, Nil{}}}, +d}:
          cost.whole.go(p, d, False{}, hd)
        case Cd.Code.cut{Con{_, Con{_, Con{_, Con{_, _}}}}, +d}:
          cost.whole.go(p, d, False{}, hd)
        case Cd.Code.ret{_}:
          {==}
        case Cd.Code.eval{_}:
          {==}
        case Cd.Code.app{_, _, _}:
          {==}
        case Cd.Code.apply{_, _, _}:
          {==}
        case Cd.Code.min{_, _}:
          {==}
        case Cd.Code.jump{_}:
          {==}
        case Cd.Code.stuck{}:
          {==}

def cost.whole(+c: Cd.Code, +near: Bool) -> {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}:
  cost.whole.go(Code.depth(c), c, near, le.refl(Code.depth(c)))

def under.whole(c: Cd.Code, +most: Nat, h: A.Under(c, most)) -> A.Under(Cd.Code.whole(c), most):
  match c:
    case Cd.Code.push{+f, _, +d}:
      (a, (b, e)) = h
      ((%Equal.sym(Nat, C.Code.cost(Cd.Code.whole(f), False{}), C.Code.cost(f, False{}), cost.whole(f, False{})) : {Nat.is_le(_, most) == True{} : Bool}; a),
        (under.whole(f, most, b), under.whole(d, most, e)))
    case Cd.Code.clo{_, +f, _, +d}:
      (a, (b, e)) = h
      ((%Equal.sym(Nat, C.Code.cost(Cd.Code.whole(f), False{}), C.Code.cost(f, False{}), cost.whole(f, False{})) : {Nat.is_le(_, most) == True{} : Bool}; a),
        (under.whole(f, most, b), under.whole(d, most, e)))
    case Cd.Code.exp{+f, _, +d}:
      (a, (b, e)) = h
      ((%Equal.sym(Nat, C.Code.cost(Cd.Code.whole(f), False{}), C.Code.cost(f, False{}), cost.whole(f, False{})) : {Nat.is_le(_, most) == True{} : Bool}; a),
        (under.whole(f, most, b), under.whole(d, most, e)))
    case Cd.Code.tup{_, _, _, +d}:
      under.whole(d, most, h)
    case Cd.Code.con{_, _, +d}:
      under.whole(d, most, h)
    case Cd.Code.pap{_, _, _, +d}:
      under.whole(d, most, h)
    case Cd.Code.open{_, +d}:
      under.whole(d, most, h)
    case Cd.Code.split{_, _, +d}:
      under.whole(d, most, h)
    case Cd.Code.unpair{_, +d}:
      under.whole(d, most, h)
    case Cd.Code.data{_, +d}:
      under.whole(d, most, h)
    case Cd.Code.rfl{_, +d}:
      under.whole(d, most, h)
    case Cd.Code.cut{_, +d}:
      under.whole(d, most, h)
    case Cd.Code.mat{_, _, +x, +y}:
      (a, b) = h
      (under.whole(x, most, a), under.whole(y, most, b))
    case Cd.Code.case{_, _, _, +x, +y}:
      (a, b) = h
      (under.whole(x, most, a), under.whole(y, most, b))
    case Cd.Code.more{_, +x, +y}:
      (a, b) = h
      (under.whole(x, most, a), under.whole(y, most, b))
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.stuck{}:
      {==}

def asks.with(fd: Bool, d: Cd.Def, +most: Nat, h: Pr.Def.asks(d, most)) -> Pr.Def.asks(Def.with(fd, d), most):
  match fd d:
    case False{} _:
      h
    case True{} Cd.Def.fun{_, _, +c}:
      (a, b) = h
      ((%Equal.sym(Nat, C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), cost.whole(c, False{})) : {Nat.is_le(_, most) == True{} : Bool}; a), under.whole(c, most, b))
    case True{} Cd.Def.run{_, +c}:
      (a, b) = h
      ((%Equal.sym(Nat, C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), cost.whole(c, False{})) : {Nat.is_le(_, most) == True{} : Bool}; a), under.whole(c, most, b))

def plain.low(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, C.Term.words(Pl.Def.term(d))), most) == True{} : Bool}) ->
  A.Lows(Blocks(fd, s, sg, ns, d), most):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +takes = Nv.Term.is_fun(v)
      +g = Nv.Sig.of(takes, Nv.Term.arity(v))
      +c = Nv.Def.code.of(g, sg, k, v)
      Pr.side.low(s, Def.with(fd, c), Fc.Def.args(takes, v), ns, most, asks.with(fd, c, most, Pr.def.asks(g, sg, k, v, most, hm)), Si.args.few(takes, v),
        Li.lin([C.Term.words(v), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.k{76n}, Li.Ex.v{1n}, {==}, (hm, {==})))

def room(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) ->
  {Nat.is_le(Fs.Blocks.room(Blocks(fd, s, sg, ns, d)), Pl.Room.bound(d)) == True{} : Bool}:
  Pr.blocks.room(Blocks(fd, s, sg, ns, d), Pl.Room.bound(d), plain.low(fd, s, sg, ns, d, Pl.Room.bound(d), Pr.bound.le(d)))

def fits(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def, small: {Nat.is_lt(Pl.Term.units(Pl.Def.term(d)), U32.to_nat(33554432)) == True{} : Bool}) ->
  {Pl.Blocks.fit(Blocks(fd, s, sg, ns, d), Fs.Room.most()) == True{} : Bool}:
  +bs = Blocks(fd, s, sg, ns, d)
  +t = Pl.Def.term(d)
  Pr.blocks.fit(bs, Fs.Room.most(), G.Sigs{True{}, sg}, ns, goods(fd, s, sg, ns, d), plain.low(fd, s, sg, ns, d, U32.to_nat(Fs.Room.most()), Pr.most.le(C.Term.words(t), Pl.Term.units(t), Pr.units.fst(t, Pr.words.units(t)), small)))

# Few (funs & labs)
# -----------------

def val.only.whole(v: Cd.Val, +xs: Fn.Keys(), h: Ff.Val.only(v, xs)) -> Ff.Val.only(Cd.Val.whole(v), xs):
  match v:
    case Cd.Val.lab{_}:
      h
    case Cd.Val.tup{_, +a, +b}:
      (x, y) = h
      (val.only.whole(a, xs, x), val.only.whole(b, xs, y))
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

def and.map(a: Cd.Atom, +xs: Fn.Keys(), -P: Data, -Q: Data, h: Ff.And(a, xs, P), f: P -> Q) -> Ff.And(a, xs, Q):
  match a:
    case Cd.Atom.lab{_}:
      (x, y) = h
      (x, f(y))
    case Cd.Atom.loc{_}:
      f(h)
    case Cd.Atom.glo{_}:
      f(h)
    case Cd.Atom.rfl{}:
      f(h)
    case Cd.Atom.opq{}:
      f(h)
    case Cd.Atom.nil{}:
      f(h)
    case Cd.Atom.bad{}:
      f(h)

def ands.map(as: List<&2, Cd.Atom>, +xs: Fn.Keys(), -P: Data, -Q: Data, h: Ff.Ands(as, xs, P), f: P -> Q) -> Ff.Ands(as, xs, Q):
  match as:
    case Nil{}:
      f(h)
    case Con{+a, +rest}:
      and.map(a, xs, Ff.Ands(rest, xs, P), Ff.Ands(rest, xs, Q), h, g => ands.map(rest, xs, P, Q, g, f))

def p2.map(-A: Data, -B: Data, -C: Data, -D: Data, f: A -> C, g: B -> D, p: K.P2(A, B)) -> K.P2(C, D):
  (a, b) = p
  (f(a), g(b))

def code.only.whole(c: Cd.Code, +xs: Fn.Keys(), h: Ff.Code.only(c, xs)) -> Ff.Code.only(Cd.Code.whole(c), xs):
  match c:
    case Cd.Code.ret{_}:
      h
    case Cd.Code.lit{+v}:
      val.only.whole(v, xs, h)
    case Cd.Code.eval{_}:
      h
    case Cd.Code.app{_, _, _}:
      h
    case Cd.Code.apply{_, _, _}:
      h
    case Cd.Code.min{_, _}:
      h
    case Cd.Code.call{_, _}:
      h
    case Cd.Code.jump{_}:
      h
    case Cd.Code.push{+f, +as, +d}:
      ands.map(as, xs, K.P2(Ff.Code.only(f, xs), Ff.Code.only(d, xs)), K.P2(Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs)), h, p => p2.map(Ff.Code.only(f, xs), Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs), z => code.only.whole(f, xs, z), z => code.only.whole(d, xs, z), p))
    case Cd.Code.clo{_, +f, +as, +d}:
      ands.map(as, xs, K.P2(Ff.Code.only(f, xs), Ff.Code.only(d, xs)), K.P2(Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs)), h, p => p2.map(Ff.Code.only(f, xs), Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs), z => code.only.whole(f, xs, z), z => code.only.whole(d, xs, z), p))
    case Cd.Code.exp{+f, +as, +d}:
      ands.map(as, xs, K.P2(Ff.Code.only(f, xs), Ff.Code.only(d, xs)), K.P2(Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs)), h, p => p2.map(Ff.Code.only(f, xs), Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs), z => code.only.whole(f, xs, z), z => code.only.whole(d, xs, z), p))
    case Cd.Code.tup{_, +a, +b, +d}:
      and.map(a, xs, Ff.And(b, xs, Ff.Code.only(d, xs)), Ff.And(b, xs, Ff.Code.only(Cd.Code.whole(d), xs)), h, g => and.map(b, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), g, z => code.only.whole(d, xs, z)))
    case Cd.Code.con{+a, +b, +d}:
      and.map(a, xs, Ff.And(b, xs, Ff.Code.only(d, xs)), Ff.And(b, xs, Ff.Code.only(Cd.Code.whole(d), xs)), h, g => and.map(b, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), g, z => code.only.whole(d, xs, z)))
    case Cd.Code.pap{_, _, +a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.open{+a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.split{_, +a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.unpair{+a, +d}:
      (q, g) = h
      (q, and.map(a, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), g, z => code.only.whole(d, xs, z)))
    case Cd.Code.data{+a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.rfl{+a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.cut{+as, +d}:
      ands.map(as, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.mat{+a, +k, +x, +y}:
      and.map(a, xs, K.P2(Fn.In(xs, k), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs))), K.P2(Fn.In(xs, k), K.P2(Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs))), h,
        p => p2.map(Fn.In(xs, k), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), Fn.In(xs, k), K.P2(Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs)), u => u,
          q => p2.map(Ff.Code.only(x, xs), Ff.Code.only(y, xs), Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs), z => code.only.whole(x, xs, z), z => code.only.whole(y, xs, z), q), p))
    case Cd.Code.case{+a, +k, _, +x, +y}:
      and.map(a, xs, K.P2(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)))),
        K.P2(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs)))), h,
        p => p2.map(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs))), Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs))), u => u,
          q => p2.map(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs)), u => u,
            w => p2.map(Ff.Code.only(x, xs), Ff.Code.only(y, xs), Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs), z => code.only.whole(x, xs, z), z => code.only.whole(y, xs, z), w), q), p))
    case Cd.Code.more{+a, +x, +y}:
      and.map(a, xs, K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), K.P2(Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs)), h,
        p => p2.map(Ff.Code.only(x, xs), Ff.Code.only(y, xs), Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs), z => code.only.whole(x, xs, z), z => code.only.whole(y, xs, z), p))
    case Cd.Code.stuck{}:
      Unit{}

# Weight (bytes load)
# -------------------

def lit.cost.whole(v: Cd.Val, +r: Nat, +o: Nat) -> {By.Lit.cost(Cd.Val.whole(v), r, o) == By.Lit.cost(v, r, o) : Nat}:
  match v:
    case Cd.Val.tup{_, +a, +b}:
      +p = Nat.add(53n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o)))
      Equal.cong(Nat, Nat, z => Nat.add(p, z), Nat.add(By.Lit.cost(Cd.Val.whole(a), r, o), By.Lit.cost(Cd.Val.whole(b), r, o)), Nat.add(By.Lit.cost(a, r, o), By.Lit.cost(b, r, o)), add2.eq(By.Lit.cost(Cd.Val.whole(a), r, o), By.Lit.cost(a, r, o), By.Lit.cost(Cd.Val.whole(b), r, o), By.Lit.cost(b, r, o), lit.cost.whole(a, r, o), lit.cost.whole(b, r, o)))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def open.cost.cong(x: By.Know, +r: Nat, +o: Nat, +late: Bool, -f: By.Know -> By.Know -> Bool -> Nat, -g: By.Know -> By.Know -> Bool -> Nat,
  h: @+a: By.Know -> @+b: By.Know -> @+l: Bool -> {f(a, b, l) == g(a, b, l) : Nat}) -> {By.Open.cost(x, r, o, late, f) == By.Open.cost(x, r, o, late, g) : Nat}:
  match x:
    case By.Know.list{+a, +b}:
      h(a, b, late)
    case By.Know.at{+w}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, w), z))), f(By.Know.loc(r), By.Know.loc(r), False{}), g(By.Know.loc(r), By.Know.loc(r), False{}), h(By.Know.loc(r), By.Know.loc(r), False{}))
    case By.Know.lab{}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(By.Know.loc(r), By.Know.loc(r), False{}), g(By.Know.loc(r), By.Know.loc(r), False{}), h(By.Know.loc(r), By.Know.loc(r), False{}))
    case By.Know.nil{}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(By.Know.loc(r), By.Know.loc(r), False{}), g(By.Know.loc(r), By.Know.loc(r), False{}), h(By.Know.loc(r), By.Know.loc(r), False{}))
    case By.Know.imm{}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(By.Know.loc(r), By.Know.loc(r), False{}), g(By.Know.loc(r), By.Know.loc(r), False{}), h(By.Know.loc(r), By.Know.loc(r), False{}))

def block.bytes.eq(+f: Cd.Code, +fe: List<&2, By.Know>, +nw: Nat, +k: Nat,
  e1: {By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, k, False{}) == By.Code.cost(f, 1n, 2n, fe, k, False{}) : Nat},
  e2: {By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, k, False{}) == By.Code.cost(f, 2n, 3n, fe, k, False{}) : Nat},
  e3: {By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, k, False{}) == By.Code.cost(f, 5n, 5n, fe, k, False{}) : Nat}) ->
  {By.Block.cost(Cd.Code.whole(f), fe, nw, k, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, k, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, k, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, k, False{})) ==
   By.Block.cost(f, fe, nw, k, By.Code.cost(f, 1n, 2n, fe, k, False{}), By.Code.cost(f, 2n, 3n, fe, k, False{}), By.Code.cost(f, 5n, 5n, fe, k, False{})) : Nat}:
  +x1 = By.Code.cost(f, 1n, 2n, fe, k, False{})
  +x2 = By.Code.cost(f, 2n, 3n, fe, k, False{})
  +x3 = By.Code.cost(f, 5n, 5n, fe, k, False{})
  %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, k, False{}), x1, e1) :
    {By.Block.cost(Cd.Code.whole(f), fe, nw, k, _, By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, k, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, k, False{})) == By.Block.cost(f, fe, nw, k, x1, x2, x3) : Nat}
  %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, k, False{}), x2, e2) :
    {By.Block.cost(Cd.Code.whole(f), fe, nw, k, x1, _, By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, k, False{})) == By.Block.cost(f, fe, nw, k, x1, x2, x3) : Nat}
  %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, k, False{}), x3, e3) :
    {By.Block.cost(Cd.Code.whole(f), fe, nw, k, x1, x2, _) == By.Block.cost(f, fe, nw, k, x1, x2, x3) : Nat}
  block.cost.whole(f, fe, nw, k, x1, x2, x3)

def bytes.cost.whole(c: Cd.Code, +r: Nat, +o: Nat, +env: List<&2, By.Know>, +k: Nat, +late: Bool) ->
  {By.Code.cost(Cd.Code.whole(c), r, o, env, k, late) == By.Code.cost(c, r, o, env, k, late) : Nat}:
  match c:
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{+v}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(21n, Nat.add(r, o)), Nat.add(Nat.mul(2n, k), z)), By.Lit.cost(Cd.Val.whole(v), r, o), By.Lit.cost(v, r, o), lit.cost.whole(v, r, o))
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.push{+f, +as, +d}:
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), z))),
        Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 6n, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 6n, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 6n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 6n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, env, 1n+r, True{})),
        Nat.add(By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{})), By.Code.cost(d, r, o, env, 1n+r, True{})),
        add2.eq(By.Block.cost(Cd.Code.whole(f), fe, 2n, 6n, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 6n, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 6n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 6n, False{})),
          By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{})),
          By.Code.cost(Cd.Code.whole(d), r, o, env, 1n+r, True{}), By.Code.cost(d, r, o, env, 1n+r, True{}),
          block.bytes.eq(f, fe, 2n, 6n, bytes.cost.whole(f, 1n, 2n, fe, 6n, False{}), bytes.cost.whole(f, 2n, 3n, fe, 6n, False{}), bytes.cost.whole(f, 5n, 5n, fe, 6n, False{})),
          bytes.cost.whole(d, r, o, env, 1n+r, True{})))
    case Cd.Code.clo{+q, +f, +as, +d}:
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +n = By.Caps.count(xs)
      Equal.cong(Nat, Nat, z => Nat.add(By.Hold.cost(n, r, o, xs), z),
        Nat.add(By.Block.cost(Cd.Code.whole(f), fe, By.Fun.words(q), 2n, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))),
        Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{})), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))),
        add2.eq(By.Block.cost(Cd.Code.whole(f), fe, By.Fun.words(q), 2n, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})),
          By.Block.cost(f, fe, By.Fun.words(q), 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{})),
          By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)),
          block.bytes.eq(f, fe, By.Fun.words(q), 2n, bytes.cost.whole(f, 1n, 2n, fe, 2n, False{}), bytes.cost.whole(f, 2n, 3n, fe, 2n, False{}), bytes.cost.whole(f, 5n, 5n, fe, 2n, False{})),
          bytes.cost.whole(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))))
    case Cd.Code.exp{+f, +as, +d}:
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, Nil{})
      +n = By.Caps.count(xs)
      Equal.cong(Nat, Nat, z => Nat.add(By.Hold.cost(n, r, o, xs), z),
        Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 2n, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))),
        Nat.add(By.Block.cost(f, fe, 2n, 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{})), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))),
        add2.eq(By.Block.cost(Cd.Code.whole(f), fe, 2n, 2n, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})),
          By.Block.cost(f, fe, 2n, 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{})),
          By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)),
          block.bytes.eq(f, fe, 2n, 2n, bytes.cost.whole(f, 1n, 2n, fe, 2n, False{}), bytes.cost.whole(f, 2n, 3n, fe, 2n, False{}), bytes.cost.whole(f, 5n, 5n, fe, 2n, False{})),
          bytes.cost.whole(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))))
    case Cd.Code.pap{_, _, +a, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(By.Atom.price(a, env, r), z)),
        By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}),
        bytes.cost.whole(d, r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}))
    case Cd.Code.tup{_, +a, +b, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(37n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(By.Atom.price(a, env, r), Nat.add(By.Atom.price(b, env, r), z))),
        By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}),
        bytes.cost.whole(d, r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}))
    case Cd.Code.con{+a, +b, +d}:
      +env2 = By.Env.with(env, [By.Know.list{By.Atom.know(a, env), By.Atom.know(b, env)}])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(6n, Nat.mul(2n, r)), Nat.add(By.Late(late, r, o), Nat.add(By.Atom.price(a, env, r), Nat.add(By.Atom.price(b, env, r), z)))),
        By.Code.cost(Cd.Code.whole(d), r, o, env2, k, False{}), By.Code.cost(d, r, o, env2, k, False{}), bytes.cost.whole(d, r, o, env2, k, False{}))
    case Cd.Code.open{+a, +d}:
      open.cost.cong(By.Atom.know(a, env), r, o, late, x => y => l => By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [x, y]), k, l), x => y => l => By.Code.cost(d, r, o, By.Env.with(env, [x, y]), k, l),
        +x => +y => +l => bytes.cost.whole(d, r, o, By.Env.with(env, [x, y]), k, l))
    case Cd.Code.split{_, +a, +d}:
      +env2 = By.Env.with(env, [By.Know.load(r), By.Know.load(r)])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(46n, Nat.mul(5n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), z)),
        By.Code.cost(Cd.Code.whole(d), r, o, env2, k, False{}), By.Code.cost(d, r, o, env2, k, False{}), bytes.cost.whole(d, r, o, env2, k, False{}))
    case Cd.Code.unpair{+a, +d}:
      +env2 = By.Env.with(env, [By.Know.loc(r), By.Know.load(r), By.Know.load(r)])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(58n, Nat.mul(6n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), z)),
        By.Code.cost(Cd.Code.whole(d), r, o, env2, k, False{}), By.Code.cost(d, r, o, env2, k, False{}), bytes.cost.whole(d, r, o, env2, k, False{}))
    case Cd.Code.data{+a, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(13n, Nat.add(By.Late(late, r, o), Nat.add(By.Atom.price(a, env, r), z))),
        By.Code.cost(Cd.Code.whole(d), r, o, env, k, late), By.Code.cost(d, r, o, env, k, late), bytes.cost.whole(d, r, o, env, k, late))
    case Cd.Code.rfl{+a, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(14n, Nat.add(By.Late(late, r, o), Nat.add(By.Atom.price(a, env, r), z))),
        By.Code.cost(Cd.Code.whole(d), r, o, env, k, late), By.Code.cost(d, r, o, env, k, late), bytes.cost.whole(d, r, o, env, k, late))
    case Cd.Code.mat{+a, _, +h, +m}:
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(h), r, o, env, k, late), By.Code.cost(h, r, o, env, k, late), bytes.cost.whole(h, r, o, env, k, late)) :
        {By.Mat.cost(By.Atom.know(a, env), r, o, late, _, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late)) == By.Mat.cost(By.Atom.know(a, env), r, o, late, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late), By.Code.cost(m, r, o, env, k, late), bytes.cost.whole(m, r, o, env, k, late)) :
        {By.Mat.cost(By.Atom.know(a, env), r, o, late, By.Code.cost(h, r, o, env, k, late), _) == By.Mat.cost(By.Atom.know(a, env), r, o, late, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      {==}
    case Cd.Code.more{+a, +h, +m}:
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(h), r, o, env, k, late), By.Code.cost(h, r, o, env, k, late), bytes.cost.whole(h, r, o, env, k, late)) :
        {By.More.cost(By.Atom.know(a, env), r, _, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late)) == By.More.cost(By.Atom.know(a, env), r, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late), By.Code.cost(m, r, o, env, k, late), bytes.cost.whole(m, r, o, env, k, late)) :
        {By.More.cost(By.Atom.know(a, env), r, By.Code.cost(h, r, o, env, k, late), _) == By.More.cost(By.Atom.know(a, env), r, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      {==}
    case Cd.Code.case{+a, +j, +n, +h, +m}:
      +env2 = By.Env.with(env, By.Loads.know(n, r))
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), n, r), By.Tree.cost(Sl.Tree.named(j))), z))),
        Nat.add(By.Code.cost(Cd.Code.whole(h), r, o, env2, k, False{}), By.Code.cost(Cd.Code.whole(m), r, o, env, k, False{})),
        Nat.add(By.Code.cost(h, r, o, env2, k, False{}), By.Code.cost(m, r, o, env, k, False{})),
        add2.eq(By.Code.cost(Cd.Code.whole(h), r, o, env2, k, False{}), By.Code.cost(h, r, o, env2, k, False{}), By.Code.cost(Cd.Code.whole(m), r, o, env, k, False{}), By.Code.cost(m, r, o, env, k, False{}), bytes.cost.whole(h, r, o, env2, k, False{}), bytes.cost.whole(m, r, o, env, k, False{})))
    case Cd.Code.cut{+as, +d}:
      bytes.cost.whole(d, r, o, By.Atoms.know(as, env), k, late)

def main.cost.whole(+c: Cd.Code, +x: By.Know, +nw: Nat) -> {By.Main.cost(Cd.Code.whole(c), x, nw) == By.Main.cost(c, x, nw) : Nat}:
  +env = {[x] : List<&2, By.Know>}
  block.bytes.eq(c, env, nw, 2n, bytes.cost.whole(c, 1n, 2n, env, 2n, False{}), bytes.cost.whole(c, 2n, 3n, env, 2n, False{}), bytes.cost.whole(c, 5n, 5n, env, 2n, False{}))

def slim.whole(c: Cd.Code, h: By.Slim(c)) -> By.Slim(Cd.Code.whole(c)):
  match c:
    case Cd.Code.push{+f, _, +d}:
      ((a, b), (e, g)) = h
      ((a, (%Equal.sym(Nat, By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), saves.whole(d)) : By.Ok(Nat.is_lt(_, 4n)); b)), (slim.whole(f, e), slim.whole(d, g)))
    case Cd.Code.clo{_, +f, _, +d}:
      ((a, b), e) = h
      ((a, (%Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : By.Ok(_); b)), slim.whole(f, e))
    case Cd.Code.exp{+f, _, +d}:
      ((a, b), e) = h
      ((a, (%Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : By.Ok(_); b)), slim.whole(f, e))
    case Cd.Code.tup{_, _, _, +d}:
      %Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : By.Ok(_)
      h
    case Cd.Code.pap{_, _, _, +d}:
      %Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : By.Ok(_)
      h
    case Cd.Code.con{_, _, +d}:
      slim.whole(d, h)
    case Cd.Code.open{_, +d}:
      slim.whole(d, h)
    case Cd.Code.split{_, _, +d}:
      slim.whole(d, h)
    case Cd.Code.unpair{_, +d}:
      slim.whole(d, h)
    case Cd.Code.data{_, +d}:
      slim.whole(d, h)
    case Cd.Code.rfl{_, +d}:
      slim.whole(d, h)
    case Cd.Code.cut{_, +d}:
      slim.whole(d, h)
    case Cd.Code.mat{_, _, +x, +y}:
      (a, b) = h
      (slim.whole(x, a), slim.whole(y, b))
    case Cd.Code.more{_, +x, +y}:
      (a, b) = h
      (slim.whole(x, a), slim.whole(y, b))
    case Cd.Code.case{_, _, _, +x, +y}:
      (a, (b, e)) = h
      (a, (slim.whole(x, b), slim.whole(y, e)))
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.stuck{}:
      {==}
