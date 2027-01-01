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
import ../../Code/proofs/view.bend as Cv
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
import ./frames.bend as Fr
import ./cost.bend as C
import ./asks.bend as A
import ./room.bend as Pr
import ./bytes.bend as By
import ./few_names.bend as Fn
import ./few_select.bend as Fs2
import ./few_flat.bend as Ff
import ../../../Shared/proofs/nums.bend as Nu

# Whole wrapper
# -------------

def Code.with(fd: Bool, c: Cd.Code) -> Cd.Code:
  match fd:
    case True{}: Cd.Code.whole(c)
    case False{}: c

def Def.with(fd: Bool, d: Cd.Def) -> Cd.Def:
  match fd:
    case True{}: Cd.Def.whole(d)
    case False{}: d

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
    case Cd.Code.ret{_}: h
    case Cd.Code.eval{_}: h
    case Cd.Code.app{_, _, _}: h
    case Cd.Code.apply{_, _, _}: h
    case Cd.Code.min{_, _}: h
    case Cd.Code.stuck{}: h

def def.calm.whole(d: Cd.Def, +sg: G.Sigs, h: Cm.Def.calm(d, sg)) -> Cm.Def.calm(Cd.Def.whole(d), sg):
  match d:
    case Cd.Def.fun{_, _, +c}: calm.whole(c, sg, h)
    case Cd.Def.run{_, +c}: calm.whole(c, sg, h)

def def.calm.with(fd: Bool, +d: Cd.Def, +sg: G.Sigs, h: Cm.Def.calm(d, sg)) -> Cm.Def.calm(Def.with(fd, d), sg):
  match fd:
    case True{}: def.calm.whole(d, sg, h)
    case False{}: h

def self.with(fd: Bool, d: Cd.Def, -sg: G.Sigs, h: Si.Self(d, sg)) -> Si.Self(Def.with(fd, d), sg):
  match fd d:
    case False{} _: h
    case True{} Cd.Def.fun{_, _, _}: h
    case True{} Cd.Def.run{_, _}: h

def last.with(fd: Bool, s: Nt.Side, ds: List<&2, Bool>, d: Cd.Def, -sg: G.Sigs, -ns: Nm.Trie<Fc.Info>, h: Si.Last(s, ds, d, sg, ns)) -> Si.Last(s, ds, Def.with(fd, d), sg, ns):
  match fd s ds d:
    case False{} _ _ _: h
    case True{} Nt.Side.value{} Con{_, _} Cd.Def.fun{_, _, _}: h
    case True{} Nt.Side.value{} Con{_, _} Cd.Def.run{_, _}: h
    case True{} Nt.Side.value{} Nil{} Cd.Def.fun{_, _, _}: h
    case True{} Nt.Side.value{} Nil{} Cd.Def.run{_, _}: h
    case True{} Nt.Side.call{} _ Cd.Def.fun{_, _, _}: h
    case True{} Nt.Side.call{} _ Cd.Def.run{_, _}: h
    case True{} Nt.Side.tree{} _ Cd.Def.fun{_, _, _}: h
    case True{} Nt.Side.tree{} _ Cd.Def.run{_, _}: h

def name.with(fd: Bool, d: Cd.Def) -> {Cd.Def.name(Def.with(fd, d)) == Cd.Def.name(d) : List<&2, Word(8n)>}:
  match fd d:
    case False{} _: {==}
    case True{} Cd.Def.fun{_, _, _}: {==}
    case True{} Cd.Def.run{_, _}: {==}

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

# each frame of these blocks has a block among them
def frames(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def) -> Fr.Every(Blocks(fd, s, sg, ns, d), Blocks(fd, s, sg, ns, d)):
  match d:
    case Bk.Def{+k, +T, +v, +x}:
      Fr.side(s, ns, Fc.Def.args(Nv.Term.is_fun(v), v), Def.with(fd, Nv.Def.code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, k, v)))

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

def p2.eq(-A: Data, r: K.P2(A, A)) -> Data:
  (a, b) = r
  {a == b : A}

def add2.eq(+a: Nat, +b: Nat, +c: Nat, +d: Nat, e1: {a == b : Nat}, e2: {c == d : Nat}) -> {Nat.add(a, c) == Nat.add(b, d) : Nat}:
  K.cong2(Nat, Nat, Nat, Nat.add, a, b, c, d, e1, e2)

def pairs.whole(v: Cd.Val) -> {C.Val.pairs(Cd.Val.whole(v)) == C.Val.pairs(v) : Nat}:
  match v:
    case Cd.Val.tup{_, +a, +b}:
      K.cong2(Nat, Nat, Nat, x => y => 1n+Nat.add(x, y),
        C.Val.pairs(Cd.Val.whole(a)), C.Val.pairs(a),
        C.Val.pairs(Cd.Val.whole(b)), C.Val.pairs(b), pairs.whole(a), pairs.whole(b))
    case Cd.Val.lab{_}: {==}
    case Cd.Val.rfl{}: {==}
    case Cd.Val.opq{}: {==}
    case Cd.Val.fun{_, _, _}: {==}
    case Cd.Val.exp{_, _}: {==}
    case Cd.Val.pap{_, _, _}: {==}
    case Cd.Val.nil{}: {==}
    case Cd.Val.con{_, _}: {==}

def takes.whole(c: Cd.Code) -> {C.Code.takes(Cd.Code.whole(c)) == C.Code.takes(c) : Bool}:
  Cv.code.at.f4(14n, 15n, Nu.n18(), Nu.n23(), K.P2(Bool, Bool), c,
    u => (C.Code.takes(Cd.Code.whole(u)), C.Code.takes(u)), _ => (False{}, False{}),
    _ => r => p2.eq(Bool, r), _ => {==}, {==},
    +_ => +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => +_ => +_ => {==}, {==})

def front.whole(c: Cd.Code) -> {C.Code.is_front(Cd.Code.whole(c)) == C.Code.is_front(c) : Bool}:
  Cv.code.at.f2(13n, Nu.n23(), K.P2(Bool, Bool), c,
    u => (C.Code.is_front(Cd.Code.whole(u)), C.Code.is_front(u)), _ => (False{}, False{}),
    _ => r => p2.eq(Bool, r), _ => {==}, {==},
    +u => +d => Equal.cong(Bool, Bool, b => C.Atom.is_loc(u, 1n) && b, C.Code.takes(Cd.Code.whole(d)), C.Code.takes(d), takes.whole(d)),
    {==})

def is_ret.whole(c: Cd.Code) -> {By.Code.is_ret(Cd.Code.whole(c)) == By.Code.is_ret(c) : Bool}:
  Cv.code.at.f(0n, K.P2(Bool, Bool), c,
    u => (By.Code.is_ret(Cd.Code.whole(u)), By.Code.is_ret(u)), _ => (False{}, False{}),
    _ => r => p2.eq(Bool, r), _ => {==}, {==}, +_ => {==})

def block.cost.whole(c: Cd.Code, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat) ->
  {By.Block.cost(Cd.Code.whole(c), env, nw, k, x, m, y) == By.Block.cost(c, env, nw, k, x, m, y) : Nat}:
  +fc = By.Fun.cost(nw, x, m, y)
  Cv.code.at.f4(4n, Nu.n20(), 3n, 9n, K.P2(Nat, Nat), c,
    u => (By.Block.cost(Cd.Code.whole(u), env, nw, k, x, m, y), By.Block.cost(u, env, nw, k, x, m, y)),
    _ => (fc, fc), _ => r => p2.eq(Nat, r), _ => {==}, {==},
    +_ => +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==},
    +a1 => +a2 => +d1 =>
      Cv.code.at.f(9n, K.P2(Nat, Nat), d1,
        u => (By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, u}), env, nw, k, x, m, y), By.Block.cost(Cd.Code.con{a1, a2, u}, env, nw, k, x, m, y)),
        _ => (fc, fc), _ => r => p2.eq(Nat, r), _ => {==}, {==},
        +a3 => +a4 => +d2 =>
          Cv.code.at.f(Nu.n21(), K.P2(Nat, Nat), d2,
            u => (By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, u}}), env, nw, k, x, m, y), By.Block.cost(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, u}}, env, nw, k, x, m, y)),
            _ => (fc, fc), _ => r => p2.eq(Nat, r), _ => {==}, {==},
            +as => +d3 =>
              Cv.code.at.f(Nu.n23(), K.P2(Nat, Nat), d3,
                u => (By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, Cd.Code.cut{as, u}}}), env, nw, k, x, m, y), By.Block.cost(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, Cd.Code.cut{as, u}}}, env, nw, k, x, m, y)),
                _ => (fc, fc), _ => r => p2.eq(Nat, r), _ => {==}, {==}, {==}))))

def funs.add(+a: Cd.Code, +b: Cd.Code, +n: Nat,
  x: {Ff.Code.funs(Cd.Code.whole(a)) == Ff.Code.funs(a) : Nat},
  y: {Ff.Code.funs(Cd.Code.whole(b)) == Ff.Code.funs(b) : Nat}) ->
  {Nat.add(n, Nat.add(Ff.Code.funs(Cd.Code.whole(a)), Ff.Code.funs(Cd.Code.whole(b)))) ==
   Nat.add(n, Nat.add(Ff.Code.funs(a), Ff.Code.funs(b))) : Nat}:
  K.cong2(Nat, Nat, Nat, i => j => Nat.add(n, Nat.add(i, j)),
    Ff.Code.funs(Cd.Code.whole(a)), Ff.Code.funs(a), Ff.Code.funs(Cd.Code.whole(b)), Ff.Code.funs(b), x, y)

def code.funs.whole(c: Cd.Code) -> {Ff.Code.funs(Cd.Code.whole(c)) == Ff.Code.funs(c) : Nat}:
  match c:
    case Cd.Code.push{+a, _, +b}: funs.add(a, b, 1n, code.funs.whole(a), code.funs.whole(b))
    case Cd.Code.clo{_, +a, _, +b}: funs.add(a, b, 1n, code.funs.whole(a), code.funs.whole(b))
    case Cd.Code.exp{+a, _, +b}: funs.add(a, b, 1n, code.funs.whole(a), code.funs.whole(b))
    case Cd.Code.mat{_, _, +a, +b}: funs.add(a, b, 0n, code.funs.whole(a), code.funs.whole(b))
    case Cd.Code.case{_, _, _, +a, +b}: funs.add(a, b, 0n, code.funs.whole(a), code.funs.whole(b))
    case Cd.Code.more{_, +a, +b}: funs.add(a, b, 0n, code.funs.whole(a), code.funs.whole(b))
    case Cd.Code.tup{_, _, _, d}: code.funs.whole(d)
    case Cd.Code.con{_, _, d}: code.funs.whole(d)
    case Cd.Code.pap{_, _, _, d}: code.funs.whole(d)
    case Cd.Code.open{_, d}: code.funs.whole(d)
    case Cd.Code.split{_, _, d}: code.funs.whole(d)
    case Cd.Code.unpair{_, d}: code.funs.whole(d)
    case Cd.Code.data{_, d}: code.funs.whole(d)
    case Cd.Code.rfl{_, d}: code.funs.whole(d)
    case Cd.Code.cut{_, d}: code.funs.whole(d)
    case Cd.Code.call{_, _}: {==}
    case Cd.Code.jump{_}: {==}
    case Cd.Code.lit{_}: {==}
    case Cd.Code.ret{_}: {==}
    case Cd.Code.eval{_}: {==}
    case Cd.Code.app{_, _, _}: {==}
    case Cd.Code.apply{_, _, _}: {==}
    case Cd.Code.min{_, _}: {==}
    case Cd.Code.stuck{}: {==}

def saves.map(-f: Nat -> Nat, +d: Cd.Code, e: {By.Code.saves(Cd.Code.whole(d)) == By.Code.saves(d) : Nat}) ->
  {f(By.Code.saves(Cd.Code.whole(d))) == f(By.Code.saves(d)) : Nat}:
  Equal.cong(Nat, Nat, f, By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), e)

def saves.whole(c: Cd.Code) -> {By.Code.saves(Cd.Code.whole(c)) == By.Code.saves(c) : Nat}:
  match c:
    case Cd.Code.open{_, +d}: saves.map(x => Nat.max(1n, x), d, saves.whole(d))
    case Cd.Code.clo{_, _, _, +d}: saves.map(x => Nat.max(1n, x), d, saves.whole(d))
    case Cd.Code.exp{_, _, +d}: saves.map(x => Nat.max(1n, x), d, saves.whole(d))
    case Cd.Code.cut{_, d}: saves.whole(d)
    case Cd.Code.data{_, +d}: saves.map(x => 1n+x, d, saves.whole(d))
    case Cd.Code.rfl{_, +d}: saves.map(x => 1n+x, d, saves.whole(d))
    case Cd.Code.mat{_, _, +a, +b}:
      K.cong2(Nat, Nat, Nat, x => y => 2n+Nat.add(x, y),
        By.Code.saves(Cd.Code.whole(a)), By.Code.saves(a), By.Code.saves(Cd.Code.whole(b)), By.Code.saves(b),
        saves.whole(a), saves.whole(b))
    case Cd.Code.more{_, +a, +b}:
      K.cong2(Nat, Nat, Nat, x => y => 1n+Nat.add(x, y),
        By.Code.saves(Cd.Code.whole(a)), By.Code.saves(a), By.Code.saves(Cd.Code.whole(b)), By.Code.saves(b),
        saves.whole(a), saves.whole(b))
    case Cd.Code.call{_, _}: {==}
    case Cd.Code.jump{_}: {==}
    case Cd.Code.push{_, _, _}: {==}
    case Cd.Code.tup{_, _, _, _}: {==}
    case Cd.Code.con{_, _, _}: {==}
    case Cd.Code.pap{_, _, _, _}: {==}
    case Cd.Code.split{_, _, _}: {==}
    case Cd.Code.unpair{_, _}: {==}
    case Cd.Code.case{_, _, _, _, _}: {==}
    case Cd.Code.lit{_}: {==}
    case Cd.Code.ret{_}: {==}
    case Cd.Code.eval{_}: {==}
    case Cd.Code.app{_, _, _}: {==}
    case Cd.Code.apply{_, _, _}: {==}
    case Cd.Code.min{_, _}: {==}
    case Cd.Code.stuck{}: {==}

def Code.depth(c: Cd.Code) -> Nat:
  match c:
    case Cd.Code.open{_, d}: 1n+Code.depth(d)
    case Cd.Code.split{_, _, d}: 1n+Code.depth(d)
    case Cd.Code.con{_, _, d}: 1n+Code.depth(d)
    case Cd.Code.cut{_, d}: 1n+Code.depth(d)
    case Cd.Code.push{_, _, d}: 1n+Code.depth(d)
    case Cd.Code.clo{_, _, _, d}: 1n+Code.depth(d)
    case Cd.Code.exp{_, _, d}: 1n+Code.depth(d)
    case Cd.Code.tup{_, _, _, d}: 1n+Code.depth(d)
    case Cd.Code.pap{_, _, _, d}: 1n+Code.depth(d)
    case Cd.Code.unpair{_, d}: 1n+Code.depth(d)
    case Cd.Code.data{_, d}: 1n+Code.depth(d)
    case Cd.Code.rfl{_, d}: 1n+Code.depth(d)
    case Cd.Code.mat{_, _, h, m}: 1n+Nat.max(Code.depth(h), Code.depth(m))
    case Cd.Code.more{_, h, m}: 1n+Nat.max(Code.depth(h), Code.depth(m))
    case Cd.Code.case{_, _, _, h, m}: 1n+Nat.max(Code.depth(h), Code.depth(m))
    case _: 0n

def le.drop(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: h
    case 1n+p 1n+q: le.drop(p, q, h)

def le.max.l(a: Nat, b: Nat, m: Nat, h: {Nat.is_le(Nat.max(a, b), m) == True{} : Bool}) -> {Nat.is_le(a, m) == True{} : Bool}:
  match a b m:
    case 0n _ 0n: {==}
    case 0n _ 1n+_: {==}
    case 1n+_ 0n _: h
    case 1n+_ 1n+_ 0n: h
    case 1n+p 1n+q 1n+r: le.max.l(p, q, r, h)

def le.max.r(a: Nat, b: Nat, m: Nat, h: {Nat.is_le(Nat.max(a, b), m) == True{} : Bool}) -> {Nat.is_le(b, m) == True{} : Bool}:
  match a b m:
    case 0n _ _: h
    case 1n+_ 0n 0n: {==}
    case 1n+_ 0n 1n+_: {==}
    case 1n+_ 1n+_ 0n: h
    case 1n+p 1n+q 1n+r: le.max.r(p, q, r, h)

def k0.nonlit(k: Cv.Code.K0, -G: Cv.Code.K0 -> Type, h_lit: @+v: Cd.Val -> G(Cv.CK0.lit{v}),
  h_id: @+k0: Cv.Code.K0 -> {Cd.Code.whole(Cv.Code.K0.code(k0)) == Cv.Code.K0.code(k0) : Cd.Code} -> G(k0)) -> G(k):
  match k:
    case Cv.CK0.lit{+v}: h_lit(v)
    case Cv.CK0.ret{+a}: h_id(Cv.CK0.ret{a}, {==})
    case Cv.CK0.eval{+a}: h_id(Cv.CK0.eval{a}, {==})
    case Cv.CK0.app{+d, +f, +x}: h_id(Cv.CK0.app{d, f, x}, {==})
    case Cv.CK0.apply{+t, +f, +p}: h_id(Cv.CK0.apply{t, f, p}, {==})
    case Cv.CK0.call{+j, +as}: h_id(Cv.CK0.call{j, as}, {==})
    case Cv.CK0.jump{+j}: h_id(Cv.CK0.jump{j}, {==})
    case Cv.CK0.min{+a, +b}: h_id(Cv.CK0.min{a, b}, {==})
    case Cv.CK0.stuck{}: h_id(Cv.CK0.stuck{}, {==})

def depth.k1.pos(k: Cv.Code.K1, +d: Cd.Code, h: {Nat.is_le(Code.depth(Cv.Code.K1.code(k, d)), 0n) == True{} : Bool}) -> Empty:
  match k:
    case Cv.CK1.tup{_, _, _}: K.ff(Empty, h)
    case Cv.CK1.con{_, _}: K.ff(Empty, h)
    case Cv.CK1.pap{_, _, _}: K.ff(Empty, h)
    case Cv.CK1.open{_}: K.ff(Empty, h)
    case Cv.CK1.split{_, _}: K.ff(Empty, h)
    case Cv.CK1.unpair{_}: K.ff(Empty, h)
    case Cv.CK1.data{_}: K.ff(Empty, h)
    case Cv.CK1.rfl{_}: K.ff(Empty, h)
    case Cv.CK1.cut{_}: K.ff(Empty, h)

def depth.k2.pos(k: Cv.Code.K2, +a: Cd.Code, +b: Cd.Code, h: {Nat.is_le(Code.depth(Cv.Code.K2.code(k, a, b)), 0n) == True{} : Bool}) -> Empty:
  match k:
    case Cv.CK2.mat{_, _}: K.ff(Empty, h)
    case Cv.CK2.case{_, _, _}: K.ff(Empty, h)
    case Cv.CK2.more{_}: K.ff(Empty, h)

def depth.blk.pos(k: Cv.Code.Blk, +fn: Cd.Code, +d: Cd.Code, h: {Nat.is_le(Code.depth(Cv.Code.Blk.code(k, fn, d)), 0n) == True{} : Bool}) -> Empty:
  match k:
    case Cv.CBlk.push{_}: K.ff(Empty, h)
    case Cv.CBlk.clo{_, _}: K.ff(Empty, h)
    case Cv.CBlk.exp{_}: K.ff(Empty, h)

def cost.zero.k0(k: Cv.Code.K0, +near: Bool) -> {C.Code.cost(Cd.Code.whole(Cv.Code.K0.code(k)), near) == C.Code.cost(Cv.Code.K0.code(k), near) : Nat}:
  k0.nonlit(k, u => {C.Code.cost(Cd.Code.whole(Cv.Code.K0.code(u)), near) == C.Code.cost(Cv.Code.K0.code(u), near) : Nat},
    +v => Equal.cong(Nat, Nat, Nat.double, C.Val.pairs(Cd.Val.whole(v)), C.Val.pairs(v), pairs.whole(v)),
    +u => e => Equal.cong(Cd.Code, Nat, z => C.Code.cost(z, near), Cd.Code.whole(Cv.Code.K0.code(u)), Cv.Code.K0.code(u), e))

def cost.zero(c: Cd.Code, +near: Bool, hd: {Nat.is_le(Code.depth(c), 0n) == True{} : Bool}) -> {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}:
  Cv.code.shape_ind(~Bool, ~(n => u => {Nat.is_le(Code.depth(u), 0n) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(u), n) == C.Code.cost(u, n) : Nat}),
    ~(n => k => _ => cost.zero.k0(k, n)),
    ~(n => k => d => _ => h => Empty.absurd({C.Code.cost(Cd.Code.whole(Cv.Code.K1.code(k, d)), n) == C.Code.cost(Cv.Code.K1.code(k, d), n) : Nat}, depth.k1.pos(k, d, h))),
    ~(n => k => a => b => _ => _ => h => Empty.absurd({C.Code.cost(Cd.Code.whole(Cv.Code.K2.code(k, a, b)), n) == C.Code.cost(Cv.Code.K2.code(k, a, b), n) : Nat}, depth.k2.pos(k, a, b, h))),
    ~(n => k => fn => d => _ => _ => h => Empty.absurd({C.Code.cost(Cd.Code.whole(Cv.Code.Blk.code(k, fn, d)), n) == C.Code.cost(Cv.Code.Blk.code(k, fn, d), n) : Nat}, depth.blk.pos(k, fn, d, h))),
    c, near)(hd)

def CostIH(p: Nat) -> Type:
  @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}

def by.open1(+idx: Nat, +near: Bool, c: Cd.Code, +p: Nat, -W: Cd.Code -> Cd.Code, -add: Nat -> Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool}, ih: CostIH(p),
  e: {Cv.code.sees(K.P2(Nat, Nat), Cv.code.mask_f(idx, K.P2(Nat, Nat), u => (C.Code.cost(Cd.Code.whole(W(u)), near), C.Code.cost(W(u), near)), u => (add(C.Code.cost(Cd.Code.whole(u), False{})), add(C.Code.cost(u, False{}))))) == Cv.code.sees(K.P2(Nat, Nat), Cv.code.def_f(K.P2(Nat, Nat), u => (add(C.Code.cost(Cd.Code.whole(u), False{})), add(C.Code.cost(u, False{}))))) : Cd.Code -> K.P2(Nat, Nat) -> Type},
  hit: Cv.Code.HitF(idx, K.P2(Nat, Nat), u => (C.Code.cost(Cd.Code.whole(W(u)), near), C.Code.cost(W(u), near)), u => r => {Nat.is_le(Code.depth(u), p) == True{} : Bool} -> CostIH(p) -> p2.eq(Nat, r))) ->
  {C.Code.cost(Cd.Code.whole(W(c)), near) == C.Code.cost(W(c), near) : Nat}:
  Cv.code.at.f(idx, K.P2(Nat, Nat), c,
    u => (C.Code.cost(Cd.Code.whole(W(u)), near), C.Code.cost(W(u), near)),
    u => (add(C.Code.cost(Cd.Code.whole(u), False{})), add(C.Code.cost(u, False{}))),
    u => r => {Nat.is_le(Code.depth(u), p) == True{} : Bool} -> CostIH(p) -> p2.eq(Nat, r),
    +u => hd0 => ih0 => Equal.cong(Nat, Nat, add, C.Code.cost(Cd.Code.whole(u), False{}), C.Code.cost(u, False{}), ih0(u, False{}, hd0)),
    e, hit)(hd, ih)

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
      Equal.cong(Nat, Nat, z => Nat.add(Nu.n32(), 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d5), True{}), C.Code.cost(d5, True{}), ht)

def cost.open.cut.as(+near: Bool, as: List<&2, Cd.Atom>, +d: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(d), p) == True{} : Bool}, ih: CostIH(p)) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, Cd.Code.cut{as, d}}}}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, Cd.Code.cut{as, d}}}}}}, near) : Nat}:
  match as:
    case Con{+u0, Con{+a9, Con{+u2, Nil{}}}}: cost.open.cut.twin(near, a1, qd, a3, c1, c2, c3, c4, a5, c5, u0, a9, u2, d, ih(d, True{}, hd))
    case Nil{}: Equal.cong(Nat, Nat, z => Nat.add(Nu.n32(), 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Con{_, Nil{}}: Equal.cong(Nat, Nat, z => Nat.add(Nu.n32(), 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Con{_, Con{_, Nil{}}}: Equal.cong(Nat, Nat, z => Nat.add(Nu.n32(), 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Con{_, Con{_, Con{_, Con{_, _}}}}: Equal.cong(Nat, Nat, z => Nat.add(Nu.n32(), 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))

def cost.open.true(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool}, ih: CostIH(p)) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, c}), near) == C.Code.cost(Cd.Code.open{a1, c}, near) : Nat}:
  by.open1(14n, near, c, p, u => Cd.Code.open{a1, u}, z => z, hd, ih, {==},
    +qd => +a3 => +d1 => hd1 => ih1 =>
      by.open1(9n, near, d1, p, u => Cd.Code.open{a1, Cd.Code.split{qd, a3, u}}, z => Nat.add(Nu.n32(), z), le.drop(Code.depth(d1), p, hd1), ih1, {==},
        +c1 => +c2 => +d2 => hd2 => ih2 =>
          by.open1(9n, near, d2, p, u => Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, u}}}, z => Nat.add(Nu.n32(), 2n+z), le.drop(Code.depth(d2), p, hd2), ih2, {==},
            +c3 => +c4 => +d3 => hd3 => ih3 =>
              by.open1(9n, near, d3, p, u => Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, u}}}}, z => Nat.add(Nu.n32(), 2n+2n+z), le.drop(Code.depth(d3), p, hd3), ih3, {==},
                +a5 => +c5 => +d4 => hd4 => ih4 =>
                  by.open1(Nu.n21(), near, d4, p, u => Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, u}}}}}, z => Nat.add(Nu.n32(), 2n+2n+2n+z), le.drop(Code.depth(d4), p, hd4), ih4, {==},
                    +as => +d5 => hd5 => ih5 => cost.open.cut.as(near, as, d5, a1, qd, a3, c1, c2, c3, c4, a5, c5, p, le.drop(Code.depth(d5), p, hd5), ih5))))))

def cost.go.k1(k: Cv.Code.K1, +n: Bool, +p: Nat, +d: Cd.Code, hd: {Nat.is_le(Code.depth(Cv.Code.K1.code(k, d)), 1n+p) == True{} : Bool}, ih: CostIH(p)) ->
  {C.Code.cost(Cd.Code.whole(Cv.Code.K1.code(k, d)), n) == C.Code.cost(Cv.Code.K1.code(k, d), n) : Nat}:
  match k:
    case Cv.CK1.open{+a1}: cost.open.true(n, d, a1, p, hd, ih)
    case Cv.CK1.tup{_, _, _}: Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Cv.CK1.con{_, _}: Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Cv.CK1.pap{_, _, _}: Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Cv.CK1.split{_, _}: Equal.cong(Nat, Nat, z => Nat.add(Nu.n32(), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Cv.CK1.unpair{_}: Equal.cong(Nat, Nat, z => Nat.add(Nu.n32(), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Cv.CK1.data{_}: ih(d, False{}, hd)
    case Cv.CK1.rfl{_}: ih(d, False{}, hd)
    case Cv.CK1.cut{as}:
      match as:
        case Con{_, Con{_, Con{_, Nil{}}}}: ih(d, True{}, hd)
        case Nil{}: ih(d, False{}, hd)
        case Con{_, Nil{}}: ih(d, False{}, hd)
        case Con{_, Con{_, Nil{}}}: ih(d, False{}, hd)
        case Con{_, Con{_, Con{_, Con{_, _}}}}: ih(d, False{}, hd)

def cost.go.k2(k: Cv.Code.K2, +n: Bool, +p: Nat, +a: Cd.Code, +b: Cd.Code, +hd: {Nat.is_le(Code.depth(Cv.Code.K2.code(k, a, b)), 1n+p) == True{} : Bool},
  iha: CostIH(p), ihb: CostIH(p)) ->
  {C.Code.cost(Cd.Code.whole(Cv.Code.K2.code(k, a, b)), n) == C.Code.cost(Cv.Code.K2.code(k, a, b), n) : Nat}:
  match k:
    case Cv.CK2.mat{_, _}:
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(a), False{}), C.Code.cost(a, False{}), iha(a, False{}, le.max.l(Code.depth(a), Code.depth(b), p, hd))) : {Nat.max(_, C.Code.cost(Cd.Code.whole(b), False{})) == Nat.max(C.Code.cost(a, False{}), C.Code.cost(b, False{})) : Nat}
      Equal.cong(Nat, Nat, z => Nat.max(C.Code.cost(a, False{}), z), C.Code.cost(Cd.Code.whole(b), False{}), C.Code.cost(b, False{}), ihb(b, False{}, le.max.r(Code.depth(a), Code.depth(b), p, hd)))
    case Cv.CK2.more{_}:
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(a), False{}), C.Code.cost(a, False{}), iha(a, False{}, le.max.l(Code.depth(a), Code.depth(b), p, hd))) : {Nat.max(_, C.Code.cost(Cd.Code.whole(b), False{})) == Nat.max(C.Code.cost(a, False{}), C.Code.cost(b, False{})) : Nat}
      Equal.cong(Nat, Nat, z => Nat.max(C.Code.cost(a, False{}), z), C.Code.cost(Cd.Code.whole(b), False{}), C.Code.cost(b, False{}), ihb(b, False{}, le.max.r(Code.depth(a), Code.depth(b), p, hd)))
    case Cv.CK2.case{_, +j, +r}:
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(a), False{}), C.Code.cost(a, False{}), iha(a, False{}, le.max.l(Code.depth(a), Code.depth(b), p, hd))) : {Nat.add(Nu.n24(), Nat.max(Nat.add(Fl.Arm.room(j, r), _), C.Code.cost(Cd.Code.whole(b), False{}))) == Nat.add(Nu.n24(), Nat.max(Nat.add(Fl.Arm.room(j, r), C.Code.cost(a, False{})), C.Code.cost(b, False{}))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Nu.n24(), Nat.max(Nat.add(Fl.Arm.room(j, r), C.Code.cost(a, False{})), z)), C.Code.cost(Cd.Code.whole(b), False{}), C.Code.cost(b, False{}), ihb(b, False{}, le.max.r(Code.depth(a), Code.depth(b), p, hd)))

def cost.go.blk(k: Cv.Code.Blk, +n: Bool, +p: Nat, +fn: Cd.Code, +d: Cd.Code, hd: {Nat.is_le(Code.depth(Cv.Code.Blk.code(k, fn, d)), 1n+p) == True{} : Bool}, ih: CostIH(p)) ->
  {C.Code.cost(Cd.Code.whole(Cv.Code.Blk.code(k, fn, d)), n) == C.Code.cost(Cv.Code.Blk.code(k, fn, d), n) : Nat}:
  match k:
    case Cv.CBlk.push{+as}: Equal.cong(Nat, Nat, z => Nat.add(2n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Cv.CBlk.clo{_, +as}: Equal.cong(Nat, Nat, z => Nat.add(1n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))
    case Cv.CBlk.exp{+as}: Equal.cong(Nat, Nat, z => Nat.add(1n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, hd))

def CostGo(np: K.P2(Bool, Nat), u: Cd.Code) -> Type:
  {Nat.is_le(Code.depth(u), 1n+K.p2.snd(Bool, Nat, np)) == True{} : Bool} -> CostIH(K.p2.snd(Bool, Nat, np)) -> CostIH(K.p2.snd(Bool, Nat, np)) -> {C.Code.cost(Cd.Code.whole(u), K.p2.fst(Bool, Nat, np)) == C.Code.cost(u, K.p2.fst(Bool, Nat, np)) : Nat}

def cost.whole.go(fuel: Nat, c: Cd.Code, +near: Bool, hd: {Nat.is_le(Code.depth(c), fuel) == True{} : Bool}) ->
  {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}:
  match fuel:
    case 0n: cost.zero(c, near, hd)
    case 1n+(+p):
      Cv.code.shape_ind(~K.P2(Bool, Nat), ~CostGo,
        ~(np => k => _ => _ => _ => cost.zero.k0(k, K.p2.fst(Bool, Nat, np))),
        ~(np => k => d => _ => h => iha => _ => cost.go.k1(k, K.p2.fst(Bool, Nat, np), K.p2.snd(Bool, Nat, np), d, h, iha)),
        ~(np => k => a => b => _ => _ => h => iha => ihb => cost.go.k2(k, K.p2.fst(Bool, Nat, np), K.p2.snd(Bool, Nat, np), a, b, h, iha, ihb)),
        ~(np => k => fn => d => _ => _ => h => iha => _ => cost.go.blk(k, K.p2.fst(Bool, Nat, np), K.p2.snd(Bool, Nat, np), fn, d, h, iha)),
        c, (near, p))(hd, +x => +n0 => hx => cost.whole.go(p, x, n0, hx), +x => +n0 => hx => cost.whole.go(p, x, n0, hx))

def cost.whole(+c: Cd.Code, +near: Bool) -> {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}:
  cost.whole.go(Code.depth(c), c, near, K.le.refl(Code.depth(c)))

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
    case Cd.Code.call{_, _}: h
    case Cd.Code.jump{_}: h
    case Cd.Code.ret{_}: h
    case Cd.Code.eval{_}: h
    case Cd.Code.app{_, _, _}: h
    case Cd.Code.apply{_, _, _}: h
    case Cd.Code.min{_, _}: h
    case Cd.Code.stuck{}: h

def asks.with(fd: Bool, d: Cd.Def, +most: Nat, h: Pr.Def.asks(d, most)) -> Pr.Def.asks(Def.with(fd, d), most):
  match fd d:
    case False{} _: h
    case True{} Cd.Def.fun{_, _, +c}:
      (a, b) = h
      ((%Equal.sym(Nat, C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), cost.whole(c, False{})) : {Nat.is_le(_, most) == True{} : Bool}; a), under.whole(c, most, b))
    case True{} Cd.Def.run{_, +c}:
      (a, b) = h
      ((%Equal.sym(Nat, C.Code.cost(Cd.Code.whole(c), False{}), C.Code.cost(c, False{}), cost.whole(c, False{})) : {Nat.is_le(_, most) == True{} : Bool}; a), under.whole(c, most, b))

def plain.low(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def, +most: Nat, +hm: {Nat.is_le(Nat.add(Nu.n128(), C.Term.words(Pl.Def.term(d))), most) == True{} : Bool}) ->
  A.Lows(Blocks(fd, s, sg, ns, d), most):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +takes = Nv.Term.is_fun(v)
      +g = Nv.Sig.of(takes, Nv.Term.arity(v))
      +c = Nv.Def.code.of(g, sg, k, v)
      Pr.side.low(s, Def.with(fd, c), Fc.Def.args(takes, v), ns, most, asks.with(fd, c, most, Pr.def.asks(g, sg, k, v, most, hm)), Si.args.few(takes, v),
        Li.lin([C.Term.words(v), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n128()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.k{Nu.n76()}, Li.Ex.v{1n}, {==}, (hm, {==})))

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
    case Cd.Val.tup{_, a, b}:
      (p, q) = h
      (val.only.whole(a, xs, p), val.only.whole(b, xs, q))
    case Cd.Val.lab{_}: h
    case Cd.Val.rfl{}: h
    case Cd.Val.opq{}: h
    case Cd.Val.fun{_, _, _}: h
    case Cd.Val.exp{_, _}: h
    case Cd.Val.pap{_, _, _}: h
    case Cd.Val.nil{}: h
    case Cd.Val.con{_, _}: h

type D2 is Type:
  D2{a: Data, b: Data}

def d2.imp(-P: Data, -Q: Data, r: D2) -> Type:
  match r:
    case D2{A, B}: A -> (P -> Q) -> B

def and.map(a: Cd.Atom, +xs: Fn.Keys(), -P: Data, -Q: Data, h: Ff.And(a, xs, P), f: P -> Q) -> Ff.And(a, xs, Q):
  Cv.atom.at.f(1n, D2, a, u => D2{Ff.And(u, xs, P), Ff.And(u, xs, Q)}, _ => D2{P, Q},
    _ => r => d2.imp(P, Q, r),
    _ => h0 => f0 => f0(h0), {==}, +k => p => f0 => Cv.p2_map(Fn.In(xs, k), P, Fn.In(xs, k), Q, z => z, f0, p))(h, f)

def ands.map(as: List<&2, Cd.Atom>, +xs: Fn.Keys(), -P: Data, -Q: Data, h: Ff.Ands(as, xs, P), f: P -> Q) -> Ff.Ands(as, xs, Q):
  match as:
    case Nil{}: f(h)
    case Con{+a, +rest}: and.map(a, xs, Ff.Ands(rest, xs, P), Ff.Ands(rest, xs, Q), h, g => ands.map(rest, xs, P, Q, g, f))

def only.atom(+a: Cd.Atom, +xs: Fn.Keys(), +d: Cd.Code,
  ih: Ff.Code.only(d, xs) -> Ff.Code.only(Cd.Code.whole(d), xs),
  h: Ff.And(a, xs, Ff.Code.only(d, xs))) -> Ff.And(a, xs, Ff.Code.only(Cd.Code.whole(d), xs)):
  and.map(a, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), h, ih)

def only.pair(+a: Cd.Atom, +b: Cd.Atom, +xs: Fn.Keys(), +d: Cd.Code,
  ih: Ff.Code.only(d, xs) -> Ff.Code.only(Cd.Code.whole(d), xs),
  h: Ff.And(a, xs, Ff.And(b, xs, Ff.Code.only(d, xs)))) ->
  Ff.And(a, xs, Ff.And(b, xs, Ff.Code.only(Cd.Code.whole(d), xs))):
  and.map(a, xs, Ff.And(b, xs, Ff.Code.only(d, xs)), Ff.And(b, xs, Ff.Code.only(Cd.Code.whole(d), xs)),
    h, only.atom(b, xs, d, ih))

def only.block(+as: List<&2, Cd.Atom>, +xs: Fn.Keys(), +f: Cd.Code, +d: Cd.Code,
  ihf: Ff.Code.only(f, xs) -> Ff.Code.only(Cd.Code.whole(f), xs),
  ihd: Ff.Code.only(d, xs) -> Ff.Code.only(Cd.Code.whole(d), xs),
  h: Ff.Ands(as, xs, K.P2(Ff.Code.only(f, xs), Ff.Code.only(d, xs)))) ->
  Ff.Ands(as, xs, K.P2(Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs))):
  -p = Ff.Code.only(f, xs)
  -q = Ff.Code.only(d, xs)
  -r = Ff.Code.only(Cd.Code.whole(f), xs)
  -s = Ff.Code.only(Cd.Code.whole(d), xs)
  ands.map(as, xs, K.P2(p, q), K.P2(r, s), h, Cv.p2_map(p, q, r, s, ihf, ihd))

def code.only.whole(c: Cd.Code, +xs: Fn.Keys(), h: Ff.Code.only(c, xs)) -> Ff.Code.only(Cd.Code.whole(c), xs):
  match c:
    case Cd.Code.lit{v}:
      val.only.whole(v, xs, h)
    case Cd.Code.push{+f, as, +d}:
      only.block(as, xs, f, d, code.only.whole(f, xs), code.only.whole(d, xs), h)
    case Cd.Code.clo{_, +f, as, +d}:
      only.block(as, xs, f, d, code.only.whole(f, xs), code.only.whole(d, xs), h)
    case Cd.Code.exp{+f, as, +d}:
      only.block(as, xs, f, d, code.only.whole(f, xs), code.only.whole(d, xs), h)
    case Cd.Code.tup{_, a, b, +d}:
      only.pair(a, b, xs, d, code.only.whole(d, xs), h)
    case Cd.Code.con{a, b, +d}:
      only.pair(a, b, xs, d, code.only.whole(d, xs), h)
    case Cd.Code.pap{_, _, a, +d}:
      only.atom(a, xs, d, code.only.whole(d, xs), h)
    case Cd.Code.open{a, +d}:
      only.atom(a, xs, d, code.only.whole(d, xs), h)
    case Cd.Code.split{_, a, +d}:
      only.atom(a, xs, d, code.only.whole(d, xs), h)
    case Cd.Code.unpair{a, +d}:
      (q, g) = h
      (q, only.atom(a, xs, d, code.only.whole(d, xs), g))
    case Cd.Code.data{a, +d}:
      only.atom(a, xs, d, code.only.whole(d, xs), h)
    case Cd.Code.rfl{a, +d}:
      only.atom(a, xs, d, code.only.whole(d, xs), h)
    case Cd.Code.cut{+as, +d}:
      ands.map(as, xs, Ff.Code.only(d, xs), Ff.Code.only(Cd.Code.whole(d), xs), h, code.only.whole(d, xs))
    case Cd.Code.mat{+a, +k, +x, +y}:
      -l = Fn.In(xs, k)
      -p = Ff.Code.only(x, xs)
      -q = Ff.Code.only(y, xs)
      -r = Ff.Code.only(Cd.Code.whole(x), xs)
      -s = Ff.Code.only(Cd.Code.whole(y), xs)
      and.map(a, xs, K.P2(l, K.P2(p, q)), K.P2(l, K.P2(r, s)), h,
        Cv.p3_map(l, p, q, l, r, s, u => u, code.only.whole(x, xs), code.only.whole(y, xs)))
    case Cd.Code.case{+a, +k, _, +x, +y}:
      -l = Fn.In(xs, k)
      -b = Fs2.Arm.only(k, xs)
      -p = Ff.Code.only(x, xs)
      -q = Ff.Code.only(y, xs)
      -r = Ff.Code.only(Cd.Code.whole(x), xs)
      -s = Ff.Code.only(Cd.Code.whole(y), xs)
      and.map(a, xs, K.P2(l, K.P2(b, K.P2(p, q))), K.P2(l, K.P2(b, K.P2(r, s))), h,
        Cv.p3_map(l, b, K.P2(p, q), l, b, K.P2(r, s), u => u, u => u,
          Cv.p2_map(p, q, r, s, code.only.whole(x, xs), code.only.whole(y, xs))))
    case Cd.Code.more{+a, +x, +y}:
      -p = Ff.Code.only(x, xs)
      -q = Ff.Code.only(y, xs)
      -r = Ff.Code.only(Cd.Code.whole(x), xs)
      -s = Ff.Code.only(Cd.Code.whole(y), xs)
      and.map(a, xs, K.P2(p, q), K.P2(r, s), h,
        Cv.p2_map(p, q, r, s, code.only.whole(x, xs), code.only.whole(y, xs)))
    case Cd.Code.call{_, _}: h
    case Cd.Code.jump{_}: h
    case Cd.Code.ret{_}: h
    case Cd.Code.eval{_}: h
    case Cd.Code.app{_, _, _}: h
    case Cd.Code.apply{_, _, _}: h
    case Cd.Code.min{_, _}: h
    case Cd.Code.stuck{}: h

# Weight (bytes load)
# -------------------

def lit.cost.whole(v: Cd.Val, +r: Nat, +o: Nat) -> {By.Lit.cost(Cd.Val.whole(v), r, o) == By.Lit.cost(v, r, o) : Nat}:
  match v:
    case Cd.Val.tup{_, +a, +b}:
      +p = Nat.add(Nu.n53(), Nat.add(Nat.mul(6n, r), Nat.mul(4n, o)))
      K.cong2(Nat, Nat, Nat, x => y => Nat.add(p, Nat.add(x, y)),
        By.Lit.cost(Cd.Val.whole(a), r, o), By.Lit.cost(a, r, o),
        By.Lit.cost(Cd.Val.whole(b), r, o), By.Lit.cost(b, r, o),
        lit.cost.whole(a, r, o), lit.cost.whole(b, r, o))
    case Cd.Val.lab{_}: {==}
    case Cd.Val.rfl{}: {==}
    case Cd.Val.opq{}: {==}
    case Cd.Val.fun{_, _, _}: {==}
    case Cd.Val.exp{_, _}: {==}
    case Cd.Val.pap{_, _, _}: {==}
    case Cd.Val.nil{}: {==}
    case Cd.Val.con{_, _}: {==}

def open.cost.cong(x: By.Know, +r: Nat, +o: Nat, +late: Bool, -f: By.Know -> By.Know -> Bool -> Nat, -g: By.Know -> By.Know -> Bool -> Nat,
  h: @+a: By.Know -> @+b: By.Know -> @+l: Bool -> {f(a, b, l) == g(a, b, l) : Nat}) -> {By.Open.cost(x, r, o, late, f) == By.Open.cost(x, r, o, late, g) : Nat}:
  match x:
    case By.Know.list{+a, +b}: h(a, b, late)
    case By.Know.at{+w}: Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, w), z))), f(By.Know.loc(r), By.Know.loc(r), False{}), g(By.Know.loc(r), By.Know.loc(r), False{}), h(By.Know.loc(r), By.Know.loc(r), False{}))
    case By.Know.lab{}: Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(By.Know.loc(r), By.Know.loc(r), False{}), g(By.Know.loc(r), By.Know.loc(r), False{}), h(By.Know.loc(r), By.Know.loc(r), False{}))
    case By.Know.nil{}: Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(By.Know.loc(r), By.Know.loc(r), False{}), g(By.Know.loc(r), By.Know.loc(r), False{}), h(By.Know.loc(r), By.Know.loc(r), False{}))
    case By.Know.imm{}: Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(By.Know.loc(r), By.Know.loc(r), False{}), g(By.Know.loc(r), By.Know.loc(r), False{}), h(By.Know.loc(r), By.Know.loc(r), False{}))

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

def blk.bytes.eq(+base: Nat, +f: Cd.Code, +d: Cd.Code, +fe: List<&2, By.Know>, +nw: Nat, +kf: Nat, +r: Nat, +o: Nat, +env2: List<&2, By.Know>, +kd: Nat, +ld: Bool,
  e1: {By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, kf, False{}) == By.Code.cost(f, 1n, 2n, fe, kf, False{}) : Nat},
  e2: {By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, kf, False{}) == By.Code.cost(f, 2n, 3n, fe, kf, False{}) : Nat},
  e3: {By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, kf, False{}) == By.Code.cost(f, 5n, 5n, fe, kf, False{}) : Nat},
  ed: {By.Code.cost(Cd.Code.whole(d), r, o, env2, kd, ld) == By.Code.cost(d, r, o, env2, kd, ld) : Nat}) ->
  {Nat.add(base, Nat.add(By.Block.cost(Cd.Code.whole(f), fe, nw, kf, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, kf, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, kf, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, kf, False{})), By.Code.cost(Cd.Code.whole(d), r, o, env2, kd, ld))) ==
   Nat.add(base, Nat.add(By.Block.cost(f, fe, nw, kf, By.Code.cost(f, 1n, 2n, fe, kf, False{}), By.Code.cost(f, 2n, 3n, fe, kf, False{}), By.Code.cost(f, 5n, 5n, fe, kf, False{})), By.Code.cost(d, r, o, env2, kd, ld))) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(base, z),
    Nat.add(By.Block.cost(Cd.Code.whole(f), fe, nw, kf, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, kf, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, kf, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, kf, False{})), By.Code.cost(Cd.Code.whole(d), r, o, env2, kd, ld)),
    Nat.add(By.Block.cost(f, fe, nw, kf, By.Code.cost(f, 1n, 2n, fe, kf, False{}), By.Code.cost(f, 2n, 3n, fe, kf, False{}), By.Code.cost(f, 5n, 5n, fe, kf, False{})), By.Code.cost(d, r, o, env2, kd, ld)),
    add2.eq(
      By.Block.cost(Cd.Code.whole(f), fe, nw, kf, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, kf, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, kf, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, kf, False{})),
      By.Block.cost(f, fe, nw, kf, By.Code.cost(f, 1n, 2n, fe, kf, False{}), By.Code.cost(f, 2n, 3n, fe, kf, False{}), By.Code.cost(f, 5n, 5n, fe, kf, False{})),
      By.Code.cost(Cd.Code.whole(d), r, o, env2, kd, ld), By.Code.cost(d, r, o, env2, kd, ld),
      block.bytes.eq(f, fe, nw, kf, e1, e2, e3), ed))

def bytes.cost.whole(c: Cd.Code, +r: Nat, +o: Nat, +env: List<&2, By.Know>, +k: Nat, +late: Bool) ->
  {By.Code.cost(Cd.Code.whole(c), r, o, env, k, late) == By.Code.cost(c, r, o, env, k, late) : Nat}:
  match c:
    case Cd.Code.stuck{}: {==}
    case Cd.Code.ret{_}: {==}
    case Cd.Code.eval{_}: {==}
    case Cd.Code.app{_, _, _}: {==}
    case Cd.Code.apply{_, _, _}: {==}
    case Cd.Code.call{_, _}: {==}
    case Cd.Code.jump{_}: {==}
    case Cd.Code.min{_, _}: {==}
    case Cd.Code.lit{+v}: Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nu.n21(), Nat.add(r, o)), Nat.add(Nat.mul(2n, k), z)), By.Lit.cost(Cd.Val.whole(v), r, o), By.Lit.cost(v, r, o), lit.cost.whole(v, r, o))
    case Cd.Code.push{+f, +as, +d}:
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +base = Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, r), Nat.mul(2n, o)))
      Equal.cong(Nat, Nat, z => Nat.add(base, Nat.add(k, z)),
        Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 6n, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 6n, False{}), By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 6n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 6n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, env, 1n+r, True{}))),
        Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{})), By.Code.cost(d, r, o, env, 1n+r, True{}))),
        blk.bytes.eq(By.Caps.cost(xs, r, o), f, d, fe, 2n, 6n, r, o, env, 1n+r, True{}, bytes.cost.whole(f, 1n, 2n, fe, 6n, False{}), bytes.cost.whole(f, 2n, 3n, fe, 6n, False{}), bytes.cost.whole(f, 5n, 5n, fe, 6n, False{}), bytes.cost.whole(d, r, o, env, 1n+r, True{})))
    case Cd.Code.clo{+q, +f, +as, +d}:
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +n = By.Caps.count(xs)
      blk.bytes.eq(By.Hold.cost(n, r, o, xs), f, d, fe, By.Fun.words(q), 2n, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late), bytes.cost.whole(f, 1n, 2n, fe, 2n, False{}), bytes.cost.whole(f, 2n, 3n, fe, 2n, False{}), bytes.cost.whole(f, 5n, 5n, fe, 2n, False{}), bytes.cost.whole(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))
    case Cd.Code.exp{+f, +as, +d}:
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, Nil{})
      +n = By.Caps.count(xs)
      blk.bytes.eq(By.Hold.cost(n, r, o, xs), f, d, fe, 2n, 2n, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late), bytes.cost.whole(f, 1n, 2n, fe, 2n, False{}), bytes.cost.whole(f, 2n, 3n, fe, 2n, False{}), bytes.cost.whole(f, 5n, 5n, fe, 2n, False{}), bytes.cost.whole(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))
    case Cd.Code.pap{_, _, +a, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(By.Atom.price(a, env, r), z)), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}), bytes.cost.whole(d, r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}))
    case Cd.Code.tup{_, +a, +b, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(By.Atom.price(a, env, r), Nat.add(By.Atom.price(b, env, r), z))), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}), bytes.cost.whole(d, r, o, By.Env.with(env, [By.Know.loc(r)]), k, True{}))
    case Cd.Code.con{+a, +b, +d}:
      +env2 = By.Env.with(env, [By.Know.list{By.Atom.know(a, env), By.Atom.know(b, env)}])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(6n, Nat.mul(2n, r)), Nat.add(By.Late(late, r, o), Nat.add(By.Atom.price(a, env, r), Nat.add(By.Atom.price(b, env, r), z)))), By.Code.cost(Cd.Code.whole(d), r, o, env2, k, False{}), By.Code.cost(d, r, o, env2, k, False{}), bytes.cost.whole(d, r, o, env2, k, False{}))
    case Cd.Code.open{+a, +d}:
      open.cost.cong(By.Atom.know(a, env), r, o, late, x => y => l => By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [x, y]), k, l), x => y => l => By.Code.cost(d, r, o, By.Env.with(env, [x, y]), k, l), +x => +y => +l => bytes.cost.whole(d, r, o, By.Env.with(env, [x, y]), k, l))
    case Cd.Code.split{_, +a, +d}:
      +env2 = By.Env.with(env, [By.Know.load(r), By.Know.load(r)])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), z)), By.Code.cost(Cd.Code.whole(d), r, o, env2, k, False{}), By.Code.cost(d, r, o, env2, k, False{}), bytes.cost.whole(d, r, o, env2, k, False{}))
    case Cd.Code.unpair{+a, +d}:
      +env2 = By.Env.with(env, [By.Know.loc(r), By.Know.load(r), By.Know.load(r)])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), z)), By.Code.cost(Cd.Code.whole(d), r, o, env2, k, False{}), By.Code.cost(d, r, o, env2, k, False{}), bytes.cost.whole(d, r, o, env2, k, False{}))
    case Cd.Code.data{+a, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(13n, Nat.add(By.Late(late, r, o), Nat.add(By.Atom.price(a, env, r), z))), By.Code.cost(Cd.Code.whole(d), r, o, env, k, late), By.Code.cost(d, r, o, env, k, late), bytes.cost.whole(d, r, o, env, k, late))
    case Cd.Code.rfl{+a, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(14n, Nat.add(By.Late(late, r, o), Nat.add(By.Atom.price(a, env, r), z))), By.Code.cost(Cd.Code.whole(d), r, o, env, k, late), By.Code.cost(d, r, o, env, k, late), bytes.cost.whole(d, r, o, env, k, late))
    case Cd.Code.mat{+a, _, +h, +m}:
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(h), r, o, env, k, late), By.Code.cost(h, r, o, env, k, late), bytes.cost.whole(h, r, o, env, k, late)) : {By.Mat.cost(By.Atom.know(a, env), r, o, late, _, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late)) == By.Mat.cost(By.Atom.know(a, env), r, o, late, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      Equal.cong(Nat, Nat, z => By.Mat.cost(By.Atom.know(a, env), r, o, late, By.Code.cost(h, r, o, env, k, late), z), By.Code.cost(Cd.Code.whole(m), r, o, env, k, late), By.Code.cost(m, r, o, env, k, late), bytes.cost.whole(m, r, o, env, k, late))
    case Cd.Code.more{+a, +h, +m}:
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(h), r, o, env, k, late), By.Code.cost(h, r, o, env, k, late), bytes.cost.whole(h, r, o, env, k, late)) : {By.More.cost(By.Atom.know(a, env), r, _, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late)) == By.More.cost(By.Atom.know(a, env), r, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      Equal.cong(Nat, Nat, z => By.More.cost(By.Atom.know(a, env), r, By.Code.cost(h, r, o, env, k, late), z), By.Code.cost(Cd.Code.whole(m), r, o, env, k, late), By.Code.cost(m, r, o, env, k, late), bytes.cost.whole(m, r, o, env, k, late))
    case Cd.Code.case{+a, +j, +n, +h, +m}:
      +env2 = By.Env.with(env, By.Loads.know(n, r))
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), n, r), By.Tree.cost(Sl.Tree.named(j))), z))),
        Nat.add(By.Code.cost(Cd.Code.whole(h), r, o, env2, k, False{}), By.Code.cost(Cd.Code.whole(m), r, o, env, k, False{})),
        Nat.add(By.Code.cost(h, r, o, env2, k, False{}), By.Code.cost(m, r, o, env, k, False{})),
        add2.eq(By.Code.cost(Cd.Code.whole(h), r, o, env2, k, False{}), By.Code.cost(h, r, o, env2, k, False{}), By.Code.cost(Cd.Code.whole(m), r, o, env, k, False{}), By.Code.cost(m, r, o, env, k, False{}), bytes.cost.whole(h, r, o, env2, k, False{}), bytes.cost.whole(m, r, o, env, k, False{})))
    case Cd.Code.cut{+as, +d}: bytes.cost.whole(d, r, o, By.Atoms.know(as, env), k, late)

def main.cost.whole(+c: Cd.Code, +x: By.Know, +nw: Nat) -> {By.Main.cost(Cd.Code.whole(c), x, nw) == By.Main.cost(c, x, nw) : Nat}:
  +env = {[x] : List<&2, By.Know>}
  block.bytes.eq(c, env, nw, 2n, bytes.cost.whole(c, 1n, 2n, env, 2n, False{}), bytes.cost.whole(c, 2n, 3n, env, 2n, False{}), bytes.cost.whole(c, 5n, 5n, env, 2n, False{}))

def slim.k0(+u: Unit, +k: Cv.Code.K0, h0: By.Slim(Cv.Code.K0.code(k))) -> By.Slim(Cd.Code.whole(Cv.Code.K0.code(k))):
  k0.nonlit(k, u => By.Slim(Cv.Code.K0.code(u)) -> By.Slim(Cd.Code.whole(Cv.Code.K0.code(u))),
    +_ => _ => {==},
    +u => e => h => (%Equal.sym(Cd.Code, Cd.Code.whole(Cv.Code.K0.code(u)), Cv.Code.K0.code(u), e) : By.Slim(_); h))(h0)

def slim.k1(+u: Unit, +k: Cv.Code.K1, +d: Cd.Code, ih: By.Slim(d) -> By.Slim(Cd.Code.whole(d)), h0: By.Slim(Cv.Code.K1.code(k, d))) -> By.Slim(Cd.Code.whole(Cv.Code.K1.code(k, d))):
  match k:
    case Cv.CK1.tup{_, _, _}: (%Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : By.Ok(_); h0)
    case Cv.CK1.pap{_, _, _}: (%Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : By.Ok(_); h0)
    case Cv.CK1.con{_, _}: ih(h0)
    case Cv.CK1.open{_}: ih(h0)
    case Cv.CK1.split{_, _}: ih(h0)
    case Cv.CK1.unpair{_}: ih(h0)
    case Cv.CK1.data{_}: ih(h0)
    case Cv.CK1.rfl{_}: ih(h0)
    case Cv.CK1.cut{_}: ih(h0)

def slim.k2(+u: Unit, +k: Cv.Code.K2, +a: Cd.Code, +b: Cd.Code, iha: By.Slim(a) -> By.Slim(Cd.Code.whole(a)), ihb: By.Slim(b) -> By.Slim(Cd.Code.whole(b)), h0: By.Slim(Cv.Code.K2.code(k, a, b))) -> By.Slim(Cd.Code.whole(Cv.Code.K2.code(k, a, b))):
  match k:
    case Cv.CK2.case{_, _, +n}: Cv.p3_map(By.Ok(Nat.is_lt(n, Nu.n16())), By.Slim(a), By.Slim(b), By.Ok(Nat.is_lt(n, Nu.n16())), By.Slim(Cd.Code.whole(a)), By.Slim(Cd.Code.whole(b)), z => z, iha, ihb, h0)
    case Cv.CK2.mat{_, _}: Cv.p2_map(By.Slim(a), By.Slim(b), By.Slim(Cd.Code.whole(a)), By.Slim(Cd.Code.whole(b)), iha, ihb, h0)
    case Cv.CK2.more{_}: Cv.p2_map(By.Slim(a), By.Slim(b), By.Slim(Cd.Code.whole(a)), By.Slim(Cd.Code.whole(b)), iha, ihb, h0)

def slim.blk(+u: Unit, +k: Cv.Code.Blk, +fn: Cd.Code, +d: Cd.Code, ihf: By.Slim(fn) -> By.Slim(Cd.Code.whole(fn)), ihd: By.Slim(d) -> By.Slim(Cd.Code.whole(d)), h0: By.Slim(Cv.Code.Blk.code(k, fn, d))) -> By.Slim(Cd.Code.whole(Cv.Code.Blk.code(k, fn, d))):
  match k:
    case Cv.CBlk.push{_}:
      ((a, b), (e, g)) = h0
      ((a, (%Equal.sym(Nat, By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), saves.whole(d)) : By.Ok(Nat.is_lt(_, 4n)); b)), (ihf(e), ihd(g)))
    case Cv.CBlk.clo{_, _}:
      ((a, b), e) = h0
      ((a, (%Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : By.Ok(_); b)), ihf(e))
    case Cv.CBlk.exp{_}:
      ((a, b), e) = h0
      ((a, (%Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : By.Ok(_); b)), ihf(e))

def slim.whole(c: Cd.Code, h: By.Slim(c)) -> By.Slim(Cd.Code.whole(c)):
  Cv.code.shape_ind(~Unit, ~(_ => u => By.Slim(u) -> By.Slim(Cd.Code.whole(u))),
    ~slim.k0, ~slim.k1, ~slim.k2, ~slim.blk, c, Unit{})(h)
