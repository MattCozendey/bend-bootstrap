# flat: the plain blocks of whole code (Cd.Def.whole)
# ====================================================
#
# Cd.Code.whole changes only the pair quantity Q2 to Q1. None of the static invariants of
# Flat (Calm, Cost, Under, Code.only, Code.funs, Bytes.cost, Saves, Slim) inspects that
# quantity, so every plain-block law lifts directly to whole code.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ../impl.bend as Fa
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
import ./bytes_spec.bend as Bs
import ./slim.bend as Sm
import ./bare_once.bend as Bo
import ./few_names.bend as Fn
import ./few_select.bend as Fs2
import ./few_flat.bend as Ff
import ./few_code.bend as Fc2
import ./few_defs.bend as Fd
import ./few_naive.bend as Fr
import ./few_terms.bend as Ft
import ./few_sums.bend as Fm
import ./few.bend as Fe
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_term.bend as Te
import ./weight_def.bend as Wd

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

def takes.whole(c: Cd.Code) -> {C.Code.takes(Cd.Code.whole(c)) == C.Code.takes(c) : Bool}:
  match c:
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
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
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}

def front.whole(c: Cd.Code) -> {C.Code.is_front(Cd.Code.whole(c)) == C.Code.is_front(c) : Bool}:
  match c:
    case Cd.Code.open{+a, +d}:
      Equal.cong(Bool, Bool, b => C.Atom.is_loc(a, 1n) && b, C.Code.takes(Cd.Code.whole(d)), C.Code.takes(d), takes.whole(d))
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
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
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}

def bool.t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def bool.ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : bool.t(_); Unit{} : Empty))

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

def cost.open.cut(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, c}}}}}, near) : Nat}:
  match c:
    case Cd.Code.cut{Con{+u0, Con{+a9, Con{+u2, Nil{}}}}, +d}:
      cost.open.cut.twin(near, a1, qd, a3, c1, c2, c3, c4, a5, c5, u0, a9, u2, d, ih(d, True{}, le.drop(Code.depth(d), p, hd)))
    case Cd.Code.cut{Nil{}, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, le.drop(Code.depth(d), p, hd)))
    case Cd.Code.cut{Con{_, Nil{}}, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, le.drop(Code.depth(d), p, hd)))
    case Cd.Code.cut{Con{_, Con{_, Nil{}}}, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, le.drop(Code.depth(d), p, hd)))
    case Cd.Code.cut{Con{_, Con{_, Con{_, Con{_, _}}}}, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), ih(d, False{}, le.drop(Code.depth(d), p, hd)))
    case Cd.Code.ret{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.ret{x}), False{}), C.Code.cost(Cd.Code.ret{x}, False{}), ih(Cd.Code.ret{x}, False{}, hd))
    case Cd.Code.lit{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.lit{x}), False{}), C.Code.cost(Cd.Code.lit{x}, False{}), ih(Cd.Code.lit{x}, False{}, hd))
    case Cd.Code.eval{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.eval{x}), False{}), C.Code.cost(Cd.Code.eval{x}, False{}), ih(Cd.Code.eval{x}, False{}, hd))
    case Cd.Code.app{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.app{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.app{x0, x1, x2}, False{}), ih(Cd.Code.app{x0, x1, x2}, False{}, hd))
    case Cd.Code.apply{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.apply{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.apply{x0, x1, x2}, False{}), ih(Cd.Code.apply{x0, x1, x2}, False{}, hd))
    case Cd.Code.min{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.min{x0, x1}), False{}), C.Code.cost(Cd.Code.min{x0, x1}, False{}), ih(Cd.Code.min{x0, x1}, False{}, hd))
    case Cd.Code.call{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.call{x0, x1}), False{}), C.Code.cost(Cd.Code.call{x0, x1}, False{}), ih(Cd.Code.call{x0, x1}, False{}, hd))
    case Cd.Code.jump{+x0}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.jump{x0}), False{}), C.Code.cost(Cd.Code.jump{x0}, False{}), ih(Cd.Code.jump{x0}, False{}, hd))
    case Cd.Code.push{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.push{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.push{x0, x1, x2}, False{}), ih(Cd.Code.push{x0, x1, x2}, False{}, hd))
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.clo{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.clo{x0, x1, x2, x3}, False{}), ih(Cd.Code.clo{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.exp{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.exp{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.exp{x0, x1, x2}, False{}), ih(Cd.Code.exp{x0, x1, x2}, False{}, hd))
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.tup{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.tup{x0, x1, x2, x3}, False{}), ih(Cd.Code.tup{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.con{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.con{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.con{x0, x1, x2}, False{}), ih(Cd.Code.con{x0, x1, x2}, False{}, hd))
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.pap{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.pap{x0, x1, x2, x3}, False{}), ih(Cd.Code.pap{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.open{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.open{x0, x1}), False{}), C.Code.cost(Cd.Code.open{x0, x1}, False{}), ih(Cd.Code.open{x0, x1}, False{}, hd))
    case Cd.Code.split{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.split{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.split{x0, x1, x2}, False{}), ih(Cd.Code.split{x0, x1, x2}, False{}, hd))
    case Cd.Code.unpair{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.unpair{x0, x1}), False{}), C.Code.cost(Cd.Code.unpair{x0, x1}, False{}), ih(Cd.Code.unpair{x0, x1}, False{}, hd))
    case Cd.Code.data{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.data{x0, x1}), False{}), C.Code.cost(Cd.Code.data{x0, x1}, False{}), ih(Cd.Code.data{x0, x1}, False{}, hd))
    case Cd.Code.rfl{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.rfl{x0, x1}), False{}), C.Code.cost(Cd.Code.rfl{x0, x1}, False{}), ih(Cd.Code.rfl{x0, x1}, False{}, hd))
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.mat{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.mat{x0, x1, x2, x3}, False{}), ih(Cd.Code.mat{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.case{x0, x1, x2, x3, x4}), False{}), C.Code.cost(Cd.Code.case{x0, x1, x2, x3, x4}, False{}), ih(Cd.Code.case{x0, x1, x2, x3, x4}, False{}, hd))
    case Cd.Code.more{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.more{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.more{x0, x1, x2}, False{}), ih(Cd.Code.more{x0, x1, x2}, False{}, hd))
    case Cd.Code.stuck{}:
      {==}

def cost.open.c3(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, c}}}}, near) : Nat}:
  match c:
    case Cd.Code.con{+a5, +c5, +d}:
      cost.open.cut(near, d, a1, qd, a3, c1, c2, c3, c4, a5, c5, p, le.drop(Code.depth(d), p, hd), ih)
    case Cd.Code.ret{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.ret{x}), False{}), C.Code.cost(Cd.Code.ret{x}, False{}), ih(Cd.Code.ret{x}, False{}, hd))
    case Cd.Code.lit{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.lit{x}), False{}), C.Code.cost(Cd.Code.lit{x}, False{}), ih(Cd.Code.lit{x}, False{}, hd))
    case Cd.Code.eval{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.eval{x}), False{}), C.Code.cost(Cd.Code.eval{x}, False{}), ih(Cd.Code.eval{x}, False{}, hd))
    case Cd.Code.app{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.app{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.app{x0, x1, x2}, False{}), ih(Cd.Code.app{x0, x1, x2}, False{}, hd))
    case Cd.Code.apply{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.apply{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.apply{x0, x1, x2}, False{}), ih(Cd.Code.apply{x0, x1, x2}, False{}, hd))
    case Cd.Code.min{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.min{x0, x1}), False{}), C.Code.cost(Cd.Code.min{x0, x1}, False{}), ih(Cd.Code.min{x0, x1}, False{}, hd))
    case Cd.Code.call{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.call{x0, x1}), False{}), C.Code.cost(Cd.Code.call{x0, x1}, False{}), ih(Cd.Code.call{x0, x1}, False{}, hd))
    case Cd.Code.jump{+x0}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.jump{x0}), False{}), C.Code.cost(Cd.Code.jump{x0}, False{}), ih(Cd.Code.jump{x0}, False{}, hd))
    case Cd.Code.push{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.push{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.push{x0, x1, x2}, False{}), ih(Cd.Code.push{x0, x1, x2}, False{}, hd))
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.clo{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.clo{x0, x1, x2, x3}, False{}), ih(Cd.Code.clo{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.exp{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.exp{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.exp{x0, x1, x2}, False{}), ih(Cd.Code.exp{x0, x1, x2}, False{}, hd))
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.tup{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.tup{x0, x1, x2, x3}, False{}), ih(Cd.Code.tup{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.pap{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.pap{x0, x1, x2, x3}, False{}), ih(Cd.Code.pap{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.open{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.open{x0, x1}), False{}), C.Code.cost(Cd.Code.open{x0, x1}, False{}), ih(Cd.Code.open{x0, x1}, False{}, hd))
    case Cd.Code.split{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.split{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.split{x0, x1, x2}, False{}), ih(Cd.Code.split{x0, x1, x2}, False{}, hd))
    case Cd.Code.unpair{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.unpair{x0, x1}), False{}), C.Code.cost(Cd.Code.unpair{x0, x1}, False{}), ih(Cd.Code.unpair{x0, x1}, False{}, hd))
    case Cd.Code.data{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.data{x0, x1}), False{}), C.Code.cost(Cd.Code.data{x0, x1}, False{}), ih(Cd.Code.data{x0, x1}, False{}, hd))
    case Cd.Code.rfl{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.rfl{x0, x1}), False{}), C.Code.cost(Cd.Code.rfl{x0, x1}, False{}), ih(Cd.Code.rfl{x0, x1}, False{}, hd))
    case Cd.Code.cut{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.cut{x0, x1}), False{}), C.Code.cost(Cd.Code.cut{x0, x1}, False{}), ih(Cd.Code.cut{x0, x1}, False{}, hd))
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.mat{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.mat{x0, x1, x2, x3}, False{}), ih(Cd.Code.mat{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.case{x0, x1, x2, x3, x4}), False{}), C.Code.cost(Cd.Code.case{x0, x1, x2, x3, x4}, False{}), ih(Cd.Code.case{x0, x1, x2, x3, x4}, False{}, hd))
    case Cd.Code.more{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.more{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.more{x0, x1, x2}, False{}), ih(Cd.Code.more{x0, x1, x2}, False{}, hd))
    case Cd.Code.stuck{}:
      {==}

def cost.open.c2(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}, near) : Nat}:
  match c:
    case Cd.Code.con{+c3, +c4, +d}:
      cost.open.c3(near, d, a1, qd, a3, c1, c2, c3, c4, p, le.drop(Code.depth(d), p, hd), ih)
    case Cd.Code.ret{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.ret{x}), False{}), C.Code.cost(Cd.Code.ret{x}, False{}), ih(Cd.Code.ret{x}, False{}, hd))
    case Cd.Code.lit{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.lit{x}), False{}), C.Code.cost(Cd.Code.lit{x}, False{}), ih(Cd.Code.lit{x}, False{}, hd))
    case Cd.Code.eval{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.eval{x}), False{}), C.Code.cost(Cd.Code.eval{x}, False{}), ih(Cd.Code.eval{x}, False{}, hd))
    case Cd.Code.app{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.app{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.app{x0, x1, x2}, False{}), ih(Cd.Code.app{x0, x1, x2}, False{}, hd))
    case Cd.Code.apply{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.apply{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.apply{x0, x1, x2}, False{}), ih(Cd.Code.apply{x0, x1, x2}, False{}, hd))
    case Cd.Code.min{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.min{x0, x1}), False{}), C.Code.cost(Cd.Code.min{x0, x1}, False{}), ih(Cd.Code.min{x0, x1}, False{}, hd))
    case Cd.Code.call{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.call{x0, x1}), False{}), C.Code.cost(Cd.Code.call{x0, x1}, False{}), ih(Cd.Code.call{x0, x1}, False{}, hd))
    case Cd.Code.jump{+x0}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.jump{x0}), False{}), C.Code.cost(Cd.Code.jump{x0}, False{}), ih(Cd.Code.jump{x0}, False{}, hd))
    case Cd.Code.push{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.push{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.push{x0, x1, x2}, False{}), ih(Cd.Code.push{x0, x1, x2}, False{}, hd))
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.clo{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.clo{x0, x1, x2, x3}, False{}), ih(Cd.Code.clo{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.exp{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.exp{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.exp{x0, x1, x2}, False{}), ih(Cd.Code.exp{x0, x1, x2}, False{}, hd))
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.tup{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.tup{x0, x1, x2, x3}, False{}), ih(Cd.Code.tup{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.pap{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.pap{x0, x1, x2, x3}, False{}), ih(Cd.Code.pap{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.open{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.open{x0, x1}), False{}), C.Code.cost(Cd.Code.open{x0, x1}, False{}), ih(Cd.Code.open{x0, x1}, False{}, hd))
    case Cd.Code.split{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.split{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.split{x0, x1, x2}, False{}), ih(Cd.Code.split{x0, x1, x2}, False{}, hd))
    case Cd.Code.unpair{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.unpair{x0, x1}), False{}), C.Code.cost(Cd.Code.unpair{x0, x1}, False{}), ih(Cd.Code.unpair{x0, x1}, False{}, hd))
    case Cd.Code.data{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.data{x0, x1}), False{}), C.Code.cost(Cd.Code.data{x0, x1}, False{}), ih(Cd.Code.data{x0, x1}, False{}, hd))
    case Cd.Code.rfl{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.rfl{x0, x1}), False{}), C.Code.cost(Cd.Code.rfl{x0, x1}, False{}), ih(Cd.Code.rfl{x0, x1}, False{}, hd))
    case Cd.Code.cut{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.cut{x0, x1}), False{}), C.Code.cost(Cd.Code.cut{x0, x1}, False{}), ih(Cd.Code.cut{x0, x1}, False{}, hd))
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.mat{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.mat{x0, x1, x2, x3}, False{}), ih(Cd.Code.mat{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.case{x0, x1, x2, x3, x4}), False{}), C.Code.cost(Cd.Code.case{x0, x1, x2, x3, x4}, False{}), ih(Cd.Code.case{x0, x1, x2, x3, x4}, False{}, hd))
    case Cd.Code.more{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, 2n+z), C.Code.cost(Cd.Code.whole(Cd.Code.more{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.more{x0, x1, x2}, False{}), ih(Cd.Code.more{x0, x1, x2}, False{}, hd))
    case Cd.Code.stuck{}:
      {==}

def cost.open.c1(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}, near) : Nat}:
  match c:
    case Cd.Code.con{+c1, +c2, +d}:
      cost.open.c2(near, d, a1, qd, a3, c1, c2, p, le.drop(Code.depth(d), p, hd), ih)
    case Cd.Code.ret{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.ret{x}), False{}), C.Code.cost(Cd.Code.ret{x}, False{}), ih(Cd.Code.ret{x}, False{}, hd))
    case Cd.Code.lit{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.lit{x}), False{}), C.Code.cost(Cd.Code.lit{x}, False{}), ih(Cd.Code.lit{x}, False{}, hd))
    case Cd.Code.eval{+x}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.eval{x}), False{}), C.Code.cost(Cd.Code.eval{x}, False{}), ih(Cd.Code.eval{x}, False{}, hd))
    case Cd.Code.app{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.app{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.app{x0, x1, x2}, False{}), ih(Cd.Code.app{x0, x1, x2}, False{}, hd))
    case Cd.Code.apply{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.apply{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.apply{x0, x1, x2}, False{}), ih(Cd.Code.apply{x0, x1, x2}, False{}, hd))
    case Cd.Code.min{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.min{x0, x1}), False{}), C.Code.cost(Cd.Code.min{x0, x1}, False{}), ih(Cd.Code.min{x0, x1}, False{}, hd))
    case Cd.Code.call{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.call{x0, x1}), False{}), C.Code.cost(Cd.Code.call{x0, x1}, False{}), ih(Cd.Code.call{x0, x1}, False{}, hd))
    case Cd.Code.jump{+x0}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.jump{x0}), False{}), C.Code.cost(Cd.Code.jump{x0}, False{}), ih(Cd.Code.jump{x0}, False{}, hd))
    case Cd.Code.push{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.push{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.push{x0, x1, x2}, False{}), ih(Cd.Code.push{x0, x1, x2}, False{}, hd))
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.clo{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.clo{x0, x1, x2, x3}, False{}), ih(Cd.Code.clo{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.exp{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.exp{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.exp{x0, x1, x2}, False{}), ih(Cd.Code.exp{x0, x1, x2}, False{}, hd))
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.tup{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.tup{x0, x1, x2, x3}, False{}), ih(Cd.Code.tup{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.pap{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.pap{x0, x1, x2, x3}, False{}), ih(Cd.Code.pap{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.open{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.open{x0, x1}), False{}), C.Code.cost(Cd.Code.open{x0, x1}, False{}), ih(Cd.Code.open{x0, x1}, False{}, hd))
    case Cd.Code.split{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.split{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.split{x0, x1, x2}, False{}), ih(Cd.Code.split{x0, x1, x2}, False{}, hd))
    case Cd.Code.unpair{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.unpair{x0, x1}), False{}), C.Code.cost(Cd.Code.unpair{x0, x1}, False{}), ih(Cd.Code.unpair{x0, x1}, False{}, hd))
    case Cd.Code.data{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.data{x0, x1}), False{}), C.Code.cost(Cd.Code.data{x0, x1}, False{}), ih(Cd.Code.data{x0, x1}, False{}, hd))
    case Cd.Code.rfl{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.rfl{x0, x1}), False{}), C.Code.cost(Cd.Code.rfl{x0, x1}, False{}), ih(Cd.Code.rfl{x0, x1}, False{}, hd))
    case Cd.Code.cut{+x0, +x1}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.cut{x0, x1}), False{}), C.Code.cost(Cd.Code.cut{x0, x1}, False{}), ih(Cd.Code.cut{x0, x1}, False{}, hd))
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.mat{x0, x1, x2, x3}), False{}), C.Code.cost(Cd.Code.mat{x0, x1, x2, x3}, False{}), ih(Cd.Code.mat{x0, x1, x2, x3}, False{}, hd))
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.case{x0, x1, x2, x3, x4}), False{}), C.Code.cost(Cd.Code.case{x0, x1, x2, x3, x4}, False{}), ih(Cd.Code.case{x0, x1, x2, x3, x4}, False{}, hd))
    case Cd.Code.more{+x0, +x1, +x2}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(Cd.Code.more{x0, x1, x2}), False{}), C.Code.cost(Cd.Code.more{x0, x1, x2}, False{}), ih(Cd.Code.more{x0, x1, x2}, False{}, hd))
    case Cd.Code.stuck{}:
      {==}

def cost.open.true(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +p: Nat,
  hd: {Nat.is_le(Code.depth(c), p) == True{} : Bool},
  ih: @+d: Cd.Code -> @+n: Bool -> {Nat.is_le(Code.depth(d), p) == True{} : Bool} -> {C.Code.cost(Cd.Code.whole(d), n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, c}), near) == C.Code.cost(Cd.Code.open{a1, c}, near) : Nat}:
  match c:
    case Cd.Code.split{+qd, +a3, +d}:
      cost.open.c1(near, d, a1, qd, a3, p, le.drop(Code.depth(d), p, hd), ih)
    case Cd.Code.ret{+x}:
      ih(Cd.Code.ret{x}, False{}, hd)
    case Cd.Code.lit{+x}:
      ih(Cd.Code.lit{x}, False{}, hd)
    case Cd.Code.eval{+x}:
      ih(Cd.Code.eval{x}, False{}, hd)
    case Cd.Code.app{+x0, +x1, +x2}:
      ih(Cd.Code.app{x0, x1, x2}, False{}, hd)
    case Cd.Code.apply{+x0, +x1, +x2}:
      ih(Cd.Code.apply{x0, x1, x2}, False{}, hd)
    case Cd.Code.min{+x0, +x1}:
      ih(Cd.Code.min{x0, x1}, False{}, hd)
    case Cd.Code.call{+x0, +x1}:
      ih(Cd.Code.call{x0, x1}, False{}, hd)
    case Cd.Code.jump{+x0}:
      ih(Cd.Code.jump{x0}, False{}, hd)
    case Cd.Code.push{+x0, +x1, +x2}:
      ih(Cd.Code.push{x0, x1, x2}, False{}, hd)
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      ih(Cd.Code.clo{x0, x1, x2, x3}, False{}, hd)
    case Cd.Code.exp{+x0, +x1, +x2}:
      ih(Cd.Code.exp{x0, x1, x2}, False{}, hd)
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      ih(Cd.Code.tup{x0, x1, x2, x3}, False{}, hd)
    case Cd.Code.con{+x0, +x1, +x2}:
      ih(Cd.Code.con{x0, x1, x2}, False{}, hd)
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      ih(Cd.Code.pap{x0, x1, x2, x3}, False{}, hd)
    case Cd.Code.open{+x0, +x1}:
      ih(Cd.Code.open{x0, x1}, False{}, hd)
    case Cd.Code.unpair{+x0, +x1}:
      ih(Cd.Code.unpair{x0, x1}, False{}, hd)
    case Cd.Code.data{+x0, +x1}:
      ih(Cd.Code.data{x0, x1}, False{}, hd)
    case Cd.Code.rfl{+x0, +x1}:
      ih(Cd.Code.rfl{x0, x1}, False{}, hd)
    case Cd.Code.cut{+x0, +x1}:
      ih(Cd.Code.cut{x0, x1}, False{}, hd)
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      ih(Cd.Code.mat{x0, x1, x2, x3}, False{}, hd)
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      ih(Cd.Code.case{x0, x1, x2, x3, x4}, False{}, hd)
    case Cd.Code.more{+x0, +x1, +x2}:
      ih(Cd.Code.more{x0, x1, x2}, False{}, hd)
    case Cd.Code.stuck{}:
      {==}

def cost.whole.go(fuel: Nat, c: Cd.Code, +near: Bool, hd: {Nat.is_le(Code.depth(c), fuel) == True{} : Bool}) ->
  {C.Code.cost(Cd.Code.whole(c), near) == C.Code.cost(c, near) : Nat}:
  match fuel c:
    case 0n Cd.Code.lit{+v}:
      Equal.cong(Nat, Nat, z => Nat.double(z), C.Val.pairs(Cd.Val.whole(v)), C.Val.pairs(v), pairs.whole(v))
    case 0n Cd.Code.call{_, _}:
      {==}
    case 0n Cd.Code.ret{_}:
      {==}
    case 0n Cd.Code.eval{_}:
      {==}
    case 0n Cd.Code.app{_, _, _}:
      {==}
    case 0n Cd.Code.apply{_, _, _}:
      {==}
    case 0n Cd.Code.min{_, _}:
      {==}
    case 0n Cd.Code.jump{_}:
      {==}
    case 0n Cd.Code.stuck{}:
      {==}
    case 0n Cd.Code.open{+a1, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, d}), near) == C.Code.cost(Cd.Code.open{a1, d}, near) : Nat}, hd)
    case 0n Cd.Code.push{+f, +as, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.push{f, as, d}), near) == C.Code.cost(Cd.Code.push{f, as, d}, near) : Nat}, hd)
    case 0n Cd.Code.clo{+q, +f, +as, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.clo{q, f, as, d}), near) == C.Code.cost(Cd.Code.clo{q, f, as, d}, near) : Nat}, hd)
    case 0n Cd.Code.exp{+f, +as, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.exp{f, as, d}), near) == C.Code.cost(Cd.Code.exp{f, as, d}, near) : Nat}, hd)
    case 0n Cd.Code.tup{+q, +a, +b, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.tup{q, a, b, d}), near) == C.Code.cost(Cd.Code.tup{q, a, b, d}, near) : Nat}, hd)
    case 0n Cd.Code.con{+a, +b, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.con{a, b, d}), near) == C.Code.cost(Cd.Code.con{a, b, d}, near) : Nat}, hd)
    case 0n Cd.Code.pap{+k, +n, +a, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.pap{k, n, a, d}), near) == C.Code.cost(Cd.Code.pap{k, n, a, d}, near) : Nat}, hd)
    case 0n Cd.Code.split{+q, +a, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.split{q, a, d}), near) == C.Code.cost(Cd.Code.split{q, a, d}, near) : Nat}, hd)
    case 0n Cd.Code.unpair{+a, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.unpair{a, d}), near) == C.Code.cost(Cd.Code.unpair{a, d}, near) : Nat}, hd)
    case 0n Cd.Code.data{+a, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.data{a, d}), near) == C.Code.cost(Cd.Code.data{a, d}, near) : Nat}, hd)
    case 0n Cd.Code.rfl{+a, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.rfl{a, d}), near) == C.Code.cost(Cd.Code.rfl{a, d}, near) : Nat}, hd)
    case 0n Cd.Code.cut{+as, +d}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.cut{as, d}), near) == C.Code.cost(Cd.Code.cut{as, d}, near) : Nat}, hd)
    case 0n Cd.Code.mat{+a, +k, +h, +m}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.mat{a, k, h, m}), near) == C.Code.cost(Cd.Code.mat{a, k, h, m}, near) : Nat}, hd)
    case 0n Cd.Code.more{+a, +h, +m}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.more{a, h, m}), near) == C.Code.cost(Cd.Code.more{a, h, m}, near) : Nat}, hd)
    case 0n Cd.Code.case{+a, +k, +r, +h, +m}:
      bool.ff({C.Code.cost(Cd.Code.whole(Cd.Code.case{a, k, r, h, m}), near) == C.Code.cost(Cd.Code.case{a, k, r, h, m}, near) : Nat}, hd)
    case 1n+(+p) Cd.Code.open{+a1, +d}:
      cost.open.true(near, d, a1, p, hd, +x => +n => hx => cost.whole.go(p, x, n, hx))
    case 1n+_ Cd.Code.lit{+v}:
      Equal.cong(Nat, Nat, z => Nat.double(z), C.Val.pairs(Cd.Val.whole(v)), C.Val.pairs(v), pairs.whole(v))
    case 1n+_ Cd.Code.call{_, _}:
      {==}
    case 1n+(+p) Cd.Code.push{_, +as, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(2n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.clo{_, _, +as, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(1n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.exp{_, +as, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(1n+List.length(&2, Cd.Atom, as), z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.tup{_, _, _, +d}:
      Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.con{_, _, +d}:
      Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.pap{_, _, _, +d}:
      Equal.cong(Nat, Nat, z => 2n+z, C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.split{_, _, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.unpair{_, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(32n, z), C.Code.cost(Cd.Code.whole(d), False{}), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.data{_, +d}:
      cost.whole.go(p, d, False{}, hd)
    case 1n+(+p) Cd.Code.rfl{_, +d}:
      cost.whole.go(p, d, False{}, hd)
    case 1n+(+p) Cd.Code.mat{_, _, +h, +m}:
      +hd1 = hd
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(h), False{}), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, le.max.l(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(_, C.Code.cost(Cd.Code.whole(m), False{})) == Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{})) : Nat}
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(m), False{}), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, le.max.r(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(C.Code.cost(h, False{}), _) == Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{})) : Nat}
      {==}
    case 1n+(+p) Cd.Code.more{_, +h, +m}:
      +hd1 = hd
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(h), False{}), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, le.max.l(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(_, C.Code.cost(Cd.Code.whole(m), False{})) == Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{})) : Nat}
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(m), False{}), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, le.max.r(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(C.Code.cost(h, False{}), _) == Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{})) : Nat}
      {==}
    case 1n+(+p) Cd.Code.case{_, +k, +r, +h, +m}:
      +hd1 = hd
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(h), False{}), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, le.max.l(Code.depth(h), Code.depth(m), p, hd1))) :
        {Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), _), C.Code.cost(Cd.Code.whole(m), False{}))) == Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), C.Code.cost(h, False{})), C.Code.cost(m, False{}))) : Nat}
      %Equal.sym(Nat, C.Code.cost(Cd.Code.whole(m), False{}), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, le.max.r(Code.depth(h), Code.depth(m), p, hd1))) :
        {Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), C.Code.cost(h, False{})), _)) == Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), C.Code.cost(h, False{})), C.Code.cost(m, False{}))) : Nat}
      {==}
    case 1n+(+p) Cd.Code.cut{Con{_, Con{_, Con{_, Nil{}}}}, +d}:
      cost.whole.go(p, d, True{}, hd)
    case 1n+(+p) Cd.Code.cut{Nil{}, +d}:
      cost.whole.go(p, d, False{}, hd)
    case 1n+(+p) Cd.Code.cut{Con{_, Nil{}}, +d}:
      cost.whole.go(p, d, False{}, hd)
    case 1n+(+p) Cd.Code.cut{Con{_, Con{_, Nil{}}}, +d}:
      cost.whole.go(p, d, False{}, hd)
    case 1n+(+p) Cd.Code.cut{Con{_, Con{_, Con{_, Con{_, _}}}}, +d}:
      cost.whole.go(p, d, False{}, hd)
    case 1n+_ Cd.Code.ret{_}:
      {==}
    case 1n+_ Cd.Code.eval{_}:
      {==}
    case 1n+_ Cd.Code.app{_, _, _}:
      {==}
    case 1n+_ Cd.Code.apply{_, _, _}:
      {==}
    case 1n+_ Cd.Code.min{_, _}:
      {==}
    case 1n+_ Cd.Code.jump{_}:
      {==}
    case 1n+_ Cd.Code.stuck{}:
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
      ands.map(as, xs, K.P2(Ff.Code.only(f, xs), Ff.Code.only(d, xs)), K.P2(Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs)), h, +p => (code.only.whole(f, xs, K.p2.fst(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p)), code.only.whole(d, xs, K.p2.snd(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p))))
    case Cd.Code.clo{_, +f, +as, +d}:
      ands.map(as, xs, K.P2(Ff.Code.only(f, xs), Ff.Code.only(d, xs)), K.P2(Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs)), h, +p => (code.only.whole(f, xs, K.p2.fst(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p)), code.only.whole(d, xs, K.p2.snd(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p))))
    case Cd.Code.exp{+f, +as, +d}:
      ands.map(as, xs, K.P2(Ff.Code.only(f, xs), Ff.Code.only(d, xs)), K.P2(Ff.Code.only(Cd.Code.whole(f), xs), Ff.Code.only(Cd.Code.whole(d), xs)), h, +p => (code.only.whole(f, xs, K.p2.fst(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p)), code.only.whole(d, xs, K.p2.snd(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p))))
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
        +p => (K.p2.fst(Fn.In(xs, k), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), p),
          (code.only.whole(x, xs, K.p2.fst(Ff.Code.only(x, xs), Ff.Code.only(y, xs), K.p2.snd(Fn.In(xs, k), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), p))),
           code.only.whole(y, xs, K.p2.snd(Ff.Code.only(x, xs), Ff.Code.only(y, xs), K.p2.snd(Fn.In(xs, k), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), p))))))
    case Cd.Code.case{+a, +k, _, +x, +y}:
      and.map(a, xs, K.P2(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)))),
        K.P2(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs)))), h,
        +p => (K.p2.fst(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs))), p),
          (K.p2.fst(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), K.p2.snd(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs))), p)),
            (code.only.whole(x, xs, K.p2.fst(Ff.Code.only(x, xs), Ff.Code.only(y, xs), K.p2.snd(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), K.p2.snd(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs))), p)))),
             code.only.whole(y, xs, K.p2.snd(Ff.Code.only(x, xs), Ff.Code.only(y, xs), K.p2.snd(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), K.p2.snd(Fn.In(xs, k), K.P2(Fs2.Arm.only(k, xs), K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs))), p))))))))
    case Cd.Code.more{+a, +x, +y}:
      and.map(a, xs, K.P2(Ff.Code.only(x, xs), Ff.Code.only(y, xs)), K.P2(Ff.Code.only(Cd.Code.whole(x), xs), Ff.Code.only(Cd.Code.whole(y), xs)), h,
        +p => (code.only.whole(x, xs, K.p2.fst(Ff.Code.only(x, xs), Ff.Code.only(y, xs), p)), code.only.whole(y, xs, K.p2.snd(Ff.Code.only(x, xs), Ff.Code.only(y, xs), p))))
    case Cd.Code.stuck{}:
      Unit{}

def code.funs.whole(c: Cd.Code) -> {Ff.Code.funs(Cd.Code.whole(c)) == Ff.Code.funs(c) : Nat}:
  match c:
    case Cd.Code.push{+f, _, +d}:
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(f), code.funs.whole(f)) : {1n+Nat.add(_, Ff.Code.funs(Cd.Code.whole(d))) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(d)), Ff.Code.funs(d), code.funs.whole(d)) : {1n+Nat.add(Ff.Code.funs(f), _) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      {==}
    case Cd.Code.clo{_, +f, _, +d}:
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(f), code.funs.whole(f)) : {1n+Nat.add(_, Ff.Code.funs(Cd.Code.whole(d))) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(d)), Ff.Code.funs(d), code.funs.whole(d)) : {1n+Nat.add(Ff.Code.funs(f), _) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      {==}
    case Cd.Code.exp{+f, _, +d}:
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(f)), Ff.Code.funs(f), code.funs.whole(f)) : {1n+Nat.add(_, Ff.Code.funs(Cd.Code.whole(d))) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(d)), Ff.Code.funs(d), code.funs.whole(d)) : {1n+Nat.add(Ff.Code.funs(f), _) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      {==}
    case Cd.Code.tup{_, _, _, +d}:
      code.funs.whole(d)
    case Cd.Code.con{_, _, +d}:
      code.funs.whole(d)
    case Cd.Code.pap{_, _, _, +d}:
      code.funs.whole(d)
    case Cd.Code.open{_, +d}:
      code.funs.whole(d)
    case Cd.Code.split{_, _, +d}:
      code.funs.whole(d)
    case Cd.Code.unpair{_, +d}:
      code.funs.whole(d)
    case Cd.Code.data{_, +d}:
      code.funs.whole(d)
    case Cd.Code.rfl{_, +d}:
      code.funs.whole(d)
    case Cd.Code.cut{_, +d}:
      code.funs.whole(d)
    case Cd.Code.mat{_, _, +x, +y}:
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(x)), Ff.Code.funs(x), code.funs.whole(x)) : {Nat.add(_, Ff.Code.funs(Cd.Code.whole(y))) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(y)), Ff.Code.funs(y), code.funs.whole(y)) : {Nat.add(Ff.Code.funs(x), _) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      {==}
    case Cd.Code.case{_, _, _, +x, +y}:
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(x)), Ff.Code.funs(x), code.funs.whole(x)) : {Nat.add(_, Ff.Code.funs(Cd.Code.whole(y))) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(y)), Ff.Code.funs(y), code.funs.whole(y)) : {Nat.add(Ff.Code.funs(x), _) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      {==}
    case Cd.Code.more{_, +x, +y}:
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(x)), Ff.Code.funs(x), code.funs.whole(x)) : {Nat.add(_, Ff.Code.funs(Cd.Code.whole(y))) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      %Equal.sym(Nat, Ff.Code.funs(Cd.Code.whole(y)), Ff.Code.funs(y), code.funs.whole(y)) : {Nat.add(Ff.Code.funs(x), _) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      {==}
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

def few.fun.whole(-g: Nat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +ds: List<&2, Bool>, +n: Nat, ha: {Nat.is_le(List.length(&2, Bool, ds), 1n+Fm.Arms(v)) == True{} : Bool}, +hn: {Nat.is_le(21n+Fm.Size(v), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Fe.Sides(ns, nt, ds, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v))), n) == True{} : Bool}:
  +d = Nv.Term.is_dead_fun(v)
  +c = Fe.Body(sg, k, v, [Nv.Pend.arg{False{}}])
  +cw = Cd.Code.whole(c)
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], cw} : Cd.Code}
  +f = Ff.Code.funs(c)
  +a = List.length(&2, Bool, ds)
  +l = Fm.Len(Fm.Term.names(v, Nil{}))
  +b = Fe.body(sg, k, v, [Nv.Pend.arg{False{}}])
  +oc = code.only.whole(c, Fe.Names(v), K.p2.fst(Ff.Code.only(c, Fe.Names(v)), {Nat.is_le(1n+Nat.add(f, f), 2n+Ft.Cap(v)) == True{} : Bool}, b))
  +tr = {(%code.funs.whole(c) : Fc2.Few(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), 4n+_); Fd.tree(nt, k, d, w, Fe.Names(v), Fe.names.quans(v), oc)) : Fc2.Few(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), 4n+f)}
  Fe.sum(Fe.Of(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w})), Fe.Of(Fa.Def.value(ds, Cd.Def.fun{k, d, w})), Fe.Of(Fa.Def.tree(nt, Cd.Def.fun{k, d, w})), n, 1n, a, 4n+f, 2n, 2n, 2n+l,
    Fe.obj(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w}), Fe.Quans(), 1n, Fd.call(ns, ds, k, d, w, Fe.Quans(), Fd.quans(ds, Fe.Quans(), ({==}, {==})))),
    Fe.obj(Fa.Def.value(ds, Cd.Def.fun{k, d, w}), Fe.Quans(), a, Fe.value(ds, k, d, w)),
    Fe.obj(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), 4n+f, tr),
    Fe.fun.funs(a, f, Ft.Cap(v), Fm.Arms(v), Fm.Size(v), n, ha, Fr.good.le(c, Fe.Names(v), 2n+Ft.Cap(v), b), Fm.cap(v), hn),
    Fe.fun.labs(l, Fm.Size(v), n, Fm.room(v, Nil{}), hn))

def run.only.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term) ->
  Fc2.Few(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))}), Fe.Names(v), 1n+Ff.Code.funs(Fe.Body(sg, k, v, Nil{}))):
  +c = Fe.Body(sg, k, v, Nil{})
  +f = Ff.Code.funs(c)
  +oc = code.only.whole(c, Fe.Names(v), K.p2.fst(Ff.Code.only(c, Fe.Names(v)), {Nat.is_le(1n+Nat.add(f, f), Ft.Cap(v)) == True{} : Bool}, Fe.body(sg, k, v, Nil{})))
  %code.funs.whole(c) : Fc2.Few(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.whole(c)}}), Fe.Names(v), 1n+_)
  Fd.run(ns, k, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.whole(c)}, Fe.Names(v), oc)

def few.run.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +n: Nat, +hn: {Nat.is_le(21n+Fm.Size(v), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Fe.Sides(ns, nt, Nil{}, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.run{}, sg, k, v))), n) == True{} : Bool}:
  +c = Fe.Body(sg, k, v, Nil{})
  +w = Cd.Code.whole(Wd.Def.run(sg, k, v))
  +f = Ff.Code.funs(c)
  +l = Fm.Len(Fm.Term.names(v, Nil{}))
  +b = Fe.body(sg, k, v, Nil{})
  Fe.sum(Fe.Of(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w})), Fe.Of(Nil{}), Fe.Of(Nil{}), n, 1n+f, 0n, 0n, 2n+l, 0n, 0n,
    Fe.obj(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w}), Fe.Names(v), 1n+f, run.only.whole(sg, ns, k, v)), ({==}, {==}), ({==}, {==}),
    Fe.run.funs(f, Ft.Cap(v), Fm.Arms(v), Fm.Size(v), n, Fr.good.le(c, Fe.Names(v), Ft.Cap(v), b), Fm.cap(v), hn),
    Fe.run.labs(l, Fm.Size(v), n, Fm.room(v, Nil{}), hn))

def few.any(fd: Bool, takes: Bool, a: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +n: Nat, +hn: {Nat.is_le(21n+Fm.Size(v), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Fe.Sides(ns, nt, Fc.Def.args(takes, v), Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v))), n) == True{} : Bool}:
  match fd:
    case False{}:
      Fe.any(takes, a, sg, ns, nt, k, v, n, hn)
    case True{}:
      match takes a:
        case True{} Some{1n+(+m)}:
          few.fun.whole(Nat.min(1n+m, Nv.Sig.limit()), sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, Fm.args(True{}, v), hn)
        case True{} Some{0n}:
          few.fun.whole(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, Fm.args(True{}, v), hn)
        case True{} None{}:
          few.fun.whole(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, Fm.args(True{}, v), hn)
        case False{} _:
          few.run.whole(sg, ns, nt, k, v, n, hn)

# Weight (bytes load)
# -------------------

def lit.cost.whole(v: Cd.Val, +r: Nat, +o: Nat) -> {By.Lit.cost(Cd.Val.whole(v), r, o) == By.Lit.cost(v, r, o) : Nat}:
  match v:
    case Cd.Val.tup{_, +a, +b}:
      +p = Nat.add(53n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o)))
      %Equal.sym(Nat, By.Lit.cost(Cd.Val.whole(a), r, o), By.Lit.cost(a, r, o), lit.cost.whole(a, r, o)) : {Nat.add(p, Nat.add(_, By.Lit.cost(Cd.Val.whole(b), r, o))) == Nat.add(p, Nat.add(By.Lit.cost(a, r, o), By.Lit.cost(b, r, o))) : Nat}
      %Equal.sym(Nat, By.Lit.cost(Cd.Val.whole(b), r, o), By.Lit.cost(b, r, o), lit.cost.whole(b, r, o)) : {Nat.add(p, Nat.add(By.Lit.cost(a, r, o), _)) == Nat.add(p, Nat.add(By.Lit.cost(a, r, o), By.Lit.cost(b, r, o))) : Nat}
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

def block.cost.c3(c: Cd.Code, +a1: Cd.Atom, +a2: Cd.Atom, +a3: Cd.Atom, +a4: Cd.Atom, +as: List<&2, Cd.Atom>, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat) ->
  {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, Cd.Code.cut{as, c}}}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, Cd.Code.cut{as, c}}}, env, nw, k, x, m, y) : Nat}:
  match c:
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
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
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}

def block.cost.c2(c: Cd.Code, +a1: Cd.Atom, +a2: Cd.Atom, +a3: Cd.Atom, +a4: Cd.Atom, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat) ->
  {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, c}}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, Cd.Code.con{a3, a4, c}}, env, nw, k, x, m, y) : Nat}:
  match c:
    case Cd.Code.cut{+as, +d}:
      block.cost.c3(d, a1, a2, a3, a4, as, env, nw, k, x, m, y)
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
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
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}

def block.cost.c1(c: Cd.Code, +a1: Cd.Atom, +a2: Cd.Atom, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat) ->
  {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, c}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, c}, env, nw, k, x, m, y) : Nat}:
  match c:
    case Cd.Code.con{+a3, +a4, +d}:
      block.cost.c2(d, a1, a2, a3, a4, env, nw, k, x, m, y)
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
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
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}

def block.cost.whole(c: Cd.Code, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat) ->
  {By.Block.cost(Cd.Code.whole(c), env, nw, k, x, m, y) == By.Block.cost(c, env, nw, k, x, m, y) : Nat}:
  match c:
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.con{+a1, +a2, +d}:
      block.cost.c1(d, a1, a2, env, nw, k, x, m, y)
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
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
      +x1 = By.Code.cost(f, 1n, 2n, fe, 6n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 6n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 6n, False{})
      +p = Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, By.Caps.cost(xs, r, o)))
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 6n, False{}), x1, bytes.cost.whole(f, 1n, 2n, fe, 6n, False{})) :
        {Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 6n, _, By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 6n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 6n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, env, 1n+r, True{}))))) ==
         Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), By.Code.cost(d, r, o, env, 1n+r, True{}))))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 6n, False{}), x2, bytes.cost.whole(f, 2n, 3n, fe, 6n, False{})) :
        {Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 6n, x1, _, By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 6n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, env, 1n+r, True{}))))) ==
         Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), By.Code.cost(d, r, o, env, 1n+r, True{}))))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 6n, False{}), x3, bytes.cost.whole(f, 5n, 5n, fe, 6n, False{})) :
        {Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 6n, x1, x2, _), By.Code.cost(Cd.Code.whole(d), r, o, env, 1n+r, True{}))))) ==
         Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), By.Code.cost(d, r, o, env, 1n+r, True{}))))) : Nat}
      %Equal.sym(Nat, By.Block.cost(Cd.Code.whole(f), fe, 2n, 6n, x1, x2, x3), By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), block.cost.whole(f, fe, 2n, 6n, x1, x2, x3)) :
        {Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(_, By.Code.cost(Cd.Code.whole(d), r, o, env, 1n+r, True{}))))) ==
         Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), By.Code.cost(d, r, o, env, 1n+r, True{}))))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(d), r, o, env, 1n+r, True{}), By.Code.cost(d, r, o, env, 1n+r, True{}), bytes.cost.whole(d, r, o, env, 1n+r, True{})) :
        {Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), _)))) ==
         Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), By.Code.cost(d, r, o, env, 1n+r, True{}))))) : Nat}
      {==}
    case Cd.Code.clo{+q, +f, +as, +d}:
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +n = By.Caps.count(xs)
      +x1 = By.Code.cost(f, 1n, 2n, fe, 2n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 2n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 2n, False{})
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 2n, False{}), x1, bytes.cost.whole(f, 1n, 2n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, By.Fun.words(q), 2n, _, By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 2n, False{}), x2, bytes.cost.whole(f, 2n, 3n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, By.Fun.words(q), 2n, x1, _, By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{}), x3, bytes.cost.whole(f, 5n, 5n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, By.Fun.words(q), 2n, x1, x2, _), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      %Equal.sym(Nat, By.Block.cost(Cd.Code.whole(f), fe, By.Fun.words(q), 2n, x1, x2, x3), By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), block.cost.whole(f, fe, By.Fun.words(q), 2n, x1, x2, x3)) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(_, By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)), bytes.cost.whole(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), _)) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      {==}
    case Cd.Code.exp{+f, +as, +d}:
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, Nil{})
      +n = By.Caps.count(xs)
      +x1 = By.Code.cost(f, 1n, 2n, fe, 2n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 2n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 2n, False{})
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 1n, 2n, fe, 2n, False{}), x1, bytes.cost.whole(f, 1n, 2n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 2n, _, By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 2n, False{}), By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 2n, 3n, fe, 2n, False{}), x2, bytes.cost.whole(f, 2n, 3n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 2n, x1, _, By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{}), x3, bytes.cost.whole(f, 5n, 5n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(Cd.Code.whole(f), fe, 2n, 2n, x1, x2, _), By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      %Equal.sym(Nat, By.Block.cost(Cd.Code.whole(f), fe, 2n, 2n, x1, x2, x3), By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), block.cost.whole(f, fe, 2n, 2n, x1, x2, x3)) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(_, By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)), bytes.cost.whole(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), _)) ==
         Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), By.Code.cost(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late)))) : Nat}
      {==}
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
      +p = Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(By.Fields.cost(Nt.Special.of(j), n, r), By.Tree.cost(Sl.Tree.named(j)))))
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(h), r, o, env2, k, False{}), By.Code.cost(h, r, o, env2, k, False{}), bytes.cost.whole(h, r, o, env2, k, False{})) :
        {Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), n, r), By.Tree.cost(Sl.Tree.named(j))), Nat.add(_, By.Code.cost(Cd.Code.whole(m), r, o, env, k, False{}))))) ==
         Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), n, r), By.Tree.cost(Sl.Tree.named(j))), Nat.add(By.Code.cost(h, r, o, env2, k, False{}), By.Code.cost(m, r, o, env, k, False{}))))) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(m), r, o, env, k, False{}), By.Code.cost(m, r, o, env, k, False{}), bytes.cost.whole(m, r, o, env, k, False{})) :
        {Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), n, r), By.Tree.cost(Sl.Tree.named(j))), Nat.add(By.Code.cost(h, r, o, env2, k, False{}), _)))) ==
         Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), n, r), By.Tree.cost(Sl.Tree.named(j))), Nat.add(By.Code.cost(h, r, o, env2, k, False{}), By.Code.cost(m, r, o, env, k, False{}))))) : Nat}
      {==}
    case Cd.Code.cut{+as, +d}:
      bytes.cost.whole(d, r, o, By.Atoms.know(as, env), k, late)

def main.cost.whole(+c: Cd.Code, +x: By.Know, +nw: Nat) -> {By.Main.cost(Cd.Code.whole(c), x, nw) == By.Main.cost(c, x, nw) : Nat}:
  +env = {[x] : List<&2, By.Know>}
  +x1 = By.Code.cost(c, 1n, 2n, env, 2n, False{})
  +x2 = By.Code.cost(c, 2n, 3n, env, 2n, False{})
  +x3 = By.Code.cost(c, 5n, 5n, env, 2n, False{})
  %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(c), 1n, 2n, env, 2n, False{}), x1, bytes.cost.whole(c, 1n, 2n, env, 2n, False{})) :
    {By.Block.cost(Cd.Code.whole(c), env, nw, 2n, _, By.Code.cost(Cd.Code.whole(c), 2n, 3n, env, 2n, False{}), By.Code.cost(Cd.Code.whole(c), 5n, 5n, env, 2n, False{})) == By.Block.cost(c, env, nw, 2n, x1, x2, x3) : Nat}
  %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(c), 2n, 3n, env, 2n, False{}), x2, bytes.cost.whole(c, 2n, 3n, env, 2n, False{})) :
    {By.Block.cost(Cd.Code.whole(c), env, nw, 2n, x1, _, By.Code.cost(Cd.Code.whole(c), 5n, 5n, env, 2n, False{})) == By.Block.cost(c, env, nw, 2n, x1, x2, x3) : Nat}
  %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(c), 5n, 5n, env, 2n, False{}), x3, bytes.cost.whole(c, 5n, 5n, env, 2n, False{})) :
    {By.Block.cost(Cd.Code.whole(c), env, nw, 2n, x1, x2, _) == By.Block.cost(c, env, nw, 2n, x1, x2, x3) : Nat}
  block.cost.whole(c, env, nw, 2n, x1, x2, x3)

def saves.whole(c: Cd.Code) -> {By.Code.saves(Cd.Code.whole(c)) == By.Code.saves(c) : Nat}:
  match c:
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.open{_, +d}:
      Equal.cong(Nat, Nat, z => Nat.max(1n, z), By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), saves.whole(d))
    case Cd.Code.clo{_, _, _, +d}:
      Equal.cong(Nat, Nat, z => Nat.max(1n, z), By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), saves.whole(d))
    case Cd.Code.exp{_, _, +d}:
      Equal.cong(Nat, Nat, z => Nat.max(1n, z), By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), saves.whole(d))
    case Cd.Code.cut{_, +d}:
      saves.whole(d)
    case Cd.Code.data{_, +d}:
      Equal.cong(Nat, Nat, z => 1n+z, By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), saves.whole(d))
    case Cd.Code.rfl{_, +d}:
      Equal.cong(Nat, Nat, z => 1n+z, By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), saves.whole(d))
    case Cd.Code.mat{_, _, +h, +m}:
      %Equal.sym(Nat, By.Code.saves(Cd.Code.whole(h)), By.Code.saves(h), saves.whole(h)) : {2n+Nat.add(_, By.Code.saves(Cd.Code.whole(m))) == 2n+Nat.add(By.Code.saves(h), By.Code.saves(m)) : Nat}
      %Equal.sym(Nat, By.Code.saves(Cd.Code.whole(m)), By.Code.saves(m), saves.whole(m)) : {2n+Nat.add(By.Code.saves(h), _) == 2n+Nat.add(By.Code.saves(h), By.Code.saves(m)) : Nat}
      {==}
    case Cd.Code.more{_, +h, +m}:
      %Equal.sym(Nat, By.Code.saves(Cd.Code.whole(h)), By.Code.saves(h), saves.whole(h)) : {1n+Nat.add(_, By.Code.saves(Cd.Code.whole(m))) == 1n+Nat.add(By.Code.saves(h), By.Code.saves(m)) : Nat}
      %Equal.sym(Nat, By.Code.saves(Cd.Code.whole(m)), By.Code.saves(m), saves.whole(m)) : {1n+Nat.add(By.Code.saves(h), _) == 1n+Nat.add(By.Code.saves(h), By.Code.saves(m)) : Nat}
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

def is_ret.whole(c: Cd.Code) -> {By.Code.is_ret(Cd.Code.whole(c)) == By.Code.is_ret(c) : Bool}:
  match c:
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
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
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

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

def Total(+fd: Bool, +takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Nat:
  +ds = Fc.Def.args(takes, v)
  +d = Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, n), sg, k, v))
  Nat.add(Wd.Load(Fa.Def.call(ns, ds, d)), Nat.add(Wd.Load(Fa.Def.value(ds, d)), Wd.Load(Fa.Def.tree(nt, d))))

def tree.le.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) ->
  {Nat.is_le(Wd.Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v))})), Nat.add(By.Main.cost(Wd.Def.fun(sg, k, v), Wd.Two(), 2n), 312n)) == True{} : Bool}:
  +c0 = Wd.Def.fun(sg, k, v)
  +cw = Cd.Code.whole(c0)
  +b = By.Main.cost(cw, Bs.Main.know(True{}), 1n+Bs.Main.count(True{}))
  +c = Bs.Blocks.load(Ws.Fixed.blocks(k))
  %main.cost.whole(c0, Wd.Two(), 2n) :
    {Nat.is_le(Wd.Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, cw})), Nat.add(_, 312n)) == True{} : Bool}
  %Wd.tree.cost(cw) : {Nat.is_le(Wd.Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, cw})), Nat.add(_, 312n)) == True{} : Bool}
  %Wd.tree.blocks(ns, k, dead, cw) : {Nat.is_le(Wd.Load(_), Nat.add(b, 312n)) == True{} : Bool}
  %Wd.load.same(Fa.Flat.blocks(Fa.Code.flat(cw, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Bs.Main.atom(True{})]), Bs.Main.count(True{}), Nil{}, 4n), Nt.Fn.tree(k), Bs.Main.count(True{}), Ws.Fixed.blocks(k)), Bo.tree(Fa.Def.tree(ns, Cd.Def.fun{k, dead, cw}), k, 0n, Na.side.is(Nt.Side.tree{}, ns, Nil{}, Cd.Def.fun{k, dead, cw}))) :
    {Nat.is_le(_, Nat.add(b, 312n)) == True{} : Bool}
  Wd.tree.sum(Bs.Blocks.load(Fa.Flat.blocks(Fa.Code.flat(cw, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Bs.Main.atom(True{})]), Bs.Main.count(True{}), Nil{}, 4n), Nt.Fn.tree(k), Bs.Main.count(True{}), Ws.Fixed.blocks(k))), b, c,
    Bs.count(cw, slim.whole(c0, Sm.def.of(Nv.Sig.fun{1n}, sg, k, v)), True{}, Nt.Home.def{Nt.Side.tree{}, k}, ns, Nt.Fn.tree(k), 4n, Ws.Fixed.blocks(k)),
    Wd.load.fixed(Ws.Fixed.blocks(k), Wd.fixed.once(k), Ws.fixed(k)))

def fun.some.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +few: {Nat.is_le(List.length(&2, Bool, qs), 18n) == True{} : Bool}, +some: {Nat.is_le(1n+List.length(&2, Bool, qs), Te.count(v)) == True{} : Bool}) ->
  {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, qs}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +l = List.length(&2, Word(8n), k)
  +t = Pg.Form.size.term(T)
  +n = Pg.Form.size.term(v)
  +j = List.length(&2, Bool, qs)
  +i = Te.count(v)
  +cw = Cd.Code.whole(Wd.Def.fun(sg, k, v))
  +d = {Cd.Def.fun{k, dead, cw} : Cd.Def}
  +a = Wd.Load(Fa.Def.call(ns, Con{dead, qs}, d))
  +b = Wd.Load(Fa.Def.value(Con{dead, qs}, d))
  +c = Wd.Load(Fa.Def.tree(nt, d))
  +m = Wd.Nodes(l, T, v)
  +q = Nat.add(1372n, Nat.mul(279n, j))
  +x1 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.small{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x2 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.mid{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x3 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.large{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +hf = {Wd.some.sum(5000n, {==}, i, j, l, t, n, x1, x2, x3, Wd.fun.main(sg, k, v, True{}, Pc.Size.small{}),
    Wd.fun.main(sg, k, v, True{}, Pc.Size.mid{}),
    Wd.fun.main(sg, k, v, True{}, Pc.Size.large{}), some, few, Wd.size.three(T)) : {Nat.is_le(Nat.add(q, f), m) == True{} : Bool}}
  Li.lin([j, f, m, a, b, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{1060n}, Li.Ex.mul{279n, Li.Ex.v{0n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{312n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{2n}, {==}, (hf, (Ws.sides(ns, k, dead, cw, dead, qs, few), (tree.le.whole(sg, nt, k, v, dead), {==}))))

def fun.none.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +few: {Nat.is_le(List.length(&2, Bool, qs), 18n) == True{} : Bool}, +some: {List.length(&2, Bool, qs) == 0n : Nat}) ->
  {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, qs}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +l = List.length(&2, Word(8n), k)
  +t = Pg.Form.size.term(T)
  +n = Pg.Form.size.term(v)
  +j = List.length(&2, Bool, qs)
  +cw = Cd.Code.whole(Wd.Def.fun(sg, k, v))
  +d = {Cd.Def.fun{k, dead, cw} : Cd.Def}
  +a = Wd.Load(Fa.Def.call(ns, Con{dead, qs}, d))
  +b = Wd.Load(Fa.Def.value(Con{dead, qs}, d))
  +c = Wd.Load(Fa.Def.tree(nt, d))
  +m = Wd.Nodes(l, T, v)
  +q = Nat.add(1372n, Nat.mul(279n, j))
  +x1 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.small{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x2 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.mid{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x3 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.large{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +zero = {(%Equal.sym(Nat, j, 0n, some) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}) : {Nat.is_le(j, 0n) == True{} : Bool}}
  +hf = {Wd.none.sum(5000n, {==}, j, l, t, n, x1, x2, x3, Wd.fun.main(sg, k, v, False{}, Pc.Size.small{}),
    Wd.fun.main(sg, k, v, False{}, Pc.Size.mid{}),
    Wd.fun.main(sg, k, v, False{}, Pc.Size.large{}), zero, Wd.size.three(T)) : {Nat.is_le(Nat.add(q, f), m) == True{} : Bool}}
  Li.lin([j, f, m, a, b, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1372n}, Li.Ex.mul{279n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{1060n}, Li.Ex.mul{279n, Li.Ex.v{0n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{312n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{2n}, {==}, (hf, (Ws.sides(ns, k, dead, cw, dead, qs, few), (tree.le.whole(sg, nt, k, v, dead), {==}))))

def fun.of.whole(r: Maybe<&2, List<&2, Bool>>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, e: {Fc.Term.flags(v) == r : Maybe<&2, List<&2, Bool>>}) ->
  {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, Wd.Rest(r)}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  match r:
    case Some{Con{+x, +ds}}:
      +n = List.length(&2, Bool, Fc.Flags.take(18n, ds))
      +h = {Wd.take.few(18n, ds) : K.P2({Nat.is_le(n, 18n) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool})}
      fun.some.whole(sg, ns, nt, k, T, v, dead, Fc.Flags.take(18n, ds), K.p2.fst({Nat.is_le(n, 18n) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool}, h),
        %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(v), Some{Con{x, ds}}, e) : {Nat.is_le(1n+n, Te.Flags.count(_)) == True{} : Bool}; K.p2.snd({Nat.is_le(n, 18n) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool}, h))
    case Some{Nil{}}:
      %Wd.rest.none(Some{Nil{}}, {==}) : {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, _}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
      fun.none.whole(sg, ns, nt, k, T, v, dead, Nil{}, {==}, {==})
    case None{}:
      %Wd.rest.none(None{}, {==}) : {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, _}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
      fun.none.whole(sg, ns, nt, k, T, v, dead, Nil{}, {==}, {==})

def fun.le.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  {Nat.is_le(Wd.Fun(ns, nt, k, Nv.Term.is_dead_fun(v), Cd.Code.whole(Wd.Def.fun(sg, k, v)), Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v))), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +d = Nv.Term.is_dead_fun(v)
  +r = Fc.Term.flags(v)
  %Equal.sym(List<&2, Bool>, Fc.Flags.first(d, r), Con{d, Wd.Rest(r)}, Wd.first(d, r)) : {Nat.is_le(Wd.Fun(ns, nt, k, d, Cd.Code.whole(Wd.Def.fun(sg, k, v)), _), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
  fun.of.whole(r, sg, ns, nt, k, T, v, d, {==})

def run.load.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  {Nat.is_le(Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))})), Nat.add(By.Main.cost(Wd.Def.run(sg, k, v), Bs.Main.know(False{}), 1n), 0n)) == True{} : Bool}:
  +c0 = Wd.Def.run(sg, k, v)
  +cw = Cd.Code.whole(c0)
  %main.cost.whole(c0, Bs.Main.know(False{}), 1n) :
    {Nat.is_le(Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw})), Nat.add(_, 0n)) == True{} : Bool}
  %Wd.load.same(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw}), Bo.run(ns, k, cw, Fe.Names(v), K.p2.fst(Fs2.Blocks.only(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw}), Fe.Names(v)), {Nat.is_le(Fc2.Len(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw})), 1n+Ff.Code.funs(Fe.Body(sg, k, v, Nil{}))) == True{} : Bool}, run.only.whole(sg, ns, k, v)))) :
    {Nat.is_le(_, Nat.add(By.Main.cost(cw, Bs.Main.know(False{}), 1n), 0n)) == True{} : Bool}
  Bs.count(cw, slim.whole(c0, Sm.def.of(Nv.Sig.run{}, sg, k, v)), False{}, Nt.Home.def{Nt.Side.call{}, k}, ns, Nt.Fn.call(k), 1n, Nil{})

def run.le.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  {Nat.is_le(Nat.add(Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))})), 0n), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +l = List.length(&2, Word(8n), k)
  +t = Pg.Form.size.term(T)
  +n = Pg.Form.size.term(v)
  +a = Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))}))
  +m = Wd.Nodes(l, T, v)
  +x1 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.small{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +x2 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.mid{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +x3 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.large{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +f = By.Fun.cost(1n, x1, x2, x3)
  +hf = {Wd.run.sum(5000n, l, t, n, x1, x2, x3, Wd.run.main(sg, k, v, Pc.Size.small{}),
    Wd.run.main(sg, k, v, Pc.Size.mid{}),
    Wd.run.main(sg, k, v, Pc.Size.large{})) : {Nat.is_le(Nat.add(0n, f), m) == True{} : Bool}}
  Li.lin([f, m, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Ex.v{1n}, {==}, (hf, (run.load.whole(sg, ns, k, v), {==})))

def total.le(fd: Bool, takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  {Nat.is_le(Total(fd, takes, n, sg, ns, nt, k, v), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  match fd:
    case False{}:
      Wd.total.le(takes, n, sg, ns, nt, k, T, v)
    case True{}:
      match takes n:
        case True{} Some{1n+_}:
          fun.le.whole(sg, ns, nt, k, T, v)
        case True{} Some{0n}:
          fun.le.whole(sg, ns, nt, k, T, v)
        case True{} None{}:
          fun.le.whole(sg, ns, nt, k, T, v)
        case False{} _:
          run.le.whole(sg, ns, k, T, v)
