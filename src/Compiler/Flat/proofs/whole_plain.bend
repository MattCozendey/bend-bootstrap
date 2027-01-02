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
import ../../../Shared/proofs/lin.bend as L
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
import ../../../Shared/proofs/arith.bend as A1
import ../../Naive/proofs/terms.bend as Te
import ../../Wasm/Flat/proofs/terms.bend as Te2
import ./terms.bend as Te3

# Whole wrapper
# -------------

def cost.whole4(f: Cd.Code, fe: List<&2, By.Know>) -> Nat:
  By.Code.cost(Cd.Code.whole(f), 5n, 5n, fe, 2n, False{})

def cost.whole3(d: Cd.Code, n: Bool) -> Nat:
  C.Code.cost(Cd.Code.whole(d), n)

def funs.whole(c: Cd.Code) -> Nat:
  Ff.Code.funs(Cd.Code.whole(c))

def only.whole(c: Cd.Code, xs: Fn.Keys()) -> Data:
  Ff.Code.only(Cd.Code.whole(c), xs)

def cost.with(d: Cd.Code, +r: Nat, o: Nat, env: List<&2, By.Know>, +n: Nat, k: Nat, late: Bool) -> Nat:
  By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))

def cost.whole2(d: Cd.Code) -> Nat:
  C.Code.cost(Cd.Code.whole(d), False{})

def add.of4(c: Cd.Code) -> Nat:
  Nat.add(32n, 2n+cost.whole2(c))

def add.of3(c: Cd.Code) -> Nat:
  Nat.add(32n, 2n+2n+cost.whole2(c))

def add.of2(d: Cd.Code) -> Nat:
  Nat.add(32n, 2n+2n+2n+cost.whole2(d))

def Code.with(fd: Bool, c: Cd.Code) -> Cd.Code:
  match fd:
    case True{}:
      Cd.Code.whole(c)
    case False{}:
      c

def cut.with(fd: Bool, c0: Cd.Code) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Code.with(fd, c0)}


def cut.nil(fd: Bool, c0: Cd.Code) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], Code.with(fd, c0)}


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

def def.calm.with(fd: Bool, +d: Cd.Def, +sg: G.Sigs, h: Cm.Def.calm(d, sg)) -> Cm.Def.calm(Def.with(fd, d), sg):
  match fd:
    case True{}:
      match d:
        case Cd.Def.fun{_, _, +c}:
          calm.whole(c, sg, h)
        case Cd.Def.run{_, +c}:
          calm.whole(c, sg, h)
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
    case True{} Nt.Side.value{} Nil{} _:
      h
    case True{} Nt.Side.call{} _ _:
      h
    case True{} Nt.Side.tree{} _ _:
      h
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

def names(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def) -> K.Yes(Fs.Blocks.are_of(Blocks(fd, s, sg, ns, d), Nt.Home.def{s, Sp.Def.name(d)}, 0n)):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +g = Te.of.is_fun(v)
      +c = Nv.Def.code.of(g, sg, k, v)
      +en = Equal.trans(List<&2, Word(8n)>, Cd.Def.name(Def.with(fd, c)), Cd.Def.name(c), k, {\{False: _ => {==}; \{True: \{Cd.Def.fun: _ => _ => _ => {==}; \{Cd.Def.run: _ => _ => {==}; \{}}}; \{}}} : @fd2: Bool -> @d2: Cd.Def -> {Cd.Def.name(Def.with(fd2, d2)) == Cd.Def.name(d2) : List<&2, Word(8n)>}}(fd, c), Na.code.name(g, sg, k, v))
      %en : K.Yes(Fs.Blocks.are_of(Pl.Side.blocks(s, ns, Fc.Def.args(Nv.Term.is_fun(v), v), Def.with(fd, c)), Nt.Home.def{s, _}, 0n))
      Na.side.is(s, ns, Fc.Def.args(Nv.Term.is_fun(v), v), Def.with(fd, c))

def jumps(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def,
  own: {Nm.Trie.get(Nv.Sig, Sp.Def.name(d), sg) == Nm.Trie.get(Nv.Sig, Sp.Def.name(d), Nv.Sigs.of([d])) : Maybe<&2, Nv.Sig>},
  args: K.Yes(Pl.Own.takes(s, Nm.Trie.get(Fc.Info, Sp.Def.name(d), ns), List.length(&2, Bool, Pl.Def.args(d))))) ->
  K.Yes(Pl.Jumps.are_known(Pl.Blocks.jumps(Blocks(fd, s, sg, ns, d)), Blocks(fd, s, sg, ns, d), sg, ns)):
  match d:
    case Bk.Def{+k, +T, +v, +x}:
      +takes = Nv.Term.is_fun(v)
      +n = Nv.Term.arity(v)
      +g = Nv.Sig.of(takes, n)
      +c = Nv.Def.code.of(g, sg, k, v)
      +e = Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([d])), Some{g}, own, Np.get.same(Nv.Sig, k, Some{g}, Nm.Trie.empty{}))
      +bs = Blocks(fd, s, sg, ns, d)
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

def cost.open.cut(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +a5: Cd.Atom, +c5: Cd.Atom, +p: Nat,
  hd: K.Yes(Nat.is_le(Code.depth(c), p)),
  ih: @+d: Cd.Code -> @+n: Bool -> K.Yes(Nat.is_le(Code.depth(d), p)) -> {cost.whole3(d, n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Te2.con.con(c3, c4, a5, c5, c)}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Te2.con.con(c3, c4, a5, c5, c)}}}, near) : Nat}:
  match c:
    case Cd.Code.cut{Con{+u0, Con{+a9, Con{+u2, Nil{}}}}, +d}:
      -t2 = Cd.Code.whole(d)
      -t1: Cd.Code = Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, Cd.Code.con{c3, c4, Cd.Code.con{a5, c5, Cd.Code.cut{Con{u0, Con{a9, Con{u2, Nil{}}}}, d}}}}}}
      {\{True: (%Equal.sym(Bool, C.Code.is_front(t2), C.Code.is_front(d), {\{Cd.Code.open: a => +d2 => Equal.cong(Bool, Bool, b => C.Atom.is_loc(a, 1n) && b, C.Code.takes(Cd.Code.whole(d2)), C.Code.takes(d2), {\{Cd.Code.split: _ => _ => _ => {==}; \{Cd.Code.unpair: _ => _ => {==}; \{Cd.Code.case: _ => _ => _ => _ => _ => {==}; \{Cd.Code.stuck: {==}; \{Cd.Code.ret: _ => {==}; \{Cd.Code.lit: _ => {==}; \{Cd.Code.eval: _ => {==}; \{Cd.Code.app: _ => _ => _ => {==}; \{Cd.Code.apply: _ => _ => _ => {==}; \{Cd.Code.min: _ => _ => {==}; \{Cd.Code.call: _ => _ => {==}; \{Cd.Code.jump: _ => {==}; \{Cd.Code.push: _ => _ => _ => {==}; \{Cd.Code.clo: _ => _ => _ => _ => {==}; \{Cd.Code.exp: _ => _ => _ => {==}; \{Cd.Code.tup: _ => _ => _ => _ => {==}; \{Cd.Code.con: _ => _ => _ => {==}; \{Cd.Code.pap: _ => _ => _ => _ => {==}; \{Cd.Code.open: _ => _ => {==}; \{Cd.Code.data: _ => _ => {==}; \{Cd.Code.rfl: _ => _ => {==}; \{Cd.Code.cut: _ => _ => {==}; \{Cd.Code.mat: _ => _ => _ => _ => {==}; \{Cd.Code.more: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}}}} : @c22: Cd.Code -> {C.Code.takes(Cd.Code.whole(c22)) == C.Code.takes(c22) : Bool}}(d2)); \{Cd.Code.stuck: {==}; \{Cd.Code.ret: _ => {==}; \{Cd.Code.lit: _ => {==}; \{Cd.Code.eval: _ => {==}; \{Cd.Code.app: _ => _ => _ => {==}; \{Cd.Code.apply: _ => _ => _ => {==}; \{Cd.Code.min: _ => _ => {==}; \{Cd.Code.call: _ => _ => {==}; \{Cd.Code.jump: _ => {==}; \{Cd.Code.push: _ => _ => _ => {==}; \{Cd.Code.clo: _ => _ => _ => _ => {==}; \{Cd.Code.exp: _ => _ => _ => {==}; \{Cd.Code.tup: _ => _ => _ => _ => {==}; \{Cd.Code.con: _ => _ => _ => {==}; \{Cd.Code.pap: _ => _ => _ => _ => {==}; \{Cd.Code.split: _ => _ => _ => {==}; \{Cd.Code.unpair: _ => _ => {==}; \{Cd.Code.data: _ => _ => {==}; \{Cd.Code.rfl: _ => _ => {==}; \{Cd.Code.cut: _ => _ => {==}; \{Cd.Code.mat: _ => _ => _ => _ => {==}; \{Cd.Code.case: _ => _ => _ => _ => _ => {==}; \{Cd.Code.more: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}}}} : @c6: Cd.Code -> {C.Code.is_front(Cd.Code.whole(c6)) == C.Code.is_front(c6) : Bool}}(d)) : {Nat.add(C.Twin.cost(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && _), C.Code.cost(t2, True{})) == Nat.add(C.Twin.cost(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && C.Code.is_front(d)), C.Code.cost(d, True{})) : Nat}; Equal.cong(Nat, Nat, z2 => Nat.add(C.Twin.cost(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && C.Code.is_front(d)), z2), C.Code.cost(t2, True{}), C.Code.cost(d, True{}), ih(d, True{}, K.le.pred(Code.depth(d), p, hd)))); \{False: Equal.cong(Nat, Nat, z2 => Nat.add(32n, 2n+2n+2n+z2), C.Code.cost(t2, True{}), C.Code.cost(d, True{}), ih(d, True{}, K.le.pred(Code.depth(d), p, hd))); \{}}} : @near2: Bool -> {C.Code.cost(Cd.Code.whole(t1), near2) == C.Code.cost(t1, near2) : Nat}}(near)
    case Cd.Code.cut{Nil{}, +d}:
      %ih(d, False{}, K.le.pred(Code.depth(d), p, hd)) : {add.of2(d) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.cut{Con{_, Nil{}}, +d}:
      %ih(d, False{}, K.le.pred(Code.depth(d), p, hd)) : {add.of2(d) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.cut{Con{_, Con{_, Nil{}}}, +d}:
      %ih(d, False{}, K.le.pred(Code.depth(d), p, hd)) : {add.of2(d) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.cut{Con{_, Con{_, Con{_, Con{_, _}}}}, +d}:
      %ih(d, False{}, K.le.pred(Code.depth(d), p, hd)) : {add.of2(d) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.ret{+x}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.lit{+x}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.eval{+x}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.app{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.apply{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.min{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.call{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.jump{+x0}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.push{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.exp{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.con{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.open{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.split{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.unpair{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.data{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.rfl{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.more{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of2(c) == Nat.add(32n, 2n+2n+2n+_) : Nat}
      {==}
    case Cd.Code.stuck{}:
      {==}

def cost.open.c3(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +c3: Cd.Atom, +c4: Cd.Atom, +p: Nat,
  hd: K.Yes(Nat.is_le(Code.depth(c), p)),
  ih: @+d: Cd.Code -> @+n: Bool -> K.Yes(Nat.is_le(Code.depth(d), p)) -> {cost.whole3(d, n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Te2.con.con(c1, c2, c3, c4, c)}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Te2.con.con(c1, c2, c3, c4, c)}}, near) : Nat}:
  match c:
    case Cd.Code.con{+a5, +c5, +d}:
      cost.open.cut(near, d, a1, qd, a3, c1, c2, c3, c4, a5, c5, p, K.le.pred(Code.depth(d), p, hd), ih)
    case Cd.Code.ret{+x}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.lit{+x}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.eval{+x}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.app{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.apply{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.min{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.call{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.jump{+x0}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.push{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.exp{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.open{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.split{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.unpair{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.data{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.rfl{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.cut{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.more{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of3(c) == Nat.add(32n, 2n+2n+_) : Nat}
      {==}
    case Cd.Code.stuck{}:
      {==}

def cost.open.c2(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +c1: Cd.Atom, +c2: Cd.Atom, +p: Nat,
  hd: K.Yes(Nat.is_le(Code.depth(c), p)),
  ih: @+d: Cd.Code -> @+n: Bool -> K.Yes(Nat.is_le(Code.depth(d), p)) -> {cost.whole3(d, n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, Cd.Code.con{c1, c2, c}}}, near) : Nat}:
  match c:
    case Cd.Code.con{+c3, +c4, +d}:
      cost.open.c3(near, d, a1, qd, a3, c1, c2, c3, c4, p, K.le.pred(Code.depth(d), p, hd), ih)
    case Cd.Code.ret{+x}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.lit{+x}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.eval{+x}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.app{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.apply{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.min{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.call{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.jump{+x0}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.push{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.exp{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.open{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.split{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.unpair{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.data{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.rfl{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.cut{+x0, +x1}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.more{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {add.of4(c) == Nat.add(32n, 2n+_) : Nat}
      {==}
    case Cd.Code.stuck{}:
      {==}

def cost.open.c1(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +qd: Bool, +a3: Cd.Atom, +p: Nat,
  hd: K.Yes(Nat.is_le(Code.depth(c), p)),
  ih: @+d: Cd.Code -> @+n: Bool -> K.Yes(Nat.is_le(Code.depth(d), p)) -> {cost.whole3(d, n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}), near) ==
   C.Code.cost(Cd.Code.open{a1, Cd.Code.split{qd, a3, c}}, near) : Nat}:
  match c:
    case Cd.Code.con{+c1, +c2, +d}:
      cost.open.c2(near, d, a1, qd, a3, c1, c2, p, K.le.pred(Code.depth(d), p, hd), ih)
    case Cd.Code.ret{+x}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.lit{+x}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.eval{+x}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.app{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.apply{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.min{+x0, +x1}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.call{+x0, +x1}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.jump{+x0}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.push{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.exp{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.open{+x0, +x1}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.split{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.unpair{+x0, +x1}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.data{+x0, +x1}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.rfl{+x0, +x1}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.cut{+x0, +x1}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.more{+x0, +x1, +x2}:
      %ih(c, False{}, hd) : {Nat.add(32n, cost.whole2(c)) == Nat.add(32n, _) : Nat}
      {==}
    case Cd.Code.stuck{}:
      {==}

def cost.open.true(+near: Bool, c: Cd.Code, +a1: Cd.Atom, +p: Nat,
  hd: K.Yes(Nat.is_le(Code.depth(c), p)),
  ih: @+d: Cd.Code -> @+n: Bool -> K.Yes(Nat.is_le(Code.depth(d), p)) -> {cost.whole3(d, n) == C.Code.cost(d, n) : Nat}) ->
  {C.Code.cost(Cd.Code.whole(Cd.Code.open{a1, c}), near) == C.Code.cost(Cd.Code.open{a1, c}, near) : Nat}:
  match c:
    case Cd.Code.split{+qd, +a3, +d}:
      cost.open.c1(near, d, a1, qd, a3, p, K.le.pred(Code.depth(d), p, hd), ih)
    case Cd.Code.ret{+x}:
      ih(c, False{}, hd)
    case Cd.Code.lit{+x}:
      ih(c, False{}, hd)
    case Cd.Code.eval{+x}:
      ih(c, False{}, hd)
    case Cd.Code.app{+x0, +x1, +x2}:
      ih(c, False{}, hd)
    case Cd.Code.apply{+x0, +x1, +x2}:
      ih(c, False{}, hd)
    case Cd.Code.min{+x0, +x1}:
      ih(c, False{}, hd)
    case Cd.Code.call{+x0, +x1}:
      ih(c, False{}, hd)
    case Cd.Code.jump{+x0}:
      ih(c, False{}, hd)
    case Cd.Code.push{+x0, +x1, +x2}:
      ih(c, False{}, hd)
    case Cd.Code.clo{+x0, +x1, +x2, +x3}:
      ih(c, False{}, hd)
    case Cd.Code.exp{+x0, +x1, +x2}:
      ih(c, False{}, hd)
    case Cd.Code.tup{+x0, +x1, +x2, +x3}:
      ih(c, False{}, hd)
    case Cd.Code.con{+x0, +x1, +x2}:
      ih(c, False{}, hd)
    case Cd.Code.pap{+x0, +x1, +x2, +x3}:
      ih(c, False{}, hd)
    case Cd.Code.open{+x0, +x1}:
      ih(c, False{}, hd)
    case Cd.Code.unpair{+x0, +x1}:
      ih(c, False{}, hd)
    case Cd.Code.data{+x0, +x1}:
      ih(c, False{}, hd)
    case Cd.Code.rfl{+x0, +x1}:
      ih(c, False{}, hd)
    case Cd.Code.cut{+x0, +x1}:
      ih(c, False{}, hd)
    case Cd.Code.mat{+x0, +x1, +x2, +x3}:
      ih(c, False{}, hd)
    case Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      ih(c, False{}, hd)
    case Cd.Code.more{+x0, +x1, +x2}:
      ih(c, False{}, hd)
    case Cd.Code.stuck{}:
      {==}

def cost.whole.go(fuel: Nat, c: Cd.Code, +near: Bool, hd: K.Yes(Nat.is_le(Code.depth(c), fuel))) ->
  {cost.whole3(c, near) == C.Code.cost(c, near) : Nat}:
  match fuel c:
    case _ Cd.Code.lit{+v}:
      %pairs.whole(v) : {Nat.double(C.Val.pairs(Cd.Val.whole(v))) == Nat.double(_) : Nat}
      {==}
    case _ Cd.Code.call{_, _}:
      {==}
    case _ Cd.Code.ret{_}:
      {==}
    case _ Cd.Code.eval{_}:
      {==}
    case _ Cd.Code.app{_, _, _}:
      {==}
    case _ Cd.Code.apply{_, _, _}:
      {==}
    case _ Cd.Code.min{_, _}:
      {==}
    case _ Cd.Code.jump{_}:
      {==}
    case _ Cd.Code.stuck{}:
      {==}
    case 0n Cd.Code.open{+a1, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.push{+f, +as, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.clo{+q, +f, +as, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.exp{+f, +as, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.tup{+q, +a, +b, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.con{+a, +b, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.pap{+k, +n, +a, +d}:
      K.ff({C.Code.cost(Cd.Code.whole(Cd.Code.pap{k, n, a, d}), near) == C.Code.cost(Cd.Code.pap{k, n, a, d}, near) : Nat}, hd)
    case 0n Cd.Code.split{+q, +a, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.unpair{+a, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.data{+a, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.rfl{+a, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.cut{+as, +d}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.mat{+a, +k, +h, +m}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.more{+a, +h, +m}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 0n Cd.Code.case{+a, +k, +r, +h, +m}:
      K.ff({cost.whole3(c, near) == C.Code.cost(c, near) : Nat}, hd)
    case 1n+(+p) Cd.Code.open{+a1, +d}:
      cost.open.true(near, d, a1, p, hd, x => n => hx => cost.whole.go(p, x, n, hx))
    case 1n+(+p) Cd.Code.push{_, +as, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(2n+List.length(&2, Cd.Atom, as), z), cost.whole2(d), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.clo{_, _, +as, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(1n+List.length(&2, Cd.Atom, as), z), cost.whole2(d), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.exp{_, +as, +d}:
      Equal.cong(Nat, Nat, z => Nat.add(1n+List.length(&2, Cd.Atom, as), z), cost.whole2(d), C.Code.cost(d, False{}), cost.whole.go(p, d, False{}, hd))
    case 1n+(+p) Cd.Code.tup{_, _, _, +d}:
      %cost.whole.go(p, d, False{}, hd) : {2n+cost.whole2(d) == 2n+_ : Nat}
      {==}
    case 1n+(+p) Cd.Code.con{_, _, +d}:
      %cost.whole.go(p, d, False{}, hd) : {2n+cost.whole2(d) == 2n+_ : Nat}
      {==}
    case 1n+(+p) Cd.Code.pap{_, _, _, +d}:
      %cost.whole.go(p, d, False{}, hd) : {2n+cost.whole2(d) == 2n+_ : Nat}
      {==}
    case 1n+(+p) Cd.Code.split{_, _, +d}:
      %cost.whole.go(p, d, False{}, hd) : {Nat.add(32n, cost.whole2(d)) == Nat.add(32n, _) : Nat}
      {==}
    case 1n+(+p) Cd.Code.unpair{_, +d}:
      %cost.whole.go(p, d, False{}, hd) : {Nat.add(32n, cost.whole2(d)) == Nat.add(32n, _) : Nat}
      {==}
    case 1n+(+p) Cd.Code.data{_, +d}:
      cost.whole.go(p, d, False{}, hd)
    case 1n+(+p) Cd.Code.rfl{_, +d}:
      cost.whole.go(p, d, False{}, hd)
    case 1n+(+p) Cd.Code.mat{_, _, +h, +m}:
      -t1 = Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{}))
      +hd1 = hd
      %Equal.sym(Nat, cost.whole2(h), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, K.most_l(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(_, cost.whole2(m)) == t1 : Nat}
      %Equal.sym(Nat, cost.whole2(m), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, K.most_r(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(C.Code.cost(h, False{}), _) == t1 : Nat}
      {==}
    case 1n+(+p) Cd.Code.more{_, +h, +m}:
      -t2 = Nat.max(C.Code.cost(h, False{}), C.Code.cost(m, False{}))
      +hd1 = hd
      %Equal.sym(Nat, cost.whole2(h), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, K.most_l(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(_, cost.whole2(m)) == t2 : Nat}
      %Equal.sym(Nat, cost.whole2(m), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, K.most_r(Code.depth(h), Code.depth(m), p, hd1))) : {Nat.max(C.Code.cost(h, False{}), _) == t2 : Nat}
      {==}
    case 1n+(+p) Cd.Code.case{_, +k, +r, +h, +m}:
      -t3 = Nat.add(Fl.Arm.room(k, r), C.Code.cost(h, False{}))
      -t4 = Nat.add(24n, Nat.max(t3, C.Code.cost(m, False{})))
      +hd1 = hd
      %Equal.sym(Nat, cost.whole2(h), C.Code.cost(h, False{}), cost.whole.go(p, h, False{}, K.most_l(Code.depth(h), Code.depth(m), p, hd1))) :
        {Nat.add(24n, Nat.max(Nat.add(Fl.Arm.room(k, r), _), cost.whole2(m))) == t4 : Nat}
      %Equal.sym(Nat, cost.whole2(m), C.Code.cost(m, False{}), cost.whole.go(p, m, False{}, K.most_r(Code.depth(h), Code.depth(m), p, hd1))) :
        {Nat.add(24n, Nat.max(t3, _)) == t4 : Nat}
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
def cost.whole(+c: Cd.Code, +near: Bool) -> {cost.whole3(c, near) == C.Code.cost(c, near) : Nat}:
  cost.whole.go(Code.depth(c), c, near, K.le.refl(Code.depth(c)))

def under.whole(c: Cd.Code, +most: Nat, h: A.Under(c, most)) -> A.Under(Cd.Code.whole(c), most):
  match c:
    case Cd.Code.push{+f, _, +d}:
      (a, (b, e)) = h
      ((%Equal.sym(Nat, cost.whole2(f), C.Code.cost(f, False{}), cost.whole(f, False{})) : K.Yes(Nat.is_le(_, most)); a),
        (under.whole(f, most, b), under.whole(d, most, e)))
    case Cd.Code.clo{_, +f, _, +d}:
      (a, (b, e)) = h
      ((%Equal.sym(Nat, cost.whole2(f), C.Code.cost(f, False{}), cost.whole(f, False{})) : K.Yes(Nat.is_le(_, most)); a),
        (under.whole(f, most, b), under.whole(d, most, e)))
    case Cd.Code.exp{+f, _, +d}:
      (a, (b, e)) = h
      ((%Equal.sym(Nat, cost.whole2(f), C.Code.cost(f, False{}), cost.whole(f, False{})) : K.Yes(Nat.is_le(_, most)); a),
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

def plain.low(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def, +most: Nat, +hm: K.Yes(Nat.is_le(Nat.add(128n, C.Term.words(Pl.Def.term(d))), most))) ->
  A.Lows(Blocks(fd, s, sg, ns, d), most):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +takes = Nv.Term.is_fun(v)
      +g = Nv.Sig.of(takes, Nv.Term.arity(v))
      +c = Nv.Def.code.of(g, sg, k, v)
      Pr.side.low(s, Def.with(fd, c), Fc.Def.args(takes, v), ns, most, {\{False: _ => h2 => h2; \{True: \{Cd.Def.fun: _ => _ => +c2 => \{Tuple: a => b => ((%Equal.sym(Nat, cost.whole2(c2), C.Code.cost(c2, False{}), cost.whole(c2, False{})) : K.Yes(Nat.is_le(_, most)); a), under.whole(c2, most, b)); \{}}; \{Cd.Def.run: _ => +c2 => \{Tuple: a => b => ((%Equal.sym(Nat, cost.whole2(c2), C.Code.cost(c2, False{}), cost.whole(c2, False{})) : K.Yes(Nat.is_le(_, most)); a), under.whole(c2, most, b)); \{}}; \{}}}; \{}}} : @fd2: Bool -> @d2: Cd.Def -> @h2: Pr.Def.asks(d2, most) -> Pr.Def.asks(Def.with(fd2, d2), most)}(fd, c, Pr.def.asks(g, sg, k, v, most, hm)), Si.args.few(takes, v),
        L.le([C.Term.words(v), most], [L.F{L.P{L.C{128n}, L.V{0n}}, L.V{1n}}], L.C{76n}, L.V{1n}, (hm, {==})))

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

def code.only.whole(c: Cd.Code, +xs: Fn.Keys(), h: Ff.Code.only(c, xs)) -> only.whole(c, xs):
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
      ands.map(as, xs, Ff.p2.only(f, xs, d), K.P2(only.whole(f, xs), only.whole(d, xs)), h, +p => (code.only.whole(f, xs, K.p2.fst(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p)), code.only.whole(d, xs, K.p2.snd(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p))))
    case Cd.Code.clo{_, +f, +as, +d}:
      ands.map(as, xs, Ff.p2.only(f, xs, d), K.P2(only.whole(f, xs), only.whole(d, xs)), h, +p => (code.only.whole(f, xs, K.p2.fst(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p)), code.only.whole(d, xs, K.p2.snd(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p))))
    case Cd.Code.exp{+f, +as, +d}:
      ands.map(as, xs, Ff.p2.only(f, xs, d), K.P2(only.whole(f, xs), only.whole(d, xs)), h, +p => (code.only.whole(f, xs, K.p2.fst(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p)), code.only.whole(d, xs, K.p2.snd(Ff.Code.only(f, xs), Ff.Code.only(d, xs), p))))
    case Cd.Code.tup{_, +a, +b, +d}:
      and.map(a, xs, Ff.And(b, xs, Ff.Code.only(d, xs)), Ff.And(b, xs, only.whole(d, xs)), h, g => and.map(b, xs, Ff.Code.only(d, xs), only.whole(d, xs), g, z => code.only.whole(d, xs, z)))
    case Cd.Code.con{+a, +b, +d}:
      and.map(a, xs, Ff.And(b, xs, Ff.Code.only(d, xs)), Ff.And(b, xs, only.whole(d, xs)), h, g => and.map(b, xs, Ff.Code.only(d, xs), only.whole(d, xs), g, z => code.only.whole(d, xs, z)))
    case Cd.Code.pap{_, _, +a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), only.whole(d, xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.open{+a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), only.whole(d, xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.split{_, +a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), only.whole(d, xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.unpair{+a, +d}:
      (q, g) = h
      (q, and.map(a, xs, Ff.Code.only(d, xs), only.whole(d, xs), g, z => code.only.whole(d, xs, z)))
    case Cd.Code.data{+a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), only.whole(d, xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.rfl{+a, +d}:
      and.map(a, xs, Ff.Code.only(d, xs), only.whole(d, xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.cut{+as, +d}:
      ands.map(as, xs, Ff.Code.only(d, xs), only.whole(d, xs), h, z => code.only.whole(d, xs, z))
    case Cd.Code.mat{+a, +k, +x, +y}:
      -t1 = Ff.p2.only(x, xs, y)
      and.map(a, xs, K.P2(Fn.In(xs, k), t1), K.P2(Fn.In(xs, k), K.P2(only.whole(x, xs), only.whole(y, xs))), h,
        +p => (K.p2.fst(Fn.In(xs, k), t1, p),
          (code.only.whole(x, xs, K.p2.fst(Ff.Code.only(x, xs), Ff.Code.only(y, xs), K.p2.snd(Fn.In(xs, k), t1, p))),
           code.only.whole(y, xs, K.p2.snd(Ff.Code.only(x, xs), Ff.Code.only(y, xs), K.p2.snd(Fn.In(xs, k), t1, p))))))
    case Cd.Code.case{+a, +k, _, +x, +y}:
      -t4 = Ff.p2.only(x, xs, y)
      -t3 = Fs2.Arm.only(k, xs)
      -t2 = K.P2(t3, t4)
      and.map(a, xs, K.P2(Fn.In(xs, k), t2),
        K.P2(Fn.In(xs, k), K.P2(t3, K.P2(only.whole(x, xs), only.whole(y, xs)))), h,
        +p => (K.p2.fst(Fn.In(xs, k), t2, p),
          (K.p2.fst(t3, t4, K.p2.snd(Fn.In(xs, k), t2, p)),
            (code.only.whole(x, xs, K.p2.fst(Ff.Code.only(x, xs), Ff.Code.only(y, xs), K.p2.snd(t3, t4, K.p2.snd(Fn.In(xs, k), t2, p)))),
             code.only.whole(y, xs, K.p2.snd(Ff.Code.only(x, xs), Ff.Code.only(y, xs), K.p2.snd(t3, t4, K.p2.snd(Fn.In(xs, k), t2, p))))))))
    case Cd.Code.more{+a, +x, +y}:
      and.map(a, xs, Ff.p2.only(x, xs, y), K.P2(only.whole(x, xs), only.whole(y, xs)), h,
        +p => (code.only.whole(x, xs, K.p2.fst(Ff.Code.only(x, xs), Ff.Code.only(y, xs), p)), code.only.whole(y, xs, K.p2.snd(Ff.Code.only(x, xs), Ff.Code.only(y, xs), p))))
    case Cd.Code.stuck{}:
      Unit{}

def code.funs.whole(c: Cd.Code) -> {funs.whole(c) == Ff.Code.funs(c) : Nat}:
  match c:
    case Cd.Code.push{+f, _, +d}:
      %Equal.sym(Nat, funs.whole(f), Ff.Code.funs(f), code.funs.whole(f)) : {1n+Nat.add(_, funs.whole(d)) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      %Equal.sym(Nat, funs.whole(d), Ff.Code.funs(d), code.funs.whole(d)) : {1n+Nat.add(Ff.Code.funs(f), _) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      {==}
    case Cd.Code.clo{_, +f, _, +d}:
      %Equal.sym(Nat, funs.whole(f), Ff.Code.funs(f), code.funs.whole(f)) : {1n+Nat.add(_, funs.whole(d)) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      %Equal.sym(Nat, funs.whole(d), Ff.Code.funs(d), code.funs.whole(d)) : {1n+Nat.add(Ff.Code.funs(f), _) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      {==}
    case Cd.Code.exp{+f, _, +d}:
      %Equal.sym(Nat, funs.whole(f), Ff.Code.funs(f), code.funs.whole(f)) : {1n+Nat.add(_, funs.whole(d)) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
      %Equal.sym(Nat, funs.whole(d), Ff.Code.funs(d), code.funs.whole(d)) : {1n+Nat.add(Ff.Code.funs(f), _) == 1n+Nat.add(Ff.Code.funs(f), Ff.Code.funs(d)) : Nat}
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
      %Equal.sym(Nat, funs.whole(x), Ff.Code.funs(x), code.funs.whole(x)) : {Nat.add(_, funs.whole(y)) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      %Equal.sym(Nat, funs.whole(y), Ff.Code.funs(y), code.funs.whole(y)) : {Nat.add(Ff.Code.funs(x), _) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      {==}
    case Cd.Code.case{_, _, _, +x, +y}:
      %Equal.sym(Nat, funs.whole(x), Ff.Code.funs(x), code.funs.whole(x)) : {Nat.add(_, funs.whole(y)) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      %Equal.sym(Nat, funs.whole(y), Ff.Code.funs(y), code.funs.whole(y)) : {Nat.add(Ff.Code.funs(x), _) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      {==}
    case Cd.Code.more{_, +x, +y}:
      %Equal.sym(Nat, funs.whole(x), Ff.Code.funs(x), code.funs.whole(x)) : {Nat.add(_, funs.whole(y)) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
      %Equal.sym(Nat, funs.whole(y), Ff.Code.funs(y), code.funs.whole(y)) : {Nat.add(Ff.Code.funs(x), _) == Nat.add(Ff.Code.funs(x), Ff.Code.funs(y)) : Nat}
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

# Weight (bytes load)
# -------------------

def lit.cost.whole(v: Cd.Val, +r: Nat, +o: Nat) -> {By.Lit.cost(Cd.Val.whole(v), r, o) == By.Lit.cost(v, r, o) : Nat}:
  match v:
    case Cd.Val.tup{_, +a, +b}:
      +p = Nat.add(53n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o)))
      -t1 = Nat.add(p, Nat.add(By.Lit.cost(a, r, o), By.Lit.cost(b, r, o)))
      %Equal.sym(Nat, By.Lit.cost(Cd.Val.whole(a), r, o), By.Lit.cost(a, r, o), lit.cost.whole(a, r, o)) : {Nat.add(p, Nat.add(_, By.Lit.cost(Cd.Val.whole(b), r, o))) == t1 : Nat}
      %Equal.sym(Nat, By.Lit.cost(Cd.Val.whole(b), r, o), By.Lit.cost(b, r, o), lit.cost.whole(b, r, o)) : {Nat.add(p, Nat.add(By.Lit.cost(a, r, o), _)) == t1 : Nat}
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

def block.cost.c1(c: Cd.Code, +a1: Cd.Atom, +a2: Cd.Atom, +env: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat) ->
  {By.Block.cost(Cd.Code.whole(Cd.Code.con{a1, a2, c}), env, nw, k, x, m, y) == By.Block.cost(Cd.Code.con{a1, a2, c}, env, nw, k, x, m, y) : Nat}:
  match c:
    case Cd.Code.con{+a3, +a4, +d}:
      match d:
        case Cd.Code.cut{+as, +d2}:
          match d2:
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
      +t1 = By.Know.loc(r)
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, w), z))), f(t1, t1, False{}), g(t1, t1, False{}), h(t1, t1, False{}))
    case By.Know.lab{}:
      +t2 = By.Know.loc(r)
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(t2, t2, False{}), g(t2, t2, False{}), h(t2, t2, False{}))
    case By.Know.nil{}:
      +t3 = By.Know.loc(r)
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(t3, t3, False{}), g(t3, t3, False{}), h(t3, t3, False{}))
    case By.Know.imm{}:
      +t4 = By.Know.loc(r)
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, 8n), z))), f(t4, t4, False{}), g(t4, t4, False{}), h(t4, t4, False{}))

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
      -t3 = Cd.Code.whole(d)
      -t2 = Cd.Code.whole(f)
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +x1 = By.Code.cost(f, 1n, 2n, fe, 6n, False{})
      +x2 = By.Code.cost(f, 2n, 3n, fe, 6n, False{})
      +x3 = By.Code.cost(f, 5n, 5n, fe, 6n, False{})
      -t1 = Nat.add(Te3.add.of2(r, o), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), By.Code.cost(d, r, o, env, 1n+r, True{})))))
      +p = Nat.add(Te3.add.of2(r, o), Nat.add(k, By.Caps.cost(xs, r, o)))
      %Equal.sym(Nat, By.Code.cost(t2, 1n, 2n, fe, 6n, False{}), x1, bytes.cost.whole(f, 1n, 2n, fe, 6n, False{})) :
        {Nat.add(Te3.add.of2(r, o), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(t2, fe, 2n, 6n, _, By.Code.cost(t2, 2n, 3n, fe, 6n, False{}), By.Code.cost(t2, 5n, 5n, fe, 6n, False{})), By.Code.cost(t3, r, o, env, 1n+r, True{}))))) ==
         t1 : Nat}
      %Equal.sym(Nat, By.Code.cost(t2, 2n, 3n, fe, 6n, False{}), x2, bytes.cost.whole(f, 2n, 3n, fe, 6n, False{})) :
        {Nat.add(Te3.add.of2(r, o), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(t2, fe, 2n, 6n, x1, _, By.Code.cost(t2, 5n, 5n, fe, 6n, False{})), By.Code.cost(t3, r, o, env, 1n+r, True{}))))) ==
         t1 : Nat}
      %Equal.sym(Nat, By.Code.cost(t2, 5n, 5n, fe, 6n, False{}), x3, bytes.cost.whole(f, 5n, 5n, fe, 6n, False{})) :
        {Nat.add(Te3.add.of2(r, o), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(t2, fe, 2n, 6n, x1, x2, _), By.Code.cost(t3, r, o, env, 1n+r, True{}))))) ==
         t1 : Nat}
      %Equal.sym(Nat, By.Block.cost(t2, fe, 2n, 6n, x1, x2, x3), By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), block.cost.whole(f, fe, 2n, 6n, x1, x2, x3)) :
        {Nat.add(Te3.add.of2(r, o), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(_, By.Code.cost(t3, r, o, env, 1n+r, True{}))))) ==
         t1 : Nat}
      %Equal.sym(Nat, By.Code.cost(t3, r, o, env, 1n+r, True{}), By.Code.cost(d, r, o, env, 1n+r, True{}), bytes.cost.whole(d, r, o, env, 1n+r, True{})) :
        {Nat.add(Te3.add.of2(r, o), Nat.add(k, Nat.add(By.Caps.cost(xs, r, o), Nat.add(By.Block.cost(f, fe, 2n, 6n, x1, x2, x3), _)))) ==
         t1 : Nat}
      {==}
    case Cd.Code.clo{+q, +f, +as, +d}:
      -t5 = Cd.Code.whole(f)
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +n = By.Caps.count(xs)
      +x1 = By.cost.of2(f, fe)
      +x2 = By.cost.of3(f, fe)
      +x3 = By.cost.of4(f, fe)
      -t4 = Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), By.cost.with(d, r, o, env, n, k, late)))
      %Equal.sym(Nat, By.Code.cost(t5, 1n, 2n, fe, 2n, False{}), x1, bytes.cost.whole(f, 1n, 2n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(t5, fe, By.Fun.words(q), 2n, _, By.Code.cost(t5, 2n, 3n, fe, 2n, False{}), cost.whole4(f, fe)), cost.with(d, r, o, env, n, k, late))) ==
         t4 : Nat}
      %Equal.sym(Nat, By.Code.cost(t5, 2n, 3n, fe, 2n, False{}), x2, bytes.cost.whole(f, 2n, 3n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(t5, fe, By.Fun.words(q), 2n, x1, _, cost.whole4(f, fe)), cost.with(d, r, o, env, n, k, late))) ==
         t4 : Nat}
      %Equal.sym(Nat, cost.whole4(f, fe), x3, bytes.cost.whole(f, 5n, 5n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(t5, fe, By.Fun.words(q), 2n, x1, x2, _), cost.with(d, r, o, env, n, k, late))) ==
         t4 : Nat}
      %Equal.sym(Nat, By.Block.cost(t5, fe, By.Fun.words(q), 2n, x1, x2, x3), By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), block.cost.whole(f, fe, By.Fun.words(q), 2n, x1, x2, x3)) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(_, cost.with(d, r, o, env, n, k, late))) ==
         t4 : Nat}
      %Equal.sym(Nat, cost.with(d, r, o, env, n, k, late), By.cost.with(d, r, o, env, n, k, late), bytes.cost.whole(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, x1, x2, x3), _)) ==
         t4 : Nat}
      {==}
    case Cd.Code.exp{+f, +as, +d}:
      -t7 = Cd.Code.whole(f)
      +xs = By.Atoms.know(as, env)
      +fe = By.Caps.know(xs, Nil{})
      +n = By.Caps.count(xs)
      +x1 = By.cost.of2(f, fe)
      +x2 = By.cost.of3(f, fe)
      +x3 = By.cost.of4(f, fe)
      -t6 = Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), By.cost.with(d, r, o, env, n, k, late)))
      %Equal.sym(Nat, By.Code.cost(t7, 1n, 2n, fe, 2n, False{}), x1, bytes.cost.whole(f, 1n, 2n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(t7, fe, 2n, 2n, _, By.Code.cost(t7, 2n, 3n, fe, 2n, False{}), cost.whole4(f, fe)), cost.with(d, r, o, env, n, k, late))) ==
         t6 : Nat}
      %Equal.sym(Nat, By.Code.cost(t7, 2n, 3n, fe, 2n, False{}), x2, bytes.cost.whole(f, 2n, 3n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(t7, fe, 2n, 2n, x1, _, cost.whole4(f, fe)), cost.with(d, r, o, env, n, k, late))) ==
         t6 : Nat}
      %Equal.sym(Nat, cost.whole4(f, fe), x3, bytes.cost.whole(f, 5n, 5n, fe, 2n, False{})) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(t7, fe, 2n, 2n, x1, x2, _), cost.with(d, r, o, env, n, k, late))) ==
         t6 : Nat}
      %Equal.sym(Nat, By.Block.cost(t7, fe, 2n, 2n, x1, x2, x3), By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), block.cost.whole(f, fe, 2n, 2n, x1, x2, x3)) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(_, cost.with(d, r, o, env, n, k, late))) ==
         t6 : Nat}
      %Equal.sym(Nat, cost.with(d, r, o, env, n, k, late), By.cost.with(d, r, o, env, n, k, late), bytes.cost.whole(d, r, o, By.Env.with(env, [By.Hold.know(n, r)]), k, By.Hold.late(n, late))) :
        {Nat.add(By.Hold.cost(n, r, o, xs), Nat.add(By.Block.cost(f, fe, 2n, 2n, x1, x2, x3), _)) ==
         t6 : Nat}
      {==}
    case Cd.Code.pap{_, _, +a, +d}:
      +t8 = By.Env.with(env, [By.Know.loc(r)])
      Equal.cong(Nat, Nat, z => Nat.add(Te3.add.of2(r, o), Nat.add(By.Atom.price(a, env, r), z)),
        By.Code.cost(Cd.Code.whole(d), r, o, t8, k, True{}), By.Code.cost(d, r, o, t8, k, True{}),
        bytes.cost.whole(d, r, o, t8, k, True{}))
    case Cd.Code.tup{_, +a, +b, +d}:
      +t9 = By.Env.with(env, [By.Know.loc(r)])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(37n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(By.Atom.price(a, env, r), Nat.add(By.Atom.price(b, env, r), z))),
        By.Code.cost(Cd.Code.whole(d), r, o, t9, k, True{}), By.Code.cost(d, r, o, t9, k, True{}),
        bytes.cost.whole(d, r, o, t9, k, True{}))
    case Cd.Code.con{+a, +b, +d}:
      +env2 = By.Env.with(env, [By.list.know(a, env, b)])
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(6n, Nat.mul(2n, r)), Nat.add(By.Late(late, r, o), Nat.add(By.Atom.price(a, env, r), Nat.add(By.Atom.price(b, env, r), z)))),
        By.Code.cost(Cd.Code.whole(d), r, o, env2, k, False{}), By.Code.cost(d, r, o, env2, k, False{}), bytes.cost.whole(d, r, o, env2, k, False{}))
    case Cd.Code.open{+a, +d}:
      open.cost.cong(By.Atom.know(a, env), r, o, late, x => y => l => By.Code.cost(Cd.Code.whole(d), r, o, By.Env.with(env, [x, y]), k, l), x => y => l => By.Code.cost(d, r, o, By.Env.with(env, [x, y]), k, l),
        x => y => l => bytes.cost.whole(d, r, o, By.Env.with(env, [x, y]), k, l))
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
      -t10 = By.Atom.know(a, env)
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(h), r, o, env, k, late), By.Code.cost(h, r, o, env, k, late), bytes.cost.whole(h, r, o, env, k, late)) :
        {By.Mat.cost(t10, r, o, late, _, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late)) == By.Mat.cost(t10, r, o, late, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late), By.Code.cost(m, r, o, env, k, late), bytes.cost.whole(m, r, o, env, k, late)) :
        {By.Mat.cost(t10, r, o, late, By.Code.cost(h, r, o, env, k, late), _) == By.Mat.cost(t10, r, o, late, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      {==}
    case Cd.Code.more{+a, +h, +m}:
      -t11 = By.Atom.know(a, env)
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(h), r, o, env, k, late), By.Code.cost(h, r, o, env, k, late), bytes.cost.whole(h, r, o, env, k, late)) :
        {By.More.cost(t11, r, _, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late)) == By.More.cost(t11, r, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(m), r, o, env, k, late), By.Code.cost(m, r, o, env, k, late), bytes.cost.whole(m, r, o, env, k, late)) :
        {By.More.cost(t11, r, By.Code.cost(h, r, o, env, k, late), _) == By.More.cost(t11, r, By.Code.cost(h, r, o, env, k, late), By.Code.cost(m, r, o, env, k, late)) : Nat}
      {==}
    case Cd.Code.case{+a, +j, +n, +h, +m}:
      +t13 = Nt.Special.of(j)
      +env2 = By.Env.with(env, By.Loads.know(n, r))
      -t12 = Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(t13, n, r), By.cost.named(j)), Nat.add(By.Code.cost(h, r, o, env2, k, False{}), By.Code.cost(m, r, o, env, k, False{})))))
      +p = Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(By.Fields.cost(t13, n, r), By.cost.named(j))))
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(h), r, o, env2, k, False{}), By.Code.cost(h, r, o, env2, k, False{}), bytes.cost.whole(h, r, o, env2, k, False{})) :
        {Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(t13, n, r), By.cost.named(j)), Nat.add(_, By.Code.cost(Cd.Code.whole(m), r, o, env, k, False{}))))) ==
         t12 : Nat}
      %Equal.sym(Nat, By.Code.cost(Cd.Code.whole(m), r, o, env, k, False{}), By.Code.cost(m, r, o, env, k, False{}), bytes.cost.whole(m, r, o, env, k, False{})) :
        {Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, By.Atom.price(a, env, r)), Nat.add(Nat.add(By.Fields.cost(t13, n, r), By.cost.named(j)), Nat.add(By.Code.cost(h, r, o, env2, k, False{}), _)))) ==
         t12 : Nat}
      {==}
    case Cd.Code.cut{+as, +d}:
      bytes.cost.whole(d, r, o, By.Atoms.know(as, env), k, late)

def main.cost.whole(+c: Cd.Code, +x: By.Know, +nw: Nat) -> {By.Main.cost(Cd.Code.whole(c), x, nw) == By.Main.cost(c, x, nw) : Nat}:
  -t1 = Cd.Code.whole(c)
  +env = {[x] : List<&2, By.Know>}
  +x1 = By.cost.of2(c, env)
  +x2 = By.cost.of3(c, env)
  +x3 = By.cost.of4(c, env)
  %Equal.sym(Nat, By.Code.cost(t1, 1n, 2n, env, 2n, False{}), x1, bytes.cost.whole(c, 1n, 2n, env, 2n, False{})) :
    {By.Block.cost(t1, env, nw, 2n, _, By.Code.cost(t1, 2n, 3n, env, 2n, False{}), cost.whole4(c, env)) == By.Block.cost(c, env, nw, 2n, x1, x2, x3) : Nat}
  %Equal.sym(Nat, By.Code.cost(t1, 2n, 3n, env, 2n, False{}), x2, bytes.cost.whole(c, 2n, 3n, env, 2n, False{})) :
    {By.Block.cost(t1, env, nw, 2n, x1, _, cost.whole4(c, env)) == By.Block.cost(c, env, nw, 2n, x1, x2, x3) : Nat}
  %Equal.sym(Nat, cost.whole4(c, env), x3, bytes.cost.whole(c, 5n, 5n, env, 2n, False{})) :
    {By.Block.cost(t1, env, nw, 2n, x1, x2, _) == By.Block.cost(c, env, nw, 2n, x1, x2, x3) : Nat}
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
      %saves.whole(d) : {Nat.max(1n, By.Code.saves(Cd.Code.whole(d))) == Nat.max(1n, _) : Nat}
      {==}
    case Cd.Code.clo{_, _, _, +d}:
      %saves.whole(d) : {Nat.max(1n, By.Code.saves(Cd.Code.whole(d))) == Nat.max(1n, _) : Nat}
      {==}
    case Cd.Code.exp{_, _, +d}:
      %saves.whole(d) : {Nat.max(1n, By.Code.saves(Cd.Code.whole(d))) == Nat.max(1n, _) : Nat}
      {==}
    case Cd.Code.cut{_, +d}:
      saves.whole(d)
    case Cd.Code.data{_, +d}:
      %saves.whole(d) : {1n+By.Code.saves(Cd.Code.whole(d)) == 1n+_ : Nat}
      {==}
    case Cd.Code.rfl{_, +d}:
      %saves.whole(d) : {1n+By.Code.saves(Cd.Code.whole(d)) == 1n+_ : Nat}
      {==}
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
      ((a, (%Equal.sym(Nat, By.Code.saves(Cd.Code.whole(d)), By.Code.saves(d), saves.whole(d)) : K.Yes(Nat.is_lt(_, 4n)); b)), (slim.whole(f, e), slim.whole(d, g)))
    case Cd.Code.clo{_, +f, _, +d}:
      ((a, b), e) = h
      ((a, (%Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : K.Yes(_); b)), slim.whole(f, e))
    case Cd.Code.exp{+f, _, +d}:
      ((a, b), e) = h
      ((a, (%Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : K.Yes(_); b)), slim.whole(f, e))
    case Cd.Code.tup{_, _, _, +d}:
      %Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : K.Yes(_)
      h
    case Cd.Code.pap{_, _, _, +d}:
      %Equal.sym(Bool, By.Code.is_ret(Cd.Code.whole(d)), By.Code.is_ret(d), is_ret.whole(d)) : K.Yes(_)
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
