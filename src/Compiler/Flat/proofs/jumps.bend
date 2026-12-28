# flat: each jump goes to a block that takes so many values
# =========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ./plain.bend as Pl
import ./spec.bend as Sp
import ./good.bend as G
import ./calm.bend as C
import ./sides.bend as S

def Sigs() -> Data:
  Nm.Trie<Nv.Sig>

def Infos() -> Data:
  Nm.Trie<Fc.Info>

# The jumps of good blocks
# ------------------------

# a jump that is known without the def's own blocks is known with them
def up.rt(u: Nat, -n: Nat, -cs: List<&2, Fl.Block>, -sg: Sigs(), -ns: Infos(), h: G.Ok(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{u}, n}, Nil{}, sg, ns))) -> G.Ok(Pl.Jump.is_known(Pl.Jump{Nt.Fn.rt{u}, n}, cs, sg, ns)):
  match u:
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
      h
    case 33n:
      h
    case 34n:
      h
    case 35n:
      h
    case 36n:
      h
    case 37n:
      h
    case 38n:
      h
    case 39n:
      h
    case 40n:
      h
    case 41n:
      h
    case 42n:
      h
    case 43n:
      h
    case 44n:
      h
    case 45n:
      h
    case 46n:
      h
    case 47n:
      h
    case 48n:
      h
    case 49n:
      h
    case 50n:
      h
    case 51n:
      h
    case 52n:
      h
    case 53n:
      h
    case 54n:
      h
    case 55n:
      h
    case 56n:
      h
    case 57n:
      h
    case 58n:
      h
    case 59n:
      h
    case 60n:
      h
    case 61n:
      h
    case 62n:
      h
    case 63n:
      h
    case 64n:
      h
    case 65n:
      h
    case 66n:
      h
    case 67n:
      h
    case 68n+_:
      h

def up(f: Nt.Fn, +n: Nat, +cs: List<&2, Fl.Block>, -sg: Sigs(), -ns: Infos(), h: G.Ok(Pl.Jump.is_known(Pl.Jump{f, n}, Nil{}, sg, ns))) -> G.Ok(Pl.Jump.is_known(Pl.Jump{f, n}, cs, sg, ns)):
  match f:
    case Nt.Fn.def{Nt.Side.call{}, +k, 0n}:
      G.or.r(Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.call(k)), n), Bool.or(Pl.Info.takes(Nm.Trie.get(Fc.Info, k, ns), n) && Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), Nat.is_eq(n, 0n) && Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, sg))), h)
    case Nt.Fn.def{Nt.Side.call{}, +k, 1n+(+u)}:
      K.ff(G.Ok(Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.def{Nt.Side.call{}, k, 1n+u}), n)), h)
    case Nt.Fn.def{Nt.Side.tree{}, _, 0n}:
      h
    case Nt.Fn.def{Nt.Side.tree{}, +k, 1n+(+u)}:
      K.ff(G.Ok(Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.def{Nt.Side.tree{}, k, 1n+u}), n)), h)
    case Nt.Fn.def{Nt.Side.value{}, +k, +u}:
      K.ff(G.Ok(Fs.Block.takes(Fl.Block.find(cs, Nt.Fn.def{Nt.Side.value{}, k, u}), n)), h)
    case Nt.Fn.rt{+u}:
      up.rt(u, n, cs, sg, ns, h)

# the jumps of good code, before the known ones js
def code.known(c: Fl.Code, +js: List<&2, Pl.Jump>, +cs: List<&2, Fl.Block>, +sg: Sigs(), +ns: Infos(), h: G.Good(c, G.Sigs{False{}, sg}, ns), g: G.Ok(Pl.Jumps.are_known(js, cs, sg, ns))) -> G.Ok(Pl.Jumps.are_known(Pl.Code.jumps(c, js), cs, sg, ns)):
  match c:
    case Fl.Code.op{_, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.push{_, _, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.open{_, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.split{_, _, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.unpair{_, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.pair{_, _, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.data{_, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.rfl{_, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.norm{_, +d}:
      (_, i) = h
      code.known(d, js, cs, sg, ns, i, g)
    case Fl.Code.mat{_, _, +x, +y}:
      (_, h2) = h
      (i, j) = h2
      code.known(x, Pl.Code.jumps(y, js), cs, sg, ns, i, code.known(y, js, cs, sg, ns, j, g))
    case Fl.Code.more{_, +x, +y}:
      (_, h2) = h
      (i, j) = h2
      code.known(x, Pl.Code.jumps(y, js), cs, sg, ns, i, code.known(y, js, cs, sg, ns, j, g))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      (_, h2) = h
      (i, h3) = h2
      (j, k) = h3
      code.known(x, Pl.Code.jumps(o, Pl.Code.jumps(y, js)), cs, sg, ns, i, code.known(o, Pl.Code.jumps(y, js), cs, sg, ns, j, code.known(y, js, cs, sg, ns, k, g)))
    case Fl.Code.num{+t, +a, +x, +y}:
      K.ff(G.Ok(Pl.Jumps.are_known(Pl.Code.jumps(Fl.Code.num{t, a, x, y}, js), cs, sg, ns)), h)
    case Fl.Code.test{+r, +a, +b, +x, +y}:
      K.ff(G.Ok(Pl.Jumps.are_known(Pl.Code.jumps(Fl.Code.test{r, a, b, x, y}, js), cs, sg, ns)), h)
    case Fl.Code.len{+za, +zx, +zy}:
      K.ff(G.Ok(Pl.Jumps.are_known(Pl.Code.jumps(Fl.Code.len{za, zx, zy}, js), cs, sg, ns)), h)
    case Fl.Code.at{+za, +zv, +zi, +zx, +zy}:
      K.ff(G.Ok(Pl.Jumps.are_known(Pl.Code.jumps(Fl.Code.at{za, zv, zi, zx, zy}, js), cs, sg, ns)), h)
    case Fl.Code.put{+za, +zv, +zi, +zw, +zx, +zy}:
      K.ff(G.Ok(Pl.Jumps.are_known(Pl.Code.jumps(Fl.Code.put{za, zv, zi, zw, zx, zy}, js), cs, sg, ns)), h)
    case Fl.Code.jump{+f, +as}:
      (_, k) = h
      +n = List.length(&2, Fl.Atom, as)
      K.and.i(Pl.Jump.is_known(Pl.Jump{f, n}, cs, sg, ns), Pl.Jumps.are_known(js, cs, sg, ns), up(f, n, cs, sg, ns, k), g)
    case Fl.Code.ret{_}:
      g
    case Fl.Code.eval{_}:
      g
    case Fl.Code.app{_, _, _}:
      g
    case Fl.Code.apply{_, _, _}:
      g
    case Fl.Code.min{_, _}:
      g
    case Fl.Code.stuck{}:
      g

def blocks.known(bs: List<&2, Fl.Block>, +cs: List<&2, Fl.Block>, +sg: Sigs(), +ns: Infos(), h: G.Goods(bs, G.Sigs{False{}, sg}, ns)) -> G.Ok(Pl.Jumps.are_known(Pl.Blocks.jumps(bs), cs, sg, ns)):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      (h2, i) = h
      (_, j) = h2
      code.known(c, Pl.Blocks.jumps(rest), cs, sg, ns, j, blocks.known(rest, cs, sg, ns, i))

# The def itself
# --------------

# the def k of the signature g is a function when its code is one
def self.known(g: Nv.Sig, -sg: Sigs(), +k: List<&2, Word(8n)>, -v: Bk.Term, +e: {Nm.Trie.get(Nv.Sig, k, sg) == Some{g} : Maybe<&2, Nv.Sig>}) -> S.Self(Nv.Def.code.of(g, sg, k, v), G.Sigs{False{}, sg}):
  match g:
    case Nv.Sig.fun{+n}:
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Some{Nv.Sig.fun{n}}, e) : G.Ok(Pl.Sig.is_fun(_))
      {==}
    case Nv.Sig.run{}:
      {==}

# its values call it with the arguments ds, as many as its calls take
def last.fun(s: Nt.Side, ds: List<&2, Bool>, +n: Nat, +sg: Sigs(), +ns: Infos(), +k: List<&2, Word(8n)>, -v: Bk.Term, f: G.Fun(k, G.Sigs{False{}, sg}), h: G.Ok(Pl.Own.takes(s, Nm.Trie.get(Fc.Info, k, ns), List.length(&2, Bool, ds)))) ->
  S.Last(s, ds, Nv.Def.code.of(Nv.Sig.fun{n}, sg, k, v), G.Sigs{False{}, sg}, ns):
  match s ds:
    case Nt.Side.value{} Con{_, +rest}:
      G.known.call(k, 1n+List.length(&2, Bool, rest), G.Sigs{False{}, sg}, ns, h, f)
    case Nt.Side.value{} Nil{}:
      {==}
    case Nt.Side.call{} _:
      {==}
    case Nt.Side.tree{} _:
      {==}

def last.known(takes: Bool, n: Maybe<&2, Nat>, +s: Nt.Side, +sg: Sigs(), +ns: Infos(), +k: List<&2, Word(8n)>, +v: Bk.Term, +e: {Nm.Trie.get(Nv.Sig, k, sg) == Some{Nv.Sig.of(takes, n)} : Maybe<&2, Nv.Sig>},
  h: G.Ok(Pl.Own.takes(s, Nm.Trie.get(Fc.Info, k, ns), List.length(&2, Bool, Fc.Def.args(takes, v))))) -> S.Last(s, Fc.Def.args(takes, v), Nv.Def.code.of(Nv.Sig.of(takes, n), sg, k, v), G.Sigs{False{}, sg}, ns):
  match takes n:
    case True{} Some{1n+(+m)}:
      +i = Nat.min(1n+m, Nv.Sig.limit())
      last.fun(s, Fc.Def.args(True{}, v), i, sg, ns, k, v, self.known(Nv.Sig.fun{i}, sg, k, v, e), h)
    case True{} Some{0n}:
      last.fun(s, Fc.Def.args(True{}, v), 1n, sg, ns, k, v, self.known(Nv.Sig.fun{1n}, sg, k, v, e), h)
    case True{} None{}:
      last.fun(s, Fc.Def.args(True{}, v), 1n, sg, ns, k, v, self.known(Nv.Sig.fun{1n}, sg, k, v, e), h)
    case False{} _:
      S.last.run(s, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v), G.Sigs{False{}, sg}, ns)

def Sp.jumps(s, sg, ns, d, own, args):
  match d:
    case Bk.Def{+k, +T, +v, +x}:
      +takes = Nv.Term.is_fun(v)
      +n = Nv.Term.arity(v)
      +g = Nv.Sig.of(takes, n)
      +e = Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([Bk.Def{k, T, v, x}])), Some{g}, own, Np.get.same(Nv.Sig, k, Some{g}, Nm.Trie.empty{}))
      +bs = Pl.Plain.blocks(s, sg, ns, Bk.Def{k, T, v, x})
      blocks.known(bs, bs, sg, ns, S.side.good(s, Nv.Def.code.of(g, sg, k, v), Fc.Def.args(takes, v), G.Sigs{False{}, sg}, ns, C.def.of(False{}, g, sg, k, v), self.known(g, sg, k, v, e), S.args.few(takes, v), last.known(takes, n, s, sg, ns, k, v, e, args)))
