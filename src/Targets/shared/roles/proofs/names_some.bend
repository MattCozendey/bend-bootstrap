# roles: a program has a label
# ============================
#
# The names of a program have those that each one can have, so there is a function for the first labels (block.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Names/impl.bend as Nn
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../names.bend as Nm
import ./names_spec.bend as Ns

def Keys() -> Data:
  Nn.Trie<Unit>

def Names() -> Data:
  List<&2, Nm.Name()>

def has(t: Keys()) -> Bool:
  match t:
    case Nn.Trie.empty{}:
      False{}
    case Nn.Trie.node{_, _, Some{_}, _, _}:
      True{}
    case Nn.Trie.node{_, _, None{}, lo, hi}:
      Bool.or(has(lo), has(hi))

def Has(t: Keys()) -> Data:
  {has(t) == True{} : Bool}

def Has.node(+i: U32, +k: Nm.Name(), v: Maybe<&2, Unit>, +lo: Keys(), +hi: Keys(), h: Has(Nn.Trie.node{i, k, None{}, lo, hi})) -> Has(Nn.Trie.node{i, k, v, lo, hi}):
  match v:
    case None{}:
      h
    case Some{_}:
      {==}

def put.if(a: Bool, z: Bool, -x: Unit -> Keys(), -y: Unit -> Keys(), -w: Unit -> Keys(), hx: Has(x(Unit{})), hy: Has(y(Unit{})), hw: Has(w(Unit{}))) -> Has(Nn.Put.if(Unit, a, z, x, y, w)):
  match a z:
    case True{} True{}:
      hx
    case True{} False{}:
      hx
    case False{} True{}:
      hy
    case False{} False{}:
      hw

def or.r(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.l(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a h:
    case True{} _:
      {==}
    case False{} h:
      K.ff({Bool.or(False{}, b) == True{} : Bool}, h)

def put(t: Keys(), +b: U32, +h: U32, +k: Nm.Name()) -> Has(Nn.Trie.put(Unit, t, b, h, k, Some{Unit{}})):
  match t:
    case Nn.Trie.empty{}:
      {==}
    case Nn.Trie.node{+i, +j, +u, +lo, +hi}:
      +v = {Some{Unit{}} : Maybe<&2, Unit>}
      +l = Nn.Trie.put(Unit, lo, U32.shr(b), h, k, v)
      +r = Nn.Trie.put(Unit, hi, U32.shr(b), h, k, v)
      put.if(Nn.Node.has(i, j, h, k), Nn.Bit.is_zero(b), x => Nn.Trie.node{i, j, v, lo, hi}, x => Nn.Trie.node{i, j, u, l, hi}, x => Nn.Trie.node{i, j, u, lo, r},
        {==}, Has.node(i, j, u, l, hi, or.l(has(l), has(hi), put(lo, U32.shr(b), h, k))), Has.node(i, j, u, lo, r, or.r(has(lo), has(r), put(hi, U32.shr(b), h, k))))

def add(+k: Nm.Name(), +s: Keys()) -> Has(Nm.Keys.add(k, s)):
  put(s, Nn.Name.hash(k), Nn.Name.hash(k), k)

# Blocks
# ------

def val(v: Fl.Val, +s: Keys(), w: Has(s)) -> Has(Nm.Val.labels(v, s)):
  match v:
    case Fl.Val.lab{+k}:
      add(k, s)
    case Fl.Val.odd{+k}:
      add(k, s)
    case Fl.Val.ctor{+k, +vs}:
      val(vs, Nm.Keys.add(k, s), add(k, s))
    case Fl.Val.tup{_, +a, +b}:
      val(b, Nm.Val.labels(a, s), val(a, s, w))
    case Fl.Val.con{+a, +b}:
      val(b, Nm.Val.labels(a, s), val(a, s, w))
    case Fl.Val.fun{_, +vs}:
      val(vs, s, w)
    case Fl.Val.exp{_, +vs}:
      val(vs, s, w)
    case Fl.Val.rfl{}:
      w
    case Fl.Val.opq{}:
      w
    case Fl.Val.nat{_}:
      w
    case Fl.Val.u32{_}:
      w
    case Fl.Val.word{_, _}:
      w
    case Fl.Val.nil{}:
      w

def atom(a: Fl.Atom, +s: Keys(), w: Has(s)) -> Has(Nm.Atom.labels(a, s)):
  match a:
    case Fl.Atom.imm{+v}:
      val(v, s, w)
    case Fl.Atom.loc{_}:
      w

def atoms(as: List<&2, Fl.Atom>, +s: Keys(), w: Has(s)) -> Has(Nm.Atoms.labels(as, s)):
  match as:
    case Nil{}:
      w
    case Con{+a, +rest}:
      atoms(rest, Nm.Atom.labels(a, s), atom(a, s, w))

def op(o: Fl.Op, +s: Keys(), w: Has(s)) -> Has(Nm.Op.labels(o, s)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      atoms({[a, b] : List<&2, Fl.Atom>}, s, w)
    case Fl.Op.con{+a, +b}:
      atoms({[a, b] : List<&2, Fl.Atom>}, s, w)
    case Fl.Op.ctor{+k, +as}:
      atoms(as, Nm.Keys.add(k, s), add(k, s))
    case Fl.Op.fun{_, +as}:
      atoms(as, s, w)
    case Fl.Op.exp{_, +as}:
      atoms(as, s, w)
    case Fl.Op.prim{_, +a, +b}:
      atoms({[a, b] : List<&2, Fl.Atom>}, s, w)
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      atoms({[a, b, x, y] : List<&2, Fl.Atom>}, s, w)
    case Fl.Op.whole{+x}:
      atom(x, s, w)

def code(c: Fl.Code, +s: Keys(), w: Has(s)) -> Has(Nm.Code.labels(c, s)):
  match c:
    case Fl.Code.op{+o, +d}:
      code(d, Nm.Op.labels(o, s), op(o, s, w))
    case Fl.Code.push{_, +as, +d}:
      code(d, Nm.Atoms.labels(as, s), atoms(as, s, w))
    case Fl.Code.open{+a, +d}:
      code(d, Nm.Atom.labels(a, s), atom(a, s, w))
    case Fl.Code.split{_, +a, +d}:
      code(d, Nm.Atom.labels(a, s), atom(a, s, w))
    case Fl.Code.unpair{+a, +d}:
      code(d, Nm.Atom.labels(a, s), atom(a, s, w))
    case Fl.Code.pair{_, +a, +d}:
      code(d, Nm.Atom.labels(a, s), atom(a, s, w))
    case Fl.Code.data{+a, +d}:
      code(d, Nm.Atom.labels(a, s), atom(a, s, w))
    case Fl.Code.rfl{+a, +d}:
      code(d, Nm.Atom.labels(a, s), atom(a, s, w))
    case Fl.Code.norm{+a, +d}:
      code(d, Nm.Atom.labels(a, s), atom(a, s, w))
    case Fl.Code.mat{+a, +k, +h, +m}:
      code(m, Nm.Code.labels(h, Nm.Atom.labels(a, Nm.Keys.add(k, s))), code(h, Nm.Atom.labels(a, Nm.Keys.add(k, s)), atom(a, Nm.Keys.add(k, s), add(k, s))))
    case Fl.Code.arm{+a, +k, _, +h, +o, +m}:
      code(m, Nm.Code.labels(o, Nm.Code.labels(h, Nm.Atom.labels(a, Nm.Keys.add(k, s)))), code(o, Nm.Code.labels(h, Nm.Atom.labels(a, Nm.Keys.add(k, s))), code(h, Nm.Atom.labels(a, Nm.Keys.add(k, s)), atom(a, Nm.Keys.add(k, s), add(k, s)))))
    case Fl.Code.more{+a, +h, +m}:
      code(m, Nm.Code.labels(h, Nm.Atom.labels(a, s)), code(h, Nm.Atom.labels(a, s), atom(a, s, w)))
    case Fl.Code.num{_, +a, +h, +m}:
      code(m, Nm.Code.labels(h, Nm.Atom.labels(a, s)), code(h, Nm.Atom.labels(a, s), atom(a, s, w)))
    case Fl.Code.test{_, +a, +b, +h, +m}:
      code(m, Nm.Code.labels(h, Nm.Atoms.labels([a, b], s)), code(h, Nm.Atoms.labels([a, b], s), atoms({[a, b] : List<&2, Fl.Atom>}, s, w)))
    case Fl.Code.len{+a, +h, +m}:
      code(m, Nm.Code.labels(h, Nm.Atom.labels(a, s)), code(h, Nm.Atom.labels(a, s), atom(a, s, w)))
    case Fl.Code.at{+a, +n, +i, +h, +m}:
      code(m, Nm.Code.labels(h, Nm.Atoms.labels([a, n, i], s)), code(h, Nm.Atoms.labels([a, n, i], s), atoms({[a, n, i] : List<&2, Fl.Atom>}, s, w)))
    case Fl.Code.put{+a, +n, +i, +x, +h, +m}:
      code(m, Nm.Code.labels(h, Nm.Atoms.labels([a, n, i, x], s)), code(h, Nm.Atoms.labels([a, n, i, x], s), atoms({[a, n, i, x] : List<&2, Fl.Atom>}, s, w)))
    case Fl.Code.ret{+a}:
      atom(a, s, w)
    case Fl.Code.eval{+a}:
      atom(a, s, w)
    case Fl.Code.app{_, +f, +x}:
      atoms({[f, x] : List<&2, Fl.Atom>}, s, w)
    case Fl.Code.apply{_, +f, +p}:
      atoms({[f, p] : List<&2, Fl.Atom>}, s, w)
    case Fl.Code.jump{_, +as}:
      atoms(as, s, w)
    case Fl.Code.min{+a, +b}:
      atoms({[a, b] : List<&2, Fl.Atom>}, s, w)
    case Fl.Code.stuck{}:
      w

def Seen.has(n: Nm.Seen) -> Data:
  match n:
    case Nm.Seen{ls, _, _}:
      Has(ls)

def block(b: Fl.Block, n: Nm.Seen, h: Seen.has(n)) -> Seen.has(Nm.Seen.block(b, n)):
  match b n:
    case Fl.Block{+f, Fl.Way.frame{}, _, +c} Nm.Seen{+ls, +gs, +fs}:
      code(c, ls, h)
    case Fl.Block{+f, Fl.Way.run{}, _, +c} Nm.Seen{+ls, +gs, +fs}:
      code(c, ls, h)
    case Fl.Block{+f, Fl.Way.fun{_}, _, +c} Nm.Seen{+ls, +gs, +fs}:
      code(c, ls, h)
    case Fl.Block{+f, Fl.Way.exp{}, _, +c} Nm.Seen{+ls, +gs, +fs}:
      code(c, ls, h)

def blocks(bs: List<&2, Fl.Block>, +n: Nm.Seen, h: Seen.has(n)) -> Seen.has(Nm.Seen.blocks(bs, n)):
  match bs:
    case Nil{}:
      h
    case Con{+b, +rest}:
      blocks(rest, Nm.Seen.block(b, n), block(b, n, h))

# The list
# --------

def One(ks: Names()) -> Data:
  Gc.Le(1n, List.length(&2, Nm.Name(), ks))

def more(t: Keys(), +r: Names(), h: One(r)) -> One(Nm.Keys.names(t, r)):
  match t:
    case Nn.Trie.empty{}:
      h
    case Nn.Trie.node{_, +k, Some{_}, +lo, +hi}:
      K.le.of_zero(List.length(&2, Nm.Name(), Nm.Keys.names(lo, Nm.Keys.names(hi, r))))
    case Nn.Trie.node{_, +k, None{}, +lo, +hi}:
      more(lo, Nm.Keys.names(hi, r), more(hi, r, h))

def one.if(b: Bool, +c: Bool, -G: Type, h: {Bool.or(b, c) == True{} : Bool}, e: {b == True{} : Bool} -> G, f: {c == True{} : Bool} -> G) -> G:
  match b h:
    case True{} _:
      e({==})
    case False{} h:
      f(h)

def one(t: Keys(), +r: Names(), h: Has(t)) -> One(Nm.Keys.names(t, r)):
  match t h:
    case Nn.Trie.empty{} h:
      K.ff(One(r), h)
    case Nn.Trie.node{_, +k, Some{_}, +lo, +hi} _:
      K.le.of_zero(List.length(&2, Nm.Name(), Nm.Keys.names(lo, Nm.Keys.names(hi, r))))
    case Nn.Trie.node{_, +k, None{}, +lo, +hi} h:
      one.if(has(lo), has(hi), One(Nm.Keys.names(lo, Nm.Keys.names(hi, r))), h, x => one(lo, Nm.Keys.names(hi, r), x), x => more(lo, Nm.Keys.names(hi, r), one(hi, r, x)))

def names.of(n: Nm.Seen, h: Seen.has(n)) -> Gc.Le(1n, Ns.Names.count(Nm.Names.of(n))):
  match n h:
    case Nm.Seen{+ls, +gs, +fs} h:
      one(ls, Nil{}, h)

def all(ks: Names(), +s: Keys(), w: Has(s)) -> Has(Nm.Keys.all(ks, s)):
  match ks:
    case Nil{}:
      w
    case Con{+k, +rest}:
      all(rest, Nm.Keys.add(k, s), add(k, s))

def Some(ks: Names()) -> Data:
  match ks:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def all.some(ks: Names(), +s: Keys(), h: Some(ks)) -> Has(Nm.Keys.all(ks, s)):
  match ks h:
    case Nil{} h:
      Empty.absurd(Has(s), h)
    case Con{+k, +rest} _:
      all(rest, Nm.Keys.add(k, s), add(k, s))

# FACT
def prog(+p: Fs.Prog) -> Gc.Le(1n, Ns.Names.count(Nm.Prog.names(p))):
  +n = {Nm.Seen{Nm.Keys.all(Nm.Labels.known(), Nn.Trie.empty{}), Nn.Trie.empty{}, Nil{}} : Nm.Seen}
  names.of(Nm.Seen.blocks(Fs.Prog.blocks(p), n), blocks(Fs.Prog.blocks(p), n, all.some(Nm.Labels.known(), Nn.Trie.empty{}, Unit{})))
