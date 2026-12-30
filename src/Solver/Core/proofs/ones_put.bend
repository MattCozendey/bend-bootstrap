# What stands in Ones, when one more is put in
import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../ones.bend as O
import ../solver_spec.bend as Sp
import ./ones_known.bend as Ok
import ./ctx.bend as Ctx

def put_step(has: Bool, zero: Bool, +i: U32, +j: Ctx.Name(), +u: Maybe<&2, O.One>, +v: Maybe<&2, O.One>, +lo: Nm.Trie<O.One>, +hi: Nm.Trie<O.One>, -pl: Unit -> Nm.Trie<O.One>, -ph: Unit -> Nm.Trie<O.One>, -ds: Ctx.Defs(), +h: U32, +k: Ctx.Name(), eh: {Nm.Node.has(i, j, h, k) == has : Bool},
  x: Sp.One.Ok(ds, k, v), o: Sp.One.Ok(ds, j, u), l: Sp.Ones.Ok(ds, lo), r: Sp.Ones.Ok(ds, hi), pl2: Sp.Ones.Ok(ds, pl(Unit{})), ph2: Sp.Ones.Ok(ds, ph(Unit{}))) ->
  Sp.Ones.Ok(ds, Nm.Put.if(O.One, has, zero, z => Nm.Trie.node{i, j, v, lo, hi}, z => Nm.Trie.node{i, j, u, pl(Unit{}), hi}, z => Nm.Trie.node{i, j, u, lo, ph(Unit{})})):
  match has zero:
    case True{} _:
      Sp.And{(%Equal.sym(Ctx.Name(), j, k, Np.name.eq(j, k, Ok.node_same(U32.is_eq(i, h), j, k, eh))) : Sp.One.Ok(ds, _, v); x), Sp.And{l, r}}
    case False{} True{}:
      Sp.And{o, Sp.And{pl2, r}}
    case False{} False{}:
      Sp.And{o, Sp.And{l, ph2}}

def put_ok(ones: Nm.Trie<O.One>, -ds: Ctx.Defs(), +b: U32, +h: U32, +k: Ctx.Name(), +v: Maybe<&2, O.One>, +x: Sp.One.Ok(ds, k, v), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, Nm.Trie.put(O.One, ones, b, h, k, v)):
  match ones ok:
    case Nm.Trie.empty{} _:
      Sp.And{x, Sp.And{Unit{}, Unit{}}}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi} Sp.And{o, Sp.And{+l, +r}}:
      put_step(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, v, lo, hi, z => Nm.Trie.put(O.One, lo, U32.shr(b), h, k, v), z => Nm.Trie.put(O.One, hi, U32.shr(b), h, k, v), ds, h, k, {==}, x, o, l, r,
        put_ok(lo, ds, U32.shr(b), h, k, v, x, l), put_ok(hi, ds, U32.shr(b), h, k, v, x, r))

def set_ok(+ones: Nm.Trie<O.One>, -ds: Ctx.Defs(), +k: Ctx.Name(), +v: Maybe<&2, O.One>, x: Sp.One.Ok(ds, k, v), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, Nm.Trie.set(O.One, k, v, ones)):
  put_ok(ones, ds, Nm.Name.hash(k), Nm.Name.hash(k), k, v, x, ok)

# The bodies that a check read say nothing of what stands

def one_read(o: Maybe<&2, O.One>, -ds: Ctx.Defs(), -k: Ctx.Name(), +shown: List<&2, Ctx.Name()>, x: Sp.One.Ok(ds, k, o)) -> Sp.One.Ok(ds, k, Some{O.One.read(o, shown)}):
  match o:
    case None{}:
      Unit{}
    case Some{O.One{s, _, True{}}}:
      x
    case Some{O.One{s, _, False{}}}:
      Unit{}
    case Some{O.One.kept{}}:
      x

def read_ok(+ones: Nm.Trie<O.One>, -ds: Ctx.Defs(), +k: Ctx.Name(), +shown: List<&2, Ctx.Name()>, +ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, O.Ones.read(ones, k, shown)):
  set_ok(ones, ds, k, Some{O.One.read(Nm.Trie.get(O.One, k, ones), shown)}, one_read(Nm.Trie.get(O.One, k, ones), ds, k, shown, Ok.get_ok(ones, ds, k, ok)), ok)

def more_if(o: Maybe<&2, O.One>, -ds: Ctx.Defs(), +k: Ctx.Name(), +ks: List<&2, Ctx.Name()>, +ones: Nm.Trie<O.One>, x: Sp.One.Ok(ds, k, o), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, O.Ones.more.if(o, k, ks, ones)):
  match o:
    case None{}:
      ok
    case Some{O.One{+s, +shown, True{}}}:
      set_ok(ones, ds, k, Some{O.One{s, List.append(&2, Ctx.Name(), ks, shown), True{}}}, x, ok)
    case Some{O.One{+s, +shown, False{}}}:
      set_ok(ones, ds, k, Some{O.One{s, List.append(&2, Ctx.Name(), ks, shown), False{}}}, Unit{}, ok)
    case Some{O.One.kept{}}:
      ok

def more_ok(+ones: Nm.Trie<O.One>, -ds: Ctx.Defs(), +k: Ctx.Name(), +ks: List<&2, Ctx.Name()>, +ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, O.Ones.more(ones, k, ks)):
  more_if(Nm.Trie.get(O.One, k, ones), ds, k, ks, ones, Ok.get_ok(ones, ds, k, ok), ok)

# a 1 in the small book s
def stand_ok(o: Maybe<&2, O.One>, -ds: Ctx.Defs(), -k: Ctx.Name(), +s: Nm.Trie<Bool>, y: Sp.One.Ok(ds, k, o), x: Sp.Stood<ds, k, s>) -> Sp.One.Ok(ds, k, Some{O.One.stand(o, s)}):
  match o:
    case None{}:
      x
    case Some{O.One{_, shown, _}}:
      x
    case Some{O.One.kept{}}:
      y
