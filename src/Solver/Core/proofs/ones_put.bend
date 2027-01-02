# What stands in Ones, when one more is put in
import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../ones.bend as O
import ../solver_spec.bend as Sp
import ./ones_known.bend as Ok

def Name() -> Data:
  List<&2, Word(8n)>

def Defs() -> Data:
  List<&2, Bk.Def>

def put_ok(ones: Nm.Trie<O.One>, -ds: Defs(), +b: U32, +h: U32, +k: Name(), +v: Maybe<&2, O.One>, +x: Sp.One.Ok(ds, k, v), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, Nm.Trie.put(O.One, ones, b, h, k, v)):
  match ones ok:
    case Nm.Trie.empty{} _:
      Sp.And{x, Sp.And{Unit{}, Unit{}}}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi} Sp.And{o, Sp.And{+l, +r}}:
      {\{True: _ => eh2 => Sp.And{(%Equal.sym(Name(), j, k, Np.same.eq(j, k, Ok.node_same(U32.is_eq(i, h), j, k, eh2))) : Sp.One.Ok(ds, _, v); x), Sp.And{l, r}}; \{False: \{True: eh2 => Sp.And{o, Sp.And{put_ok(lo, ds, U32.shr(b), h, k, v, x, l), r}}; \{False: eh2 => Sp.And{o, Sp.And{l, put_ok(hi, ds, U32.shr(b), h, k, v, x, r)}}; \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> Sp.Ones.Ok(ds, Nm.Put.if(O.One, has2, zero2, z3 => Nm.Trie.node{i, j, v, lo, hi}, z3 => Nm.Trie.node{i, j, u, Nm.Trie.put(O.One, lo, U32.shr(b), h, k, v), hi}, z3 => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(O.One, hi, U32.shr(b), h, k, v)}))}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), {==})

def set_ok(+ones: Nm.Trie<O.One>, -ds: Defs(), +k: Name(), +v: Maybe<&2, O.One>, x: Sp.One.Ok(ds, k, v), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, Nm.Trie.set(O.One, k, v, ones)):
  put_ok(ones, ds, Nm.Name.hash(k), Nm.Name.hash(k), k, v, x, ok)

def read_ok(+ones: Nm.Trie<O.One>, -ds: Defs(), +k: Name(), +shown: List<&2, Name()>, +ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, O.Ones.read(ones, k, shown)):
  set_ok(ones, ds, k, Some{O.One.read(Nm.Trie.get(O.One, k, ones), shown)}, {\{None: x2 => Unit{}; \{Some: \{O.One: _ => _ => \{True: x2 => x2; \{False: x2 => Unit{}; \{}}}; \{O.One.kept: x2 => x2; \{}}}; \{}}} : @o2: Maybe<&2, O.One> -> @x2: Sp.One.Ok(ds, k, o2) -> Sp.One.Ok(ds, k, Some{O.One.read(o2, shown)})}(Nm.Trie.get(O.One, k, ones), Ok.get_ok(ones, ds, k, ok)), ok)

def more_ok(+ones: Nm.Trie<O.One>, -ds: Defs(), +k: Name(), +ks: List<&2, Name()>, +ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, O.Ones.more(ones, k, ks)):
  {\{None: x2 => ok; \{Some: \{O.One: +s => +shown => \{True: x2 => set_ok(ones, ds, k, Some{O.One{s, List.append(&2, Name(), ks, shown), True{}}}, x2, ok); \{False: x2 => set_ok(ones, ds, k, Some{O.One{s, List.append(&2, Name(), ks, shown), False{}}}, Unit{}, ok); \{}}}; \{O.One.kept: x2 => ok; \{}}}; \{}}} : @o2: Maybe<&2, O.One> -> @x2: Sp.One.Ok(ds, k, o2) -> Sp.Ones.Ok(ds, O.Ones.more.if(o2, k, ks, ones))}(Nm.Trie.get(O.One, k, ones), Ok.get_ok(ones, ds, k, ok))

# a 1 in the small book s
def stand_ok(o: Maybe<&2, O.One>, -ds: Defs(), -k: Name(), +s: Nm.Trie<Bool>, y: Sp.One.Ok(ds, k, o), x: Sp.Stood<ds, k, s>) -> Sp.One.Ok(ds, k, Some{O.One.stand(o, s)}):
  match o:
    case None{}:
      x
    case Some{O.One{_, _, _}}:
      x
    case Some{O.One.kept{}}:
      y
