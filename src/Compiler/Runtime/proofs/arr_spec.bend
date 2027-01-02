# arrays: what the memory of flat arrays holds
# ============================================
#
# The words of this memory (../impl.bend: Arrays) stand for a directory: a list of blocks, the
# newest one first. A block has its elements as the newest version has them, and for each later
# version what it replaced. So an older version is the elements with the later ones undone. The
# words of the later versions are in the chunks of the log, which are blocks too.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp

# Blocks
# ------

# the shape of the elements: rows, which are constructors k of r fields; or scalars, when d is False
type Sh is Data:
  Sh{k: List<&2, Word(8n)>, r: Nat, d: Bool}

# the fields of an element
def Row() -> Data:
  List<&2, Nt.Wd>

# the version at the address a: it replaced the element j, which was w
type Old is Data:
  Old{a: Nat, j: Nat, w: Row()}

# the words of a version of the block at b, whose elements have the shape t: the version before it is
# at p, and it replaced the element j, which was w
type Ent is Data:
  Ent{t: Sh, b: Nat, p: Nat, j: Nat, w: Row()}

# 2^k elements, and the versions after the first one, the newest one first
type Blk is Data:
  Blk{t: Sh, k: Nat, es: List<&2, Row()>, us: List<&2, Old>}
  # 2 + n words that no array has
  Gap{n: Nat}
  # a chunk of the log of 3 + n words, with the versions vs, the newest one first
  Log{n: Nat, vs: List<&2, Ent>}

def Sh.r(t: Sh) -> Nat:
  match t:
    case Sh{_, r, _}:
      r

def mul.r(k: Nat, t: Sh) -> Nat:
  Nat.mul(Nt.Flat.size(k), Sh.r(t))


def Sh.d(t: Sh) -> Bool:
  match t:
    case Sh{_, _, d}:
      d

# the word for the shape t of the block at b
def Sh.wd(t: Sh, b: Nat) -> Nt.Wd:
  match t:
    case Sh{k, r, d}:
      Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, False{}}

# the same, with the bit u o
def Sh.word(t: Sh, b: Nat, o: Bool) -> Nt.Wd:
  match o:
    case True{}:
      Nt.Wd.with_u(Sh.wd(t, b), o)
    case False{}:
      Sh.wd(t, b)

def Sh.one() -> Sh:
  Sh{Sl.Name.leaf(), 1n, False{}}

def Sh.fine(+t: Sh) -> Data:
  Sp.Alt({t == Sh.one() : Sh}, Sp.And(K.Yes(Sh.d(t)), Sp.And(Sp.Le(1n, Sh.r(t)), Sp.Le(Sh.r(t), Sl.Row.most()))))

def Els.get(es: List<&2, Row()>, j: Nat) -> Maybe<&2, Row()>:
  match es j:
    case Nil{} _:
      None{}
    case Con{e, _} 0n:
      Some{e}
    case Con{_, rest} 1n+p:
      Els.get(rest, p)

def Els.set(es: List<&2, Row()>, j: Nat, e: Row()) -> List<&2, Row()>:
  match es j:
    case Nil{} _:
      es
    case Con{_, rest} 0n:
      Con{e, rest}
    case Con{x, rest} 1n+p:
      Con{x, Els.set(rest, p, e)}

def Els.len(es: List<&2, Row()>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Els.len(rest)

def le.size(k: Nat, s0: Nat, ea: List<&2, Row()>) -> Data:
  Sp.Le(Nat.add(Nt.Flat.size(k), s0), Els.len(ea))


def Els.undo(es: List<&2, Row()>, u: Old) -> List<&2, Row()>:
  match u:
    case Old{_, j, w}:
      Els.set(es, j, w)

def Old.adr(u: Old) -> Nat:
  match u:
    case Old{a, _, _}:
      a

# the newest version, when the first one is at p
def Olds.top(us: List<&2, Old>, p: Nat) -> Nat:
  match us:
    case Nil{}:
      p
    case Con{u, _}:
      Old.adr(u)

def Yes.fits(-us: List<&2, Old>, -b: Nat) -> Data:
  K.Yes(Nt.Nat.fits(Olds.top(us, 2n+b)))


def Olds.len(us: List<&2, Old>) -> Nat:
  match us:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Olds.len(rest)

def Pick(b: Bool, es: List<&2, Row()>, rest: Maybe<&2, List<&2, Row()>>) -> Maybe<&2, List<&2, Row()>>:
  match b:
    case True{}:
      Some{es}
    case False{}:
      rest

# the elements of the version at a
def Vers.at(us: List<&2, Old>, +es: List<&2, Row()>, +p: Nat, +a: Nat) -> Maybe<&2, List<&2, Row()>>:
  match us:
    case Nil{}:
      Pick(Nat.is_eq(p, a), es, None{})
    case Con{+u, +rest}:
      Pick(Nat.is_eq(Old.adr(u), a), es, Vers.at(rest, Els.undo(es, u), p, a))

# The words
# ---------

# the word at x
def At(ws: List<&2, Nt.Wd>, x: Nat) -> Nt.Wd:
  Maybe.default(&2, Nt.Wd, Nt.Wds.get(ws, x), Nt.Flat.word())

def Is(ws: List<&2, Nt.Wd>, x: Nat, w: Nt.Wd) -> Data:
  {At(ws, x) == w : Nt.Wd}

# the words ws from x on are w
def Row.in(w: Row(), +ws: List<&2, Nt.Wd>, +x: Nat) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{v, rest}:
      Sp.And(Is(ws, x, v), Row.in(rest, ws, 1n+x))

# the words of a block of n elements of r fields
def Block.size(+r: Nat, +n: Nat) -> Nat:
  3n+Nat.mul(n, r)

def size.r(t: Sh, k: Nat) -> Nat:
  Block.size(Sh.r(t), Nt.Flat.size(k))


# an element that a flat array can have
def Wd.is_scalar(+w: Nt.Wd) -> Bool:
  Nt.Wd.is_data(w) && (Sp.Wd.is_plain(w) && Bool.not(Sp.Wd.is_arr(w)))

def Row.fine(w: Row()) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{v, rest}:
      Sp.And(K.Yes(Wd.is_scalar(v)), Row.fine(rest))

# r scalars
def Row.is(+r: Nat, +w: Row()) -> Data:
  Sp.And({List.length(&2, Nt.Wd, w) == r : Nat}, Row.fine(w))

def Els.fine(+r: Nat, es: List<&2, Row()>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{w, rest}:
      Sp.And(Row.is(r, w), Els.fine(r, rest))

def And.fine(-t: Sh, -ea: List<&2, Row()>) -> Data:
  Sp.And(Sh.fine(t), Els.fine(Sh.r(t), ea))


def Olds.fine(+r: Nat, us: List<&2, Old>) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Old{_, _, w}, rest}:
      Sp.And(Row.is(r, w), Olds.fine(r, rest))

# the elements es from the address a on
def Els.in(+r: Nat, es: List<&2, Row()>, +ws: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{w, rest}:
      Sp.And(Row.in(w, ws, a), Els.in(r, rest, ws, Nat.add(r, a)))

def Ent.size(e: Ent) -> Nat:
  match e:
    case Ent{_, _, _, _, w}:
      3n+List.length(&2, Nt.Wd, w)

# the version e is at q
def Ent.in(e: Ent, +ws: List<&2, Nt.Wd>, +q: Nat) -> Data:
  match e:
    case Ent{t, b, p, j, w}:
      Sp.And(Is(ws, q, Sh.wd(t, b)), Sp.And(Is(ws, 1n+q, Nt.Wd.num{p}), Sp.And(Is(ws, 2n+q, Nt.Wd.num{j}), Row.in(w, ws, 3n+q))))

# where the versions vs of the chunk at b end
def Ents.end(vs: List<&2, Ent>, +b: Nat) -> Nat:
  match vs:
    case Nil{}:
      3n+b
    case Con{e, rest}:
      Nat.add(Ent.size(e), Ents.end(rest, b))

def Ents.in(vs: List<&2, Ent>, +ws: List<&2, Nt.Wd>, +b: Nat) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{e, +rest}:
      Sp.And(Ent.in(e, ws, Ents.end(rest, b)), Ents.in(rest, ws, b))

def Ents.len(vs: List<&2, Ent>) -> Nat:
  match vs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Ents.len(rest)

# the chunk at b has the version e at a
def Ents.has(vs: List<&2, Ent>, +b: Nat, +a: Nat, +e: Ent) -> Data:
  match vs:
    case Nil{}:
      Empty
    case Con{x, +rest}:
      Sp.Alt(Sp.And({Ents.end(rest, b) == a : Nat}, {x == e : Ent}), Ents.has(rest, b, a, e))

# the versions have as many fields as their shapes say
def Ents.fine(vs: List<&2, Ent>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{Ent{t, _, _, _, w}, rest}:
      Sp.And({List.length(&2, Nt.Wd, w) == Sh.r(t) : Nat}, Ents.fine(rest))

# how many elements the block has
def Blk.fits(b: Blk) -> Data:
  match b:
    case Blk{+t, +k, +es, _}:
      Sp.And(Sh.fine(t), Sp.And(Sp.Le(k, Nt.Flat.depth()), {Els.len(es) == Nt.Flat.size(k) : Nat}))
    case _:
      Unit

# the block x is at b
def Blk.in(x: Blk, +ws: List<&2, Nt.Wd>, +b: Nat) -> Data:
  match x:
    case Blk{+t, +k, +es, +us}:
      Sp.And(Is(ws, b, Nt.Wd.num{Olds.top(us, 2n+b)}), Sp.And(Is(ws, 1n+b, Nt.Wd.num{Nt.Flat.size(k)}), Sp.And(Is(ws, 2n+b, Sh.wd(t, b)), Els.in(Sh.r(t), es, ws, 3n+b))))
    case Gap{+n}:
      Sp.And(Is(ws, b, Nt.Wd.num{0n}), Is(ws, 1n+b, Nt.Wd.num{2n+n}))
    case Log{+n, +vs}:
      Sp.And(Is(ws, b, Nt.Wd.num{1n}), Sp.And(Is(ws, 1n+b, Nt.Wd.num{3n+n}), Sp.And(Is(ws, 2n+b, Nt.Wd.num{Ents.end(vs, b)}), Ents.in(vs, ws, b))))

def Blk.fine(x: Blk, +b: Nat) -> Data:
  match x:
    case Blk{+t, +k, +es, +us}:
      Sp.And(Blk.fits(x), Sp.And(Els.fine(Sh.r(t), es), Olds.fine(Sh.r(t), us)))
    case Gap{_}:
      Unit
    case Log{+n, +vs}:
      Sp.And(Sp.Le(Ents.end(vs, b), 3n+Nat.add(n, b)), Ents.fine(vs))

def Blk.size(x: Blk) -> Nat:
  match x:
    case Blk{t, k, _, _}:
      size.r(t, k)
    case Gap{n}:
      2n+n
    case Log{n, _}:
      3n+n

# Directories
# -----------

# where the blocks ds end
def Dir.end(ds: List<&2, Blk>) -> Nat:
  match ds:
    case Nil{}:
      8n
    case Con{x, rest}:
      Nat.add(Blk.size(x), Dir.end(rest))

def add.end(x: Blk, rest: List<&2, Blk>) -> Nat:
  Nat.add(Blk.size(x), Dir.end(rest))


def Dir.in(ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      +b = Dir.end(rest)
      Sp.And(Sp.And(Blk.fine(x, b), Blk.in(x, ws, b)), Dir.in(rest, ws))

# ds has the block x at b
def Dir.has(ds: List<&2, Blk>, +b: Nat, +x: Blk) -> Data:
  match ds:
    case Nil{}:
      Empty
    case Con{y, +rest}:
      Sp.Alt(Sp.And({Dir.end(rest) == b : Nat}, {y == x : Blk}), Dir.has(rest, b, x))

def Blk.sh(x: Blk) -> Sh:
  match x:
    case Blk{t, _, _, _}:
      t
    case _:
      Sh.one()

def Blk.at(x: Blk, +b: Nat, +a: Nat) -> Maybe<&2, List<&2, Row()>>:
  match x:
    case Blk{_, _, es, us}:
      Vers.at(us, es, 2n+b, a)
    case _:
      None{}

# the version at a has the elements es, of the shape t
def Dir.sees(+ds: List<&2, Blk>, +a: Nat, +t: Sh, +es: List<&2, Row()>) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(Blk, x => Sp.And(Dir.has(ds, b, x), Sp.And({Blk.sh(x) == t : Sh}, {Blk.at(x, b, a) == Some{es} : Maybe<&2, List<&2, Row()>>}))))

# the end of the memory of arrays
def Flat.end(+f: Nt.Wd) -> Nat:
  Nat.mul(Nt.Flat.pages(f), Nt.Page.words())

# the word 0 says where the blocks ds end
def Ends.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And(Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, Blk>}), Is(ws, 0n, Nt.Wd.num{Dir.end(ds)}))

# the words 2 and 3 say where the gap is that new blocks use, or that there is none
def Gap.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And(Is(ws, 2n, Nt.Wd.num{0n}), Is(ws, 3n, Nt.Wd.num{0n})),
    Hp.Ex(Nat, b => Hp.Ex(Nat, n => Sp.And(Dir.has(ds, b, Gap{n}), Sp.And(Is(ws, 2n, Nt.Wd.num{b}), Is(ws, 3n, Nt.Wd.num{2n+Nat.add(n, b)}))))))

def Num.at(+ws: List<&2, Nt.Wd>, +i: Nat) -> Data:
  Hp.Ex(Nat, n => Sp.And(Is(ws, i, Nt.Wd.num{n}), K.Yes(Nt.Nat.fits(n))))

# the log has the version e at a
def Dir.logs(+ds: List<&2, Blk>, +a: Nat, +e: Ent) -> Data:
  Hp.Ex(Nat, c => Hp.Ex(Nat, n => Hp.Ex(List<&2, Ent>, vs => Sp.And(Dir.has(ds, c, Log{n, vs}), Ents.has(vs, c, a, e)))))

# the log has the versions us of the block at b
def Olds.linked(+t: Sh, us: List<&2, Old>, +b: Nat, +ds: List<&2, Blk>) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Old{a, j, w}, +rest}:
      Sp.And(Dir.logs(ds, a, Ent{t, b, Olds.top(rest, 2n+b), j, w}), Olds.linked(t, rest, b, ds))

def Blk.linked(x: Blk, +b: Nat, +ds: List<&2, Blk>) -> Data:
  match x:
    case Blk{+t, _, _, us}:
      Olds.linked(t, us, b, ds)
    case _:
      Unit

def Dir.linked(xs: List<&2, Blk>, +ds: List<&2, Blk>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, +rest}:
      Sp.And(Blk.linked(x, Dir.end(rest), ds), Dir.linked(rest, ds))

# how many versions the blocks have after their first ones, and how many the log has
def Blk.vers(x: Blk) -> Nat:
  match x:
    case Blk{_, _, _, us}:
      Olds.len(us)
    case _:
      0n

def Dir.vers(ds: List<&2, Blk>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(Blk.vers(x), Dir.vers(rest))

def Blk.logs(x: Blk) -> Nat:
  match x:
    case Log{_, vs}:
      Ents.len(vs)
    case _:
      0n

def Dir.ents(ds: List<&2, Blk>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(Blk.logs(x), Dir.ents(rest))

# the word 5 says where the chunk is that new versions use, or that there is none
def Chunk.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Is(ws, 5n, Nt.Wd.num{0n}), Hp.Ex(Nat, c => Hp.Ex(Nat, n => Hp.Ex(List<&2, Ent>, vs => Sp.And(Dir.has(ds, c, Log{n, vs}), Is(ws, 5n, Nt.Wd.num{c}))))))

def Log.is(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(Chunk.at(ds, ws), Sp.And(Dir.linked(ds, ds), Sp.Le(Dir.vers(ds), Dir.ents(ds))))

def Rest.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(Gap.at(ds, ws), Sp.And(Num.at(ws, 4n), Sp.And(Log.is(ds, ws), Num.at(ws, 6n))))

def Marks.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(Ends.at(ds, ws), Rest.at(ds, ws))

# the word f is the memory of arrays with the blocks ds, of at most max pages
def Flat.is(+f: Nt.Wd, +ds: List<&2, Blk>, +max: Nat) -> Data:
  +ws = Nt.Flat.ws(f)
  +pages = Nt.Flat.pages(f)
  +end = Flat.end(f)
  Sp.And(Dir.in(ds, ws), Sp.And(Marks.at(ds, ws),
    Sp.And(Sp.Alt(Sp.And(Is(ws, 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), Is(ws, 1n, Nt.Wd.num{end})),
      Sp.And(Sp.Le(Dir.end(ds), end), Sp.And(Sp.Le(1n, pages), Sp.Le(pages, max))))))

def is.flat(u: Nt.State, ds: List<&2, Blk>, max: Nat) -> Data:
  Flat.is(Nt.State.flat(u), ds, max)


# Growth
# ------

# the address q is that of no version of the block whose first one is at p
def Olds.fresh(+q: Nat, us: List<&2, Old>, +p: Nat) -> Data:
  match us:
    case Nil{}:
      K.No(Nat.is_eq(q, p))
    case Con{u, rest}:
      Sp.And(K.No(Nat.is_eq(q, Old.adr(u))), Olds.fresh(q, rest, p))

# y is x with some more versions: es and us are those of x, vs has the ones of y. The first one is at p
def Olds.after(+es: List<&2, Row()>, +us: List<&2, Old>, vs: List<&2, Old>, +fs: List<&2, Row()>, +p: Nat) -> Data:
  match vs:
    case Nil{}:
      Sp.And({es == fs : List<&2, Row()>}, {us == vs : List<&2, Old>})
    case Con{+v, +rest}:
      Sp.Alt(Sp.And({es == fs : List<&2, Row()>}, {us == vs : List<&2, Old>}), Sp.And(Olds.fresh(Old.adr(v), rest, p), Olds.after(es, us, rest, Els.undo(fs, v), p)))

def Ents.after(+vs: List<&2, Ent>, us: List<&2, Ent>) -> Data:
  match us:
    case Nil{}:
      {vs == us : List<&2, Ent>}
    case Con{+u, +rest}:
      Sp.Alt({vs == us : List<&2, Ent>}, Ents.after(vs, rest))

# the block y, at b, is x with some more versions
def Blk.after(x: Blk, y: Blk, +b: Nat) -> Data:
  match x y:
    case Blk{t, k, +es, +us} Blk{u, j, +fs, +vs}:
      Sp.And(Sp.And({t == u : Sh}, {k == j : Nat}), Olds.after(es, us, vs, fs, 2n+b))
    case Gap{n} Gap{m}:
      {n == m : Nat}
    case Log{n, +vs} Log{m, +us}:
      Sp.And({n == m : Nat}, Ents.after(vs, us))
    case _ _:
      Empty

def Blks.after(ds: List<&2, Blk>, xs: List<&2, Blk>) -> Data:
  match ds xs:
    case Nil{} Nil{}:
      Unit
    case Con{x, +rest} Con{y, more}:
      Sp.And(Blk.after(x, y, Dir.end(rest)), Blks.after(rest, more))
    case _ _:
      Empty

def Blk.is_gap(x: Blk) -> Bool:
  match x:
    case Gap{_}:
      True{}
    case _:
      False{}

# xs has the block x at b, perhaps with some more versions
def Later(+x: Blk, +b: Nat, +xs: List<&2, Blk>) -> Data:
  Hp.Ex(Blk, y => Sp.And(Dir.has(xs, b, y), Blk.after(x, y, b)))

# xs has the versions of ds, and perhaps new blocks and versions
def Dir.after(ds: List<&2, Blk>, +xs: List<&2, Blk>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      Sp.And(Sp.Alt(K.Yes(Blk.is_gap(x)), Later(x, Dir.end(rest), xs)), Dir.after(rest, xs))

# Arrays
# ------

def Row.or(e: Maybe<&2, Row()>) -> Row():
  Maybe.default(&2, Row(), e, Nil{})

def Row.head(w: Row()) -> Nt.Wd:
  match w:
    case Con{v, _}:
      v
    case Nil{}:
      Nt.Wd.none{}

def Row.leaves(w: Row()) -> Sp.Tree:
  match w:
    case Con{v, rest}:
      Sp.Tree.con{Sp.Tree.leaf{v}, Row.leaves(rest)}
    case Nil{}:
      Sp.Tree.nil{}

def Row.tree(t: Sh, w: Row()) -> Sp.Tree:
  match t:
    case Sh{_, _, False{}}:
      Sp.Tree.leaf{Row.head(w)}
    case Sh{k, r, True{}}:
      Sp.Tree.cell{Nt.Cell.ctor{k, r}, True{}, Row.leaves(w)}

def Leaf.tree(x: Sp.Tree) -> Sp.Tree:
  Sp.Tree.cell{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, Sp.Tree.con{x, Sp.Tree.nil{}}}

def Node.tree(x: Sp.Tree, y: Sp.Tree) -> Sp.Tree:
  Sp.Tree.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, Sp.Tree.con{x, Sp.Tree.con{y, Sp.Tree.nil{}}}}

# the tree of 2^k elements from the element s on
def Els.tree(+t: Sh, k: Nat, +s: Nat, +es: List<&2, Row()>) -> Sp.Tree:
  match k:
    case 0n:
      Leaf.tree(Row.tree(t, Row.or(Els.get(es, s))))
    case 1n+(+p):
      Node.tree(Els.tree(t, p, s, es), Els.tree(t, p, Nat.add(Nt.Flat.size(p), s), es))

# the word arr{a, s, k} stands for the tree z
def Arr(+ds: List<&2, Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Sh, t => Hp.Ex(List<&2, Row()>, es => Sp.And(Dir.sees(ds, a, t, es), Sp.And(le.size(k, s, es), Sp.And(K.Yes(Nt.Flat.is_at(k, s)), {z == Els.tree(t, k, s, es) : Sp.Tree})))))

# y is the tree x, where flat arrays stand for some parts
def Rep(+ds: List<&2, Blk>, x: Sp.Tree, y: Sp.Tree) -> Data:
  match x y:
    case Sp.Tree.nil{} Sp.Tree.nil{}:
      Unit
    case Sp.Tree.con{x0, xs} Sp.Tree.con{y0, ys}:
      Sp.And(Rep(ds, x0, y0), Rep(ds, xs, ys))
    case Sp.Tree.leaf{v} Sp.Tree.leaf{w}:
      {v == w : Nt.Wd}
    case Sp.Tree.cell{t, d, xs} Sp.Tree.cell{u, e, ys}:
      Sp.And({t == u : Nt.Cell}, Sp.And({d == e : Bool}, Rep(ds, xs, ys)))
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.arr{+a, +s, +k, _}}:
      Arr(ds, a, s, k, x)
    case _ _:
      Empty

def absurd.of2(-es: List<&2, Blk>, -x: Sp.Tree, -y: Sp.Tree, e0: Empty) -> Rep(es, x, y):
  Empty.absurd(Rep(es, x, y), e0)

