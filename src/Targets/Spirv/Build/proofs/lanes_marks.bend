# The two flags in the header of a frame, and the table that they come from
# =========================================================================
#
# Flag 1: the frame is in the table of the forks. Flag 2: its name is one of those that the block marks which pushes it. The table has for a frame the
# names of its own block (Marks of ./lanes_walk.bend). All other bits of the header stay as they are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Su
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/bittree.bend as Bp
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../Code/impl.bend as Co
import ../group.bend as Gb
import ./lanes_walk.bend as Wk

# The bits
# --------

# x has no flag, y has the flags a and b, and they are the same in all other bits
def Header(+x: U32, +y: U32, +a: Bool, +b: Bool) -> Data:
  Hp.Ex(Word(30n), w => Gc.And({x == U32{WCon{False{}, WCon{False{}, w}}} : U32}, {y == U32{WCon{a, WCon{b, w}}} : U32}))

def low(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}:
      b

def next(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{b, _}}}:
      b

def and.true(a: Bool, h: {Bool.and(a, True{}) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def clean.bits(a: Bool, b: Bool, +w: Word(30n)) -> Header(U32{WCon{False{}, WCon{False{}, w}}}, U32.or(U32{WCon{False{}, WCon{False{}, w}}}, U32.or(Gb.Flag.of(a, 1), Gb.Flag.of(b, 2))), a, b):
  match a b:
    case True{} True{}:
      (w, ({==}, Equal.cong(Word(30n), U32, z => U32{WCon{True{}, WCon{True{}, z}}}, Word.or(30n, w, Word.zero(30n)), w, Wo.or.zero(30n, w))))
    case True{} False{}:
      (w, ({==}, Equal.cong(Word(30n), U32, z => U32{WCon{True{}, WCon{False{}, z}}}, Word.or(30n, w, Word.zero(30n)), w, Wo.or.zero(30n, w))))
    case False{} True{}:
      (w, ({==}, Equal.cong(Word(30n), U32, z => U32{WCon{False{}, WCon{True{}, z}}}, Word.or(30n, w, Word.zero(30n)), w, Wo.or.zero(30n, w))))
    case False{} False{}:
      (w, ({==}, Equal.cong(Word(30n), U32, z => U32{WCon{False{}, WCon{False{}, z}}}, Word.or(30n, w, Word.zero(30n)), w, Wo.or.zero(30n, w))))

def with.bits(+c: Bool, +d: Bool, +w: Word(30n), +a: Bool, +b: Bool, +hc: {c == False{} : Bool}, +hd: {d == False{} : Bool}) ->
  Header(U32{WCon{c, WCon{d, w}}}, U32.or(U32{WCon{c, WCon{d, w}}}, U32.or(Gb.Flag.of(a, 1), Gb.Flag.of(b, 2))), a, b):
  %Equal.sym(Bool, c, False{}, hc) : Header(U32{WCon{_, WCon{d, w}}}, U32.or(U32{WCon{_, WCon{d, w}}}, U32.or(Gb.Flag.of(a, 1), Gb.Flag.of(b, 2))), a, b)
  %Equal.sym(Bool, d, False{}, hd) : Header(U32{WCon{False{}, WCon{_, w}}}, U32.or(U32{WCon{False{}, WCon{_, w}}}, U32.or(Gb.Flag.of(a, 1), Gb.Flag.of(b, 2))), a, b)
  clean.bits(a, b, w)

# the header of a frame has no flag yet, and gets these two
def flagged(x: U32, +a: Bool, +b: Bool, h: {Gb.High.is_frame(x) == True{} : Bool}) -> Header(x, U32.or(x, U32.or(Gb.Flag.of(a, 1), Gb.Flag.of(b, 2))), a, b):
  match x:
    case U32{WCon{+c, WCon{+d, +w}}}:
      +e = {Su.u32.eq(U32.and(U32{WCon{c, WCon{d, w}}}, 8191), 1920, K.and.l(U32.is_eq(U32.and(U32{WCon{c, WCon{d, w}}}, 8191), 1920), U32.is_lt(8191, U32{WCon{c, WCon{d, w}}}), h)) : {U32.and(U32{WCon{c, WCon{d, w}}}, 8191) == 1920 : U32}}
      with.bits(c, d, w, a, b, and.true(c, Equal.cong(U32, Bool, z => low(z), U32.and(U32{WCon{c, WCon{d, w}}}, 8191), 1920, e)), and.true(d, Equal.cong(U32, Bool, z => next(z), U32.and(U32{WCon{c, WCon{d, w}}}, 8191), 1920, e)))

def one.if(a: Bool) -> {U32{WCon{Bool.and(a, True{}), WCon{False{}, Word.zero(30n)}}} == Bool.pick(U32, a, 1, 0) : U32}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# what the machine asks of a header
def ask.one(+a: Bool, +b: Bool, +w: Word(30n)) -> {U32.and(U32{WCon{a, WCon{b, w}}}, 1) == Bool.pick(U32, a, 1, 0) : U32}:
  %Equal.sym(Bool, Bool.and(b, False{}), False{}, K.and.f(b)) : {U32{WCon{Bool.and(a, True{}), WCon{_, Word.and(30n, w, Word.zero(30n))}}} == Bool.pick(U32, a, 1, 0) : U32}
  %Equal.sym(Word(30n), Word.and(30n, w, Word.zero(30n)), Word.zero(30n), Wo.and.zero(30n, w)) : {U32{WCon{Bool.and(a, True{}), WCon{False{}, _}}} == Bool.pick(U32, a, 1, 0) : U32}
  one.if(a)

def two.if(b: Bool) -> {U32{WCon{False{}, WCon{Bool.and(b, True{}), Word.zero(30n)}}} == Bool.pick(U32, b, 2, 0) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ask.two(+a: Bool, +b: Bool, +w: Word(30n)) -> {U32.and(U32{WCon{a, WCon{b, w}}}, 2) == Bool.pick(U32, b, 2, 0) : U32}:
  %Equal.sym(Bool, Bool.and(a, False{}), False{}, K.and.f(a)) : {U32{WCon{_, WCon{Bool.and(b, True{}), Word.and(30n, w, Word.zero(30n))}}} == Bool.pick(U32, b, 2, 0) : U32}
  %Equal.sym(Word(30n), Word.and(30n, w, Word.zero(30n)), Word.zero(30n), Wo.and.zero(30n, w)) : {U32{WCon{False{}, WCon{Bool.and(b, True{}), _}}} == Bool.pick(U32, b, 2, 0) : U32}
  two.if(b)

# whether a frame of g gets the flag 1: t has it, and a call that it waits for may be long
def Fork(+t: Bt.BitTree<Fk.Entry>, +u: Gb.Loud(), +g: Nt.Fn) -> Bool:
  Bool.and(Gb.Entry.is_some(Fk.Frames.at(t, g)), Gb.Loud.is(Bt.BitTree.get32(Nt.Fn, u, U32.from_nat(Sl.Fn.num(g))), g))

# STATEMENT AND PROOF: the words that push a frame of the function g, in a body that marks the names ws
def Word.fine() -> Type:
  @+g: Nt.Fn -> @+x: U32 -> @+rest: List<&2, Co.Word32> -> @+t: Bt.BitTree<Fk.Entry> -> @+u: Gb.Loud() -> @+ws: List<&2, Nc.Rejoin> -> {Gb.High.is_frame(x) == True{} : Bool} ->
    Hp.Ex(U32, y => Gc.And({Gb.Words.flags(Con{Co.Word32.fn{g}, Con{Co.Word32.k{x}, rest}}, t, u, ws) == Con{Co.Word32.fn{g}, Con{Co.Word32.k{y}, Gb.Words.flags(rest, t, u, ws)}} : List<&2, Co.Word32>},
      Gc.And(Header(x, y, Fork(t, u, g), Gb.Rejoins.has(ws, g)),
        Gc.And({U32.and(y, 1) == Bool.pick(U32, Fork(t, u, g), 1, 0) : U32}, {U32.and(y, 2) == Bool.pick(U32, Gb.Rejoins.has(ws, g), 2, 0) : U32}))))

def asks(+x: U32, +y: U32, +a: Bool, +b: Bool, h: Header(x, y, a, b)) -> Gc.And(Header(x, y, a, b), Gc.And({U32.and(y, 1) == Bool.pick(U32, a, 1, 0) : U32}, {U32.and(y, 2) == Bool.pick(U32, b, 2, 0) : U32})):
  (+w, (+p, +q)) = h
  ((w, (p, q)), ((%Equal.sym(U32, y, U32{WCon{a, WCon{b, w}}}, q) : {U32.and(_, 1) == Bool.pick(U32, a, 1, 0) : U32}; ask.one(a, b, w)), (%Equal.sym(U32, y, U32{WCon{a, WCon{b, w}}}, q) : {U32.and(_, 2) == Bool.pick(U32, b, 2, 0) : U32}; ask.two(a, b, w))))

def word() -> Word.fine():
  +g => +x => +rest => +t => +u => +ws => +h =>
    (U32.or(x, U32.or(Gb.Flag.of(Fork(t, u, g), 1), Gb.Flag.of(Gb.Rejoins.has(ws, g), 2))),
      ((%Equal.sym(Bool, Gb.High.is_frame(x), True{}, h) : {Con{Co.Word32.fn{g}, Con{Co.Word32.k{Bool.pick(U32, _, U32.or(x, U32.or(Gb.Flag.of(Fork(t, u, g), 1), Gb.Flag.of(Gb.Rejoins.has(ws, g), 2))), x)}, Gb.Words.flags(rest, t, u, ws)}} ==
          Con{Co.Word32.fn{g}, Con{Co.Word32.k{U32.or(x, U32.or(Gb.Flag.of(Fork(t, u, g), 1), Gb.Flag.of(Gb.Rejoins.has(ws, g), 2)))}, Gb.Words.flags(rest, t, u, ws)}} : List<&2, Co.Word32>}; {==}),
        asks(x, U32.or(x, U32.or(Gb.Flag.of(Fork(t, u, g), 1), Gb.Flag.of(Gb.Rejoins.has(ws, g), 2))), Fork(t, u, g), Gb.Rejoins.has(ws, g), flagged(x, Fork(t, u, g), Gb.Rejoins.has(ws, g), h))))

# The table
# ---------

def Bs() -> Data:
  List<&2, Fl.Block>

def Tree() -> Data:
  Bt.BitTree<Fk.Entry>

def Table(+bs: Bs()) -> Tree():
  Fk.Frames.index(bs, Bt.BitTree.none{})

def Key(+f: Nt.Fn) -> U32:
  U32.from_nat(Sl.Fn.num(f))

# whether a helper may enter the block a with a hole
def Quiet(+a: Fl.Block, +b: Bool) -> Data:
  {Fk.Block.is_quiet(a) == b : Bool}

# e is the entry of a frame block of bs with the name f, has the names that this block marks, and the block is quiet
def Of(+bs: Bs(), +f: Nt.Fn, +e: Fk.Entry) -> Data:
  Hp.Ex(Bs(), xs => Hp.Ex(Nat, n => Hp.Ex(Fl.Code, c => Hp.Ex(Bs(), ys => Gc.And({bs == List.append(&2, Fl.Block, xs, Con{Fl.Block{f, Fl.Way.frame{}, n, c}, ys}) : Bs()},
    Gc.And({e == Fk.Entry{Fl.Block{f, Fl.Way.frame{}, n, c}, Wk.Marks(Fl.Block{f, Fl.Way.frame{}, n, c})} : Fk.Entry}, Quiet(Fl.Block{f, Fl.Way.frame{}, n, c}, True{})))))))

# STATEMENT: what the table has for the name f is of a frame block with this name
def Table.fine() -> Type:
  @+bs: Bs() -> @+f: Nt.Fn -> @+e: Fk.Entry -> {Fk.Frames.at(Table(bs), f) == Some{e} : Maybe<&2, Fk.Entry>} -> Of(bs, f, e)

def Before(+all: Bs(), +t: Tree(), +f: Nt.Fn, +e: Fk.Entry) -> Type:
  {Fk.Frames.at(t, f) == Some{e} : Maybe<&2, Fk.Entry>} -> Of(all, f, e)

# the block g with the marks ws is what the table has at the key of f
def hit.if(b: Bool, +all: Bs(), +xs: Bs(), +ys: Bs(), +g: Nt.Fn, +n: Nat, +c: Fl.Code, +ws: List<&2, Nc.Rejoin>, +f: Nt.Fn, +e: Fk.Entry, +q: {all == List.append(&2, Fl.Block, xs, Con{Fl.Block{g, Fl.Way.frame{}, n, c}, ys}) : Bs()}, +m: {Wk.Marks(Fl.Block{g, Fl.Way.frame{}, n, c}) == ws : List<&2, Nc.Rejoin>},
  +z: Quiet(Fl.Block{g, Fl.Way.frame{}, n, c}, True{}), +i: {Nt.Fn.is_eq(f, g) == b : Bool}, h: {Bool.pick(Maybe<&2, Fk.Entry>, b, Some{Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, ws}}, None{}) == Some{e} : Maybe<&2, Fk.Entry>}) -> Of(all, f, e):
  match b:
    case True{}:
      %Equal.sym(Nt.Fn, f, g, Sa.fn.eq(f, g, i)) : Of(all, _, e)
      (xs, (n, (c, (ys, (q, (Equal.trans(Fk.Entry, e, Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, ws}, Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, Wk.Marks(Fl.Block{g, Fl.Way.frame{}, n, c})}, Equal.sym(Fk.Entry, Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, ws}, e, K.some.inj(Fk.Entry, Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, ws}, e, h)),
        Equal.cong(List<&2, Nc.Rejoin>, Fk.Entry, z => Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, z}, ws, Wk.Marks(Fl.Block{g, Fl.Way.frame{}, n, c}), Equal.sym(List<&2, Nc.Rejoin>, Wk.Marks(Fl.Block{g, Fl.Way.frame{}, n, c}), ws, m))), z))))))
    case False{}:
      K.none.some(Fk.Entry, Of(all, f, e), e, h)

def set.if(b: Bool, +all: Bs(), +xs: Bs(), +ys: Bs(), +g: Nt.Fn, +n: Nat, +c: Fl.Code, +ws: List<&2, Nc.Rejoin>, +t: Tree(), +f: Nt.Fn, +e: Fk.Entry, +q: {all == List.append(&2, Fl.Block, xs, Con{Fl.Block{g, Fl.Way.frame{}, n, c}, ys}) : Bs()}, +m: {Wk.Marks(Fl.Block{g, Fl.Way.frame{}, n, c}) == ws : List<&2, Nc.Rejoin>},
  +z: Quiet(Fl.Block{g, Fl.Way.frame{}, n, c}, True{}), +i: {U32.is_eq(Key(f), Key(g)) == b : Bool}, h: {Fk.Frames.at(Bt.BitTree.set32(Fk.Entry, t, Key(g), Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, ws}), f) == Some{e} : Maybe<&2, Fk.Entry>}, k: Before(all, t, f, e)) -> Of(all, f, e):
  match b:
    case True{}:
      hit.if(Nt.Fn.is_eq(f, g), all, xs, ys, g, n, c, ws, f, e, q, m, z, {==}, (%Bp.get32.set(Fk.Entry, Key(g), Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, ws}, t) : {Fk.Entry.at(f, _) == Some{e} : Maybe<&2, Fk.Entry>};
        %Su.u32.eq(Key(f), Key(g), i) : {Fk.Entry.at(f, Bt.BitTree.get32(Fk.Entry, Bt.BitTree.set32(Fk.Entry, t, Key(g), Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, ws}), _)) == Some{e} : Maybe<&2, Fk.Entry>}; h))
    case False{}:
      k((%Bp.get32.other(Fk.Entry, Key(f), Key(g), Fk.Entry{Fl.Block{g, Fl.Way.frame{}, n, c}, ws}, t, i) : {Fk.Entry.at(f, _) == Some{e} : Maybe<&2, Fk.Entry>}; h))

def add.if(fits: Bool, y: Bool, ws: List<&2, Nc.Rejoin>, +all: Bs(), +xs: Bs(), +ys: Bs(), +g: Nt.Fn, +n: Nat, +c: Fl.Code, +t: Tree(), +f: Nt.Fn, +e: Fk.Entry, +q: {all == List.append(&2, Fl.Block, xs, Con{Fl.Block{g, Fl.Way.frame{}, n, c}, ys}) : Bs()}, +m: {Wk.Marks(Fl.Block{g, Fl.Way.frame{}, n, c}) == ws : List<&2, Nc.Rejoin>},
  +z: Quiet(Fl.Block{g, Fl.Way.frame{}, n, c}, y), h: {Fk.Frames.at(Fk.Frames.add(fits && y, Sl.Fn.num(g), Fl.Block{g, Fl.Way.frame{}, n, c}, ws, t), f) == Some{e} : Maybe<&2, Fk.Entry>}, k: Before(all, t, f, e)) -> Of(all, f, e):
  match fits y ws:
    case True{} True{} Con{+w, +rest}:
      set.if(U32.is_eq(Key(f), Key(g)), all, xs, ys, g, n, c, Con{w, rest}, t, f, e, q, m, z, {==}, h, k)
    case True{} True{} Nil{}:
      k(h)
    case True{} False{} Con{_, _}:
      k(h)
    case True{} False{} Nil{}:
      k(h)
    case False{} _ Con{_, _}:
      k(h)
    case False{} _ Nil{}:
      k(h)

def next.block(+all: Bs(), +xs: Bs(), +b: Fl.Block, +ys: Bs(), q: {all == List.append(&2, Fl.Block, xs, Con{b, ys}) : Bs()}) -> {all == List.append(&2, Fl.Block, List.append(&2, Fl.Block, xs, [b]), ys) : Bs()}:
  Equal.trans(Bs(), all, List.append(&2, Fl.Block, xs, Con{b, ys}), List.append(&2, Fl.Block, List.append(&2, Fl.Block, xs, [b]), ys), q, Equal.sym(Bs(), List.append(&2, Fl.Block, List.append(&2, Fl.Block, xs, [b]), ys), List.append(&2, Fl.Block, xs, Con{b, ys}), K.app.assoc(Fl.Block, xs, [b], ys)))

def index.at(bs: Bs(), +all: Bs(), +xs: Bs(), +t: Tree(), +f: Nt.Fn, +e: Fk.Entry, +q: {all == List.append(&2, Fl.Block, xs, bs) : Bs()}, h: {Fk.Frames.at(Fk.Frames.index(bs, t), f) == Some{e} : Maybe<&2, Fk.Entry>}, k: Before(all, t, f, e)) -> Of(all, f, e):
  match bs:
    case Nil{}:
      k(h)
    case Con{Fl.Block{+g, Fl.Way.frame{}, +n, +c}, +rest}:
      index.at(rest, all, List.append(&2, Fl.Block, xs, [Fl.Block{g, Fl.Way.frame{}, n, c}]), Fk.Frames.add(Nt.Nat.fits(Sl.Fn.num(g)) && Fk.Block.is_quiet(Fl.Block{g, Fl.Way.frame{}, n, c}), Sl.Fn.num(g), Fl.Block{g, Fl.Way.frame{}, n, c}, Wk.Marks(Fl.Block{g, Fl.Way.frame{}, n, c}), t), f, e, next.block(all, xs, Fl.Block{g, Fl.Way.frame{}, n, c}, rest, q), h,
        i => add.if(Nt.Nat.fits(Sl.Fn.num(g)), Fk.Block.is_quiet(Fl.Block{g, Fl.Way.frame{}, n, c}), Wk.Marks(Fl.Block{g, Fl.Way.frame{}, n, c}), all, xs, rest, g, n, c, t, f, e, q, {==}, {==}, i, k))
    case Con{Fl.Block{+g, Fl.Way.run{}, +n, +c}, +rest}:
      index.at(rest, all, List.append(&2, Fl.Block, xs, [Fl.Block{g, Fl.Way.run{}, n, c}]), t, f, e, next.block(all, xs, Fl.Block{g, Fl.Way.run{}, n, c}, rest, q), h, k)
    case Con{Fl.Block{+g, Fl.Way.exp{}, +n, +c}, +rest}:
      index.at(rest, all, List.append(&2, Fl.Block, xs, [Fl.Block{g, Fl.Way.exp{}, n, c}]), t, f, e, next.block(all, xs, Fl.Block{g, Fl.Way.exp{}, n, c}, rest, q), h, k)
    case Con{Fl.Block{+g, Fl.Way.fun{+d}, +n, +c}, +rest}:
      index.at(rest, all, List.append(&2, Fl.Block, xs, [Fl.Block{g, Fl.Way.fun{d}, n, c}]), t, f, e, next.block(all, xs, Fl.Block{g, Fl.Way.fun{d}, n, c}, rest, q), h, k)

def table() -> Table.fine():
  +bs => +f => +e => h => index.at(bs, bs, Nil{}, Bt.BitTree.none{}, f, e, {==}, h, i => K.none.some(Fk.Entry, Of(bs, f, e), e, (%Bp.get32.none(Fk.Entry, Key(f)) : {Fk.Entry.at(f, _) == Some{e} : Maybe<&2, Fk.Entry>}; i)))

# The flag 1 in the program
# -------------------------

# STATEMENT: a header with the flag 1 is one of a frame whose block is in the program and is quiet
def Flag.fine() -> Type:
  @+bs: Bs() -> @+u: Gb.Loud() -> @+g: Nt.Fn -> {Fork(Table(bs), u, g) == True{} : Bool} -> Hp.Ex(Fk.Entry, e => Of(bs, g, e))

def entry.of(m: Maybe<&2, Fk.Entry>, h: {Gb.Entry.is_some(m) == True{} : Bool}) -> Hp.Ex(Fk.Entry, e => {m == Some{e} : Maybe<&2, Fk.Entry>}):
  match m:
    case Some{+e}:
      (e, {==})
    case None{}:
      K.ff(Hp.Ex(Fk.Entry, e => {None{} == Some{e} : Maybe<&2, Fk.Entry>}), h)

def flag.of(+bs: Bs(), +g: Nt.Fn, h: Hp.Ex(Fk.Entry, e => {Fk.Frames.at(Table(bs), g) == Some{e} : Maybe<&2, Fk.Entry>})) -> Hp.Ex(Fk.Entry, e => Of(bs, g, e)):
  (+e, q) = h
  (e, table()(bs, g, e, q))

def flag() -> Flag.fine():
  +bs => +u => +g => h => flag.of(bs, g, entry.of(Fk.Frames.at(Table(bs), g), K.and.l(Gb.Entry.is_some(Fk.Frames.at(Table(bs), g)), Gb.Loud.is(Bt.BitTree.get32(Nt.Fn, u, U32.from_nat(Sl.Fn.num(g))), g), h)))
