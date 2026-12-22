# Build: every function has the right origin
# ==========================================
#
# The module of a book is that of the program of its walk (walk_book.bend). Read back, it has
# the functions of this program (walk_module.bend), and each home of it has the object that
# the compiler makes of its def.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/bytes.bend as By
import ../../shared/wasm/num.bend as Nw
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Select/impl.bend as Sl
import ../../Select/proofs/spec.bend as Ss
import ../../Select/proofs/source.bend as Se
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/spec.bend as Ls
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_known.bend as Nk
import ../impl.bend as Bd
import ../spec.bend as Sp
import ../program.bend as Bp
import ./kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_ok.bend as O
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./walk_module.bend as Mo
import ./walk_same.bend as Sa
import ./walk_sound.bend as So

# Programs, read back
# -------------------

# what the laws of the numbers say of the size, for any functions ss
def small.of(+ss: List<&2, Nu.Slot>, h: {Nw.fits(27n, List.length(&2, Nu.Slot, ss)) == True{} : Bool} & {Nw.fits(32n, Nat.add(5n, Nu.Slots.size(ss))) == True{} : Bool} &
  {Nw.fits(32n, Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.names(ss, 0))))) == True{} : Bool} & {U32.is_lt(Nu.Slots.top(ss, 0), 32768) == True{} : Bool}) -> Mo.Small(ss):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def functions.of(+l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nu.Part>) -> {Sp.Slots.functions(Nu.Linked.slots(l), rt, ps, l) == Sp.Linked.functions(l, rt, ps) : List<&2, Sp.Function>}:
  {==}

def linked.read(+rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool},
  known: Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps}), sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, rt}, ps})) ->
  {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(rt, ps))) == Some{Sp.Linked.functions(Nu.Parts.linked(rt, ps), rt, ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  %functions.of(Nu.Parts.linked(rt, ps), rt, ps) : {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(rt, ps))) == Some{_} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(List<&2, Word(8n)>, Lk.Linked.bytes(Nu.Parts.linked(rt, ps)), Nu.Slots.module(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps)), Nu.the_module_is_its_functions(rt, ps, new, fits)) :
    {Sp.Module.functions(_) == Some{Sp.Slots.functions(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps))} : Maybe<&2, List<&2, Sp.Function>>}
  Mo.slots.read(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps), So.slots.sized(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps}, known, sized),
    small.of(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.a_module_that_fits_is_small(rt, ps, new, fits)))

# Modules of homes
# ----------------

# what the law says of the module w of the homes ps. m: what the compiler makes the
# functions of; own: its own ones
def Read(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, -own: Ob.Obj, -w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nu.Part>, ps => Sigma<&2, &2, Sp.Parts.are_made(ps, m, t), _ => Sigma<&2, &2, {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, own}]) == True{} : Bool}, _ =>
    Sigma<&2, &2, Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Nu.Part{Nt.Home.rt{}, own}, ps}), _ =>
      {Sp.Module.functions(w) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}>>>>

# each function that the linker puts at a number is one of the program: a fact on the numbers
def Numbers() -> Type:
  @+rt: Ob.Obj -> @+ps: List<&2, Nu.Part> -> @new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, rt}]) == True{} : Bool} -> @fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool} ->
    Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps})

def known.of(ss: List<&2, Nu.Slot>, -ps: List<&2, Nu.Part>, h: Nk.Slots.known(ss, ps)) -> Sp.Slots.are_of(ss, ps):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Nu.Slot.empty{}, +rest}:
      known.of(rest, ps, h)
    case Con{Nu.Slot.fn{+g, +u, +b}, +rest}:
      ((+o, (e, f)), k) = h
      (o, (e, (f, known.of(rest, ps, k))))

def bytes.or(m: Maybe<&2, List<&2, Word(8n)>>, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Some{w}:
      w
    case None{}:
      d

def some.eq(+x: List<&2, Word(8n)>, +w: List<&2, Word(8n)>, e: {Some{x} == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> {x == w : List<&2, Word(8n)>}:
  Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, m => bytes.or(m, w), Some{x}, Some{w}, e)

def module.if(b: Bool, +l: Lk.Linked, +w: List<&2, Word(8n)>, e: {Lk.Linked.module.if(b, l) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> K.P2({b == True{} : Bool}, {Lk.Linked.bytes(l) == w : List<&2, Word(8n)>}):
  match b:
    case True{}:
      ({==}, some.eq(Lk.Linked.bytes(l), w, e))
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {Lk.Linked.bytes(l) == w : List<&2, Word(8n)>}), Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => Maybe.is_some(&2, List<&2, Word(8n)>, m), None{}, Some{w}, e))

def module.of(+l: Lk.Linked) -> {Lk.Linked.module(l) == Lk.Linked.module.if(Lk.Linked.fits(l), l) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

# a program with a module fits, and the module is its bytes
def module.fits(+l: Lk.Linked, +w: List<&2, Word(8n)>, e: {Lk.Linked.module(l) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> K.P2({Lk.Linked.fits(l) == True{} : Bool}, {Lk.Linked.bytes(l) == w : List<&2, Word(8n)>}):
  module.if(Lk.Linked.fits(l), l, w, (%module.of(l) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

def parts.fit(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, own}]) == True{} : Bool},
  sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, own}, ps}), +known: Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Nu.Part{Nt.Home.rt{}, own}, ps}),
  +fits: {Lk.Linked.fits(Nu.Parts.linked(own, ps)) == True{} : Bool}, q: {Lk.Linked.bytes(Nu.Parts.linked(own, ps)) == w : List<&2, Word(8n)>}) -> Read(m, t, own, w):
  (ps, (made, (new, (known.of(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Nu.Part{Nt.Home.rt{}, own}, ps}, known),
    (%q : {Sp.Module.functions(_) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}; linked.read(own, ps, new, fits, known, sized))))))

def parts.if(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, own}]) == True{} : Bool},
  sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, own}, ps}), known: Numbers(), h: K.P2({Lk.Linked.fits(Nu.Parts.linked(own, ps)) == True{} : Bool}, {Lk.Linked.bytes(Nu.Parts.linked(own, ps)) == w : List<&2, Word(8n)>})) -> Read(m, t, own, w):
  (+fits, q) = h
  parts.fit(m, t, own, ps, w, made, new, sized, known(own, ps, new, fits), fits, q)

# FACT: the module w of the homes ps
def parts.read(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, own}]) == True{} : Bool},
  sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, own}, ps}), known: Numbers(), e: {Lk.Linked.module(Nu.Parts.linked(own, ps)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Read(m, t, own, w):
  parts.if(m, t, own, ps, w, made, new, sized, known, module.fits(Nu.Parts.linked(own, ps), w, e))

# Books
# -----

# what Object makes for a side of a def has the size of its bytes
def made.sized(m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, +o: Ob.Obj, e: {Sp.Def.obj(kn, s, m) == Some{o} : Maybe<&2, Ob.Obj>}) -> So.Bodies.sized(Lk.Obj.bodies(o)):
  match m:
    case Some{+d}:
      %Equal.sym(Ob.Obj, o, Ob.Obj.of(Sl.Blocks.funs(Bp.Def.blocks(kn, s, d))), Wp.obj.blocks(kn, s, d, o, e)) : So.Bodies.sized(Lk.Obj.bodies(_))
      So.bodies.sized(Ob.Obj.of(Sl.Blocks.funs(Bp.Def.blocks(kn, s, d))), So.of.sized(Sl.Blocks.funs(Bp.Def.blocks(kn, s, d))))
    case None{}:
      Wp.none.some(So.Bodies.sized(Lk.Obj.bodies(o)), o, e)

def items.sized(qs: List<&2, H.Item>, +r: List<&2, Nu.Part>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, -ss: List<&2, Nt.Home>, h: S.Items.ok(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g)), g: So.Parts.sized(r)) -> So.Parts.sized(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      g
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      items.sized(rest, Con{Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r}, t, kn, ss, o, (made.sized(Nm.Trie.get(Bk.Def, k, t), kn, s, S.Seen.obj(v), e), g))

# a walk k of a book, and the module w of what it links. rs: the functions of the runtime;
# fs: those that start the program
def walk.read(+rs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, +w: List<&2, Word(8n)>, +k: Bd.Walk<Bd.Book>, +ss: List<&2, Nt.Home>,
  h: O.Walked(Bd.Book, k, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => {y == Bd.Book{t, kn} : Bd.Book}), known: Numbers(),
  e: {Lk.Linked.module(Bd.Walk.linked(k, Lk.Runtime.with(Ob.Obj.of(rs), fs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Read(Sp.Made.book{kn}, t, Lk.Runtime.with(Ob.Obj.of(rs), fs), w):
  (+qs, +x) = h
  +own = Lk.Runtime.with(Ob.Obj.of(rs), fs)
  +io = {Wp.facts.items(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), Wp.walk.facts(k, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => {y == Bd.Book{t, kn} : Bd.Book}, qs, x)) : S.Items.ok(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g))}
  parts.read(Sp.Made.book{kn}, t, own, Wb.Items.parts(qs, Nil{}), w, Sa.parts.made(qs, Nil{}, t, kn, ss, io, Unit{}), Sa.parts.once(qs, own, E.ok.once(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), io)),
    (So.bodies.sized(own, So.with.sized(rs, fs)), items.sized(qs, Nil{}, t, kn, ss, io, Unit{})), known,
    (%Wb.linked.same(k, own, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => {y == Bd.Book{t, kn} : Bd.Book}, x) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

# FACT: a module of the book ds
def book.read(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, known: Numbers(), e: {Bd.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Read(Sp.Made.book{Bd.Known.of(n, ds)}, Bd.Defs.of(ds), Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(Bd.Known.of(n, ds))), w):
  +kn = Bd.Known.of(n, ds)
  +t = Bd.Defs.of(ds)
  +ss = Ob.Obj.homes(Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(kn)), Nil{})
  walk.read(rs, Bd.Start.funs(kn), t, kn, w, Bd.Program.walk(~Bd.Book, ~Bd.Book.get, t, ss, Bd.Book{t, kn}), ss, Wb.book.walk(Bd.Book{t, kn}, ss), known,
    (%Wp.book.same(Ob.Obj.of(rs), t, kn) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

# No book
# -------

# the function that starts a program that ends at once with the status s
def Status.start(s: Nt.Wd) -> List<&2, Nt.Fun>:
  [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{s}}}]

def status.own(+rt: Ob.Obj, +s: Nt.Wd) -> {Lk.Runtime.with(rt, Status.start(s)) == Bd.Status.runtime(rt, s) : Ob.Obj}:
  {==}

# FACT: the module of no book. fits: it has one
def status.read(+rs: List<&2, Nt.Fun>, +t: Nm.Trie<Bk.Def>, +w: List<&2, Word(8n)>, known: Numbers(), fits: {Lk.Linked.module(Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), Nil{})) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Read(Sp.Made.none{}, t, Bd.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), w):
  +own = Bd.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory())
  parts.read(Sp.Made.none{}, t, own, Nil{}, w, Unit{}, {==},
    (So.bodies.sized(own, (%status.own(Ob.Obj.of(rs), Nt.Status.memory()) : So.Bodies.sized(Oj.Obj.bs(_)); So.with.sized(rs, Status.start(Nt.Status.memory())))), Unit{}), known, fits)

# The law
# -------

# the module w of the book ds, by what the compiler tried
def Any(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, -w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Sp.Tried, c => Read(Sp.Tried.made(c, n, ds), Bd.Defs.of(ds), Sp.Made.own(Sp.Tried.made(c, n, ds), rt), w)>

def own.book(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(n, ds))) == Sp.Made.own(Sp.Tried.made(Sp.Tried.book{}, n, ds), rt) : Ob.Obj}:
  {==}

def own.plain(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(0n, ds))) == Sp.Made.own(Sp.Tried.made(Sp.Tried.plain{}, n, ds), rt) : Ob.Obj}:
  {==}

def own.none(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Status.runtime(rt, Nt.Status.memory()) == Sp.Made.own(Sp.Tried.made(Sp.Tried.none{}, n, ds), rt) : Ob.Obj}:
  {==}

def made.book(+n: Nat, +ds: List<&2, Bk.Def>) -> {Sp.Made.book{Bd.Known.of(n, ds)} == Sp.Tried.made(Sp.Tried.book{}, n, ds) : Sp.Made}:
  {==}

def made.plain(+n: Nat, +ds: List<&2, Bk.Def>) -> {Sp.Made.book{Bd.Known.of(0n, ds)} == Sp.Tried.made(Sp.Tried.plain{}, n, ds) : Sp.Made}:
  {==}

def made.none(+n: Nat, +ds: List<&2, Bk.Def>) -> {Sp.Made.none{} == Sp.Tried.made(Sp.Tried.none{}, n, ds) : Sp.Made}:
  {==}

def any.book(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, r: Read(Sp.Made.book{Bd.Known.of(n, ds)}, Bd.Defs.of(ds), Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(n, ds))), w)) -> Any(rt, n, ds, w):
  (Sp.Tried.book{}, (%own.book(rt, n, ds) : Read(Sp.Tried.made(Sp.Tried.book{}, n, ds), Bd.Defs.of(ds), _, w);
    (%made.book(n, ds) : Read(_, Bd.Defs.of(ds), Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(n, ds))), w); r)))

def any.plain(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, r: Read(Sp.Made.book{Bd.Known.of(0n, ds)}, Bd.Defs.of(ds), Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(0n, ds))), w)) -> Any(rt, n, ds, w):
  (Sp.Tried.plain{}, (%own.plain(rt, n, ds) : Read(Sp.Tried.made(Sp.Tried.plain{}, n, ds), Bd.Defs.of(ds), _, w);
    (%made.plain(n, ds) : Read(_, Bd.Defs.of(ds), Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(0n, ds))), w); r)))

def any.none(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, r: Read(Sp.Made.none{}, Bd.Defs.of(ds), Bd.Status.runtime(rt, Nt.Status.memory()), w)) -> Any(rt, n, ds, w):
  (Sp.Tried.none{}, (%own.none(rt, n, ds) : Read(Sp.Tried.made(Sp.Tried.none{}, n, ds), Bd.Defs.of(ds), _, w);
    (%made.none(n, ds) : Read(_, Bd.Defs.of(ds), Bd.Status.runtime(rt, Nt.Status.memory()), w); r)))

def first.some(+w: List<&2, Word(8n)>, -o: Unit -> List<&2, Word(8n)>) -> {w == Bd.Module.first(Some{w}, o) : List<&2, Word(8n)>}:
  {==}

def first.none(+w: List<&2, Word(8n)>) -> {w == Bd.Module.first(None{}, u => w) : List<&2, Word(8n)>}:
  {==}

# m, k: the module of the book, and that without the optimizer; z: that of no book
def cases(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, m: Maybe<&2, List<&2, Word(8n)>>, k: Maybe<&2, List<&2, Word(8n)>>, +z: List<&2, Word(8n)>, known: Numbers(),
  e: {Bd.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(n, ds)) == m : Maybe<&2, List<&2, Word(8n)>>}, f: {Bd.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == k : Maybe<&2, List<&2, Word(8n)>>},
  fits: {Lk.Linked.module(Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), Nil{})) == Some{z} : Maybe<&2, List<&2, Word(8n)>>}) -> Any(Ob.Obj.of(rs), n, ds, Bd.Module.first(m, u => Bd.Module.first(k, v => z))):
  match m k:
    case Some{+w} +k0:
      %first.some(w, u => Bd.Module.first(k0, v => z)) : Any(Ob.Obj.of(rs), n, ds, _)
      any.book(Ob.Obj.of(rs), n, ds, w, book.read(rs, n, ds, w, known, e))
    case None{} Some{+w}:
      %first.none(Bd.Module.first(Some{w}, v => z)) : Any(Ob.Obj.of(rs), n, ds, _)
      %first.some(w, v => z) : Any(Ob.Obj.of(rs), n, ds, _)
      any.plain(Ob.Obj.of(rs), n, ds, w, book.read(rs, 0n, ds, w, known, f))
    case None{} None{}:
      %first.none(Bd.Module.first(None{}, v => z)) : Any(Ob.Obj.of(rs), n, ds, _)
      %first.none(z) : Any(Ob.Obj.of(rs), n, ds, _)
      any.none(Ob.Obj.of(rs), n, ds, z, status.read(rs, Bd.Defs.of(ds), z, known, fits))

def build.same(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bd.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bd.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bd.Status.module(rt, Nt.Status.memory()))) == Bd.Book.build(rt, n, ds) : List<&2, Word(8n)>}:
  {==}

# FACT: the law, for any runtime rs whose program that ends at once has a module
def right(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, known: Numbers(), fits: {Lk.Linked.module(Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), Nil{})) == Some{Bd.Status.module(Ob.Obj.of(rs), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Any(Ob.Obj.of(rs), n, ds, Bd.Book.build(Ob.Obj.of(rs), n, ds)):
  %build.same(Ob.Obj.of(rs), n, ds) : Any(Ob.Obj.of(rs), n, ds, _)
  cases(rs, n, ds, Bd.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Bd.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Bd.Status.module(Ob.Obj.of(rs), Nt.Status.memory()), known, {==}, {==}, fits)

# the same in the words of the law
def right.law(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, h: Any(Ob.Obj.of(rs), n, ds, Bd.Book.build(Ob.Obj.of(rs), n, ds))) -> & c: Sp.Tried -> & ps: List<&2, Nu.Part> ->
  Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}]) == True{} : Bool} &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)), Con{Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bd.Book.build(Ob.Obj.of(rs), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  (c, (ps, (a, (b, (d, e))))) = h
  (c, (ps, (a, (b, (d, e)))))

# The runtime of a compile: its program that ends at once is that of Ss.Status.source
def status.source() -> {Ss.Status.source(False{}) == Ls.Source{Rt.Runtime.funs(), Status.start(Nt.Status.memory()), Nil{}} : Ls.Source}:
  Se.source.same(Ss.Status.source(False{}), Ls.Source{Rt.Runtime.funs(), Status.start(Nt.Status.memory()), Nil{}}, ({==}, ({==}, {==})))

def status.word() -> {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}:
  {==}

def objs.nil() -> {Ls.Parts.objs(Nil{}) == Nil{} : List<&2, Nu.Part>}:
  {==}

def status.fits() -> {Lk.Linked.module(Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory()), Nil{})) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}:
  %status.own(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory()) : {Lk.Linked.module(Nu.Parts.linked(_, Nil{})) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}
  %objs.nil() : {Lk.Linked.module(Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(Rt.Runtime.funs()), Status.start(Nt.Status.memory())), _)) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Lk.Linked, Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(Rt.Runtime.funs()), Status.start(Nt.Status.memory())), Ls.Parts.objs(Nil{})), Ls.Source.linked(Ls.Source{Rt.Runtime.funs(), Status.start(Nt.Status.memory()), Nil{}}),
    Wp.source.linked(Rt.Runtime.funs(), Status.start(Nt.Status.memory()), Nil{})) : {Lk.Linked.module(_) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Lk.Linked.module(Ls.Source.linked(Ls.Source{Rt.Runtime.funs(), Status.start(Nt.Status.memory()), Nil{}})), Ls.Source.module(Ls.Source{Rt.Runtime.funs(), Status.start(Nt.Status.memory()), Nil{}}),
    Wp.source.module(Ls.Source{Rt.Runtime.funs(), Status.start(Nt.Status.memory()), Nil{}})) : {_ == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}
  %status.source() : {Ls.Source.module(_) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}
  %status.word() : {Ls.Source.module(Ss.Status.source(False{})) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _)} : Maybe<&2, List<&2, Word(8n)>>}
  Bp.module.status(False{})

# LAW
def Sp.every_function_has_the_right_origin(n, ds):
  right.law(Rt.Runtime.funs(), n, ds, right(Rt.Runtime.funs(), n, ds, rt => ps => new => fits => Nk.slots.known(rt, ps, new, fits), status.fits()))
