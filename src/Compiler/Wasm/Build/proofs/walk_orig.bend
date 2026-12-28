# Build: every function has the right origin
# ==========================================
#
# The module of a book is that of the program of its walk (walk_book.bend). Read back, it has
# the functions of this program (walk_module.bend), and each home of it has the object that
# the compiler makes of its def.

import Base
import ../../../../Book/impl.bend as Bk
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/num.bend as Nw
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Select/impl.bend as Sl
import ../../../Select/proofs/spec.bend as Ss
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_known.bend as Nk
import ../../../Build/impl.bend as Bd
import ../spec.bend as Sp
import ../../../Build/program.bend as Bp
import ../../../Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_ok.bend as O
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./walk_module.bend as Mo
import ./walk_short.bend as Sh
import ./walk_same.bend as Sa
import ./walk_sound.bend as So
import ./status.bend as St
import ../../Link/proofs/module_laws.bend as ModuleLaws
import ../../Link/proofs/fn_laws.bend as FnLaws
import ../impl.bend as Bui

# Programs, read back
# -------------------

# what the laws of the numbers say of the size, for any functions ss of a program l
def small.of(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, h: {Nw.fits(27n, List.length(&2, Nu.Slot, ss)) == True{} : Bool} & {Nw.fits(32n, Nat.add(5n, Nu.Slots.size(ss))) == True{} : Bool} &
  {Nw.fits(32n, Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))))) == True{} : Bool} & {U32.is_lt(Nu.Slots.top(ss, 0), 32768) == True{} : Bool}) -> Mo.Small(ss, l):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def small.len(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, h: Mo.Small(ss, l)) -> {Nw.fits(32n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}:
  (a, _) = h
  Nw.fits.more(27n, 5n, List.length(&2, Nu.Slot, ss), a)

# an object with some function has the function 0
def body.first(bs: List<&2, Ob.Body>, u: Nat, -b: Ob.Body, e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}) -> Sigma<&2, &2, Ob.Body, a => {List.get(&2, Ob.Body, bs, 0n) == Some{a} : Maybe<&2, Ob.Body>}>:
  match bs:
    case Nil{}:
      Nk.some.no(Sigma<&2, &2, Ob.Body, a => {List.get(&2, Ob.Body, Nil{}, 0n) == Some{a} : Maybe<&2, Ob.Body>}>, Ob.Body, b, e)
    case Con{+a, _}:
      (a, {==})

def each.at(+h: Nt.Home, +o: Ob.Obj, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool},
  e: {Nu.Parts.find(Con{Nu.Part{Nt.Home.rt{}, rt}, ps}, h) == Some{o} : Maybe<&2, Ob.Obj>}, f: Sigma<&2, &2, Ob.Body, a => {List.get(&2, Ob.Body, Lk.Obj.bodies(o), 0n) == Some{a} : Maybe<&2, Ob.Body>}>) ->
  Sigma<&2, &2, Ob.Body, b => {List.get(&2, Nu.Slot, Nu.Linked.slots(Nu.Parts.linked(rt, ps)), U32.to_nat(Nu.Num.fn(Nu.Parts.linked(rt, ps), h, 0n))) == Some{Nu.Slot.fn{h, 0n, b}} : Maybe<&2, Nu.Slot>}>:
  (+a, g) = f
  (a, Nu.a_function_is_at_its_number(rt, ps, new, fits, h, o, 0n, a, e, g))

# the function 0 of each home is at its number
def each.of(ms: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool},
  k: Nk.Slots.known(ms, Con{Nu.Part{Nt.Home.rt{}, rt}, ps})) -> Sh.Each(ms, Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{Nu.Slot.fn{+h, +u, +b}, +rest}:
      ((+o, (e, g)), r) = k
      Sh.each.con(h, u, b, rest, Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps), each.at(h, o, rt, ps, new, fits, e, body.first(Lk.Obj.bodies(o), u, b, g)), each.of(rest, rt, ps, new, fits, r))
    case Con{Nu.Slot.empty{}, +rest}:
      Sh.each.skip(rest, Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps), each.of(rest, rt, ps, new, fits, k))

def functions.of(+l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nu.Part>) -> {Sp.Slots.functions(Nu.Linked.slots(l), rt, ps, l) == Sp.Linked.functions(l, rt, ps) : List<&2, Sp.Function>}:
  {==}

def linked.read(+rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool},
  +known: Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps}), sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, rt}, ps})) ->
  {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(rt, ps))) == Some{Sp.Linked.functions(Nu.Parts.linked(rt, ps), rt, ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  +s = {small.of(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps), Nu.a_module_that_fits_is_small(rt, ps, new, fits)) : Mo.Small(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps))}
  %functions.of(Nu.Parts.linked(rt, ps), rt, ps) : {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(rt, ps))) == Some{_} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(List<&2, Word(8n)>, Lk.Linked.bytes(Nu.Parts.linked(rt, ps)), Nu.Slots.module(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps)), Nu.the_module_is_its_functions(rt, ps, new, fits)) :
    {Sp.Module.functions(_) == Some{Sp.Slots.functions(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps))} : Maybe<&2, List<&2, Sp.Function>>}
  Mo.slots.read(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps), So.slots.sized(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps}, known, sized), s,
    Sh.named.right(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps), small.len(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps), s), each.of(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, new, fits, known)))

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
      %Equal.sym(Ob.Obj, o, Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))), Wp.obj.blocks(kn, s, d, o, e)) : So.Bodies.sized(Lk.Obj.bodies(_))
      So.bodies.sized(Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))), So.of.sized(Sl.Home.funs(Bp.Def.blocks(kn, s, d))))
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
def walk.read(+rs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, +w: List<&2, Word(8n)>, +k: Bui.Walk<Bd.Book>, +ss: List<&2, Nt.Home>,
  h: O.Walked(Bd.Book, k, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => q => {y == Bd.Book{t, kn} : Bd.Book}), known: Numbers(),
  e: {Lk.Linked.module(Bui.Walk.linked(k, Lk.Runtime.with(Ob.Obj.of(rs), fs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Read(Sp.Made.book{kn}, t, Lk.Runtime.with(Ob.Obj.of(rs), fs), w):
  (+qs, +x) = h
  +own = Lk.Runtime.with(Ob.Obj.of(rs), fs)
  +io = {Wp.facts.items(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), Wp.walk.facts(k, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => q => {y == Bd.Book{t, kn} : Bd.Book}, qs, x)) : S.Items.ok(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g))}
  parts.read(Sp.Made.book{kn}, t, own, Wb.Items.parts(qs, Nil{}), w, Sa.parts.made(qs, Nil{}, t, kn, ss, io, Unit{}), Sa.parts.once(qs, own, E.ok.once(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), io)),
    (So.bodies.sized(own, So.with.sized(rs, fs)), items.sized(qs, Nil{}, t, kn, ss, io, Unit{})), known,
    (%Wb.linked.same(k, own, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => q => {y == Bd.Book{t, kn} : Bd.Book}, x) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

# FACT: a module of the book ds
def book.read(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, known: Numbers(), e: {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Read(Sp.Made.book{Bd.Known.of(n, ds)}, Bd.Defs.of(ds), Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(Bd.Known.of(n, ds))), w):
  +kn = Bd.Known.of(n, ds)
  +t = Bd.Defs.of(ds)
  +ss = Ob.Obj.homes(Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(kn)), Nil{})
  walk.read(rs, Bd.Start.funs(kn), t, kn, w, Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t, ss, Bd.Book{t, kn}), ss, Wb.book.walk(Bd.Book{t, kn}, ss), known,
    (%Wp.book.same(Ob.Obj.of(rs), t, kn) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

# No book
# -------

# FACT: the module of no book. fits: it has one
def status.read(+rs: List<&2, Nt.Fun>, +t: Nm.Trie<Bk.Def>, +w: List<&2, Word(8n)>, known: Numbers(), fits: {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), Nil{})) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Read(Sp.Made.none{}, t, Bui.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), w):
  +own = Bui.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory())
  parts.read(Sp.Made.none{}, t, own, Nil{}, w, Unit{}, {==},
    (So.bodies.sized(own, (%St.status.own(Ob.Obj.of(rs), Nt.Status.memory()) : So.Bodies.sized(Oj.Obj.bs(_)); So.with.sized(rs, St.Status.start(Nt.Status.memory())))), Unit{}), known, fits)

# The law
# -------

# the module w of the book ds, by what the compiler tried
def Any(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, -w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Sp.Tried, c => Read(Sp.Tried.made(c, n, ds), Bd.Defs.of(ds), Sp.Made.own(Sp.Tried.made(c, n, ds), rt), w)>

def own.book(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(n, ds))) == Sp.Made.own(Sp.Tried.made(Sp.Tried.book{}, n, ds), rt) : Ob.Obj}:
  {==}

def own.plain(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(0n, ds))) == Sp.Made.own(Sp.Tried.made(Sp.Tried.plain{}, n, ds), rt) : Ob.Obj}:
  {==}

def own.none(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Bui.Status.runtime(rt, Nt.Status.memory()) == Sp.Made.own(Sp.Tried.made(Sp.Tried.none{}, n, ds), rt) : Ob.Obj}:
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

def any.none(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, r: Read(Sp.Made.none{}, Bd.Defs.of(ds), Bui.Status.runtime(rt, Nt.Status.memory()), w)) -> Any(rt, n, ds, w):
  (Sp.Tried.none{}, (%own.none(rt, n, ds) : Read(Sp.Tried.made(Sp.Tried.none{}, n, ds), Bd.Defs.of(ds), _, w);
    (%made.none(n, ds) : Read(_, Bd.Defs.of(ds), Bui.Status.runtime(rt, Nt.Status.memory()), w); r)))

def first.some(+w: List<&2, Word(8n)>, -o: Unit -> List<&2, Word(8n)>) -> {w == Bd.Module.first(Some{w}, o) : List<&2, Word(8n)>}:
  {==}

def first.none(+w: List<&2, Word(8n)>) -> {w == Bd.Module.first(None{}, u => w) : List<&2, Word(8n)>}:
  {==}

# m, k: the module of the book, and that without the optimizer; z: that of no book
def cases(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, m: Maybe<&2, List<&2, Word(8n)>>, k: Maybe<&2, List<&2, Word(8n)>>, +z: List<&2, Word(8n)>, known: Numbers(),
  e: {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(n, ds)) == m : Maybe<&2, List<&2, Word(8n)>>}, f: {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == k : Maybe<&2, List<&2, Word(8n)>>},
  fits: {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), Nil{})) == Some{z} : Maybe<&2, List<&2, Word(8n)>>}) -> Any(Ob.Obj.of(rs), n, ds, Bd.Module.first(m, u => Bd.Module.first(k, v => z))):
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

# Two defs as functions, opened: so the kernel finds equal text after one step, and evaluates no program
def build.of() -> {Bui.Book.build.of == (+r => +t => +k => Bd.Module.first(Bui.Book.module(r, t, k), u => Bd.Module.first(Bui.Book.module(r, t, Bd.Known.plain(k)), v => Bui.Status.module(r, Nt.Status.memory())))) : @+rt: Ob.Obj -> @+t: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> List<&2, Word(8n)>}:
  {==}

def build.fun() -> {Bui.Book.build == (r => m => +es => Bui.Book.build.of(r, Bd.Defs.of(es), Bd.Known.of(m, es))) : @rt: Ob.Obj -> @n: Nat -> @+ds: List<&2, Bk.Def> -> List<&2, Word(8n)>}:
  {==}

def plain.of(+n: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.plain(Bd.Known.of(n, ds)) == Bd.Known.of(0n, ds) : Bd.Known}:
  {==}

def build.same(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, n, ds) : List<&2, Word(8n)>}:
  %Equal.sym(@rt: Ob.Obj -> @n: Nat -> @+ds: List<&2, Bk.Def> -> List<&2, Word(8n)>, Bui.Book.build, (r => m => +es => Bui.Book.build.of(r, Bd.Defs.of(es), Bd.Known.of(m, es))), build.fun()) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) == _(rt, n, ds) : List<&2, Word(8n)>}
  %Equal.sym(@+rt: Ob.Obj -> @+t: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> List<&2, Word(8n)>, Bui.Book.build.of, (+r => +t => +k => Bd.Module.first(Bui.Book.module(r, t, k), u => Bd.Module.first(Bui.Book.module(r, t, Bd.Known.plain(k)), v => Bui.Status.module(r, Nt.Status.memory())))), build.of()) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) == _(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)) : List<&2, Word(8n)>}
  %plain.of(n, ds) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), _), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(n, ds))), v => Bui.Status.module(rt, Nt.Status.memory()))) : List<&2, Word(8n)>}
  {==}

# FACT: the law, for any runtime rs whose program that ends at once has a module
def right(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, known: Numbers(), fits: {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(rs), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Any(Ob.Obj.of(rs), n, ds, Bui.Book.build(Ob.Obj.of(rs), n, ds)):
  %build.same(Ob.Obj.of(rs), n, ds) : Any(Ob.Obj.of(rs), n, ds, _)
  cases(rs, n, ds, Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Bui.Status.module(Ob.Obj.of(rs), Nt.Status.memory()), known, {==}, {==}, fits)

def placed_of(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked) -> List<&2, Sp.Placed>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, rest}:
      Con{Sp.Placed{s, Nu.Slot.rows(s, rt, ps, l)}, placed_of(rest, rt, ps, l)}

def placed_slots(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked) -> {Sp.Placed.slots(placed_of(ss, rt, ps, l)) == ss : List<&2, Nu.Slot>}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Equal.cong(List<&2, Nu.Slot>, List<&2, Nu.Slot>, t => Con{s, t}, Sp.Placed.slots(placed_of(rest, rt, ps, l)), rest, placed_slots(rest, rt, ps, l))

def placed_functions(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked) -> {Sp.Placed.functions(placed_of(ss, rt, ps, l)) == Sp.Slots.functions(ss, rt, ps, l) : List<&2, Sp.Function>}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Equal.cong(List<&2, Sp.Function>, List<&2, Sp.Function>, t => Con{Sp.Slot.function(s, Nu.Slot.rows(s, rt, ps, l)), t}, Sp.Placed.functions(placed_of(rest, rt, ps, l)), Sp.Slots.functions(rest, rt, ps, l), placed_functions(rest, rt, ps, l))

def placed.wrap(-A: Data, -B: Data, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +w: List<&2, Word(8n)>,
  a: A, b: B,
  d: Sp.Slots.are_of(Nu.Linked.slots(l), Con{Nu.Part{Nt.Home.rt{}, own}, ps}),
  e: {Sp.Module.functions(w) == Some{Sp.Linked.functions(l, own, ps)} : Maybe<&2, List<&2, Sp.Function>>}) ->
  & qs: List<&2, Sp.Placed> ->
    A & B &
    Sp.Slots.are_of(Sp.Placed.slots(qs), Con{Nu.Part{Nt.Home.rt{}, own}, ps}) &
    {Sp.Module.functions(w) == Some{Sp.Placed.functions(qs)} : Maybe<&2, List<&2, Sp.Function>>}:
  +ss = Nu.Linked.slots(l)
  +qs = placed_of(ss, own, ps, l)
  (qs, (a, (b, (
    (%Equal.sym(List<&2, Nu.Slot>, Sp.Placed.slots(qs), ss, placed_slots(ss, own, ps, l)) : Sp.Slots.are_of(_, Con{Nu.Part{Nt.Home.rt{}, own}, ps}); d),
    (%Equal.sym(List<&2, Sp.Function>, Sp.Placed.functions(qs), Sp.Slots.functions(ss, own, ps, l), placed_functions(ss, own, ps, l)) : {Sp.Module.functions(w) == Some{_} : Maybe<&2, List<&2, Sp.Function>>};
      (%Equal.sym(List<&2, Sp.Function>, Sp.Slots.functions(ss, own, ps, l), Sp.Linked.functions(l, own, ps), functions.of(l, own, ps)) : {Sp.Module.functions(w) == Some{_} : Maybe<&2, List<&2, Sp.Function>>}; e))))))

# the same in the words of the law
def right.law(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, h: Any(Ob.Obj.of(rs), n, ds, Bui.Book.build(Ob.Obj.of(rs), n, ds))) -> & c: Sp.Tried -> & ps: List<&2, Nu.Part> -> & qs: List<&2, Sp.Placed> ->
  Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}]) == True{} : Bool} &
    Sp.Slots.are_of(Sp.Placed.slots(qs), Con{Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(rs), n, ds)) == Some{Sp.Placed.functions(qs)} : Maybe<&2, List<&2, Sp.Function>>}:
  (+c, (+ps, (a, (b, (d, e))))) = h
  +own = Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))
  (c, (ps, placed.wrap(Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)), {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, own}]) == True{} : Bool}, own, ps, Nu.Parts.linked(own, ps), Bui.Book.build(Ob.Obj.of(rs), n, ds), a, b, d, e)))

# the runtime of a compile has such a module
def status.word() -> {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}:
  {==}

def status.fits() -> {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory()), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}:
  %status.word() : {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(Rt.Runtime.funs()), _), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _)} : Maybe<&2, List<&2, Word(8n)>>}
  St.own.module(Rt.Runtime.funs(), Ss.Status.word(False{}), St.runtime.few(), St.rest.little(False{}))

# LAW
def Sp.every_function_has_the_right_origin(n, ds):
  right.law(Rt.Runtime.funs(), n, ds, right(Rt.Runtime.funs(), n, ds, rt => ps => new => fits => Nk.slots.known(rt, ps, new, fits), status.fits()))
