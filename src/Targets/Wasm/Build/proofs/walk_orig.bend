# Build: every function has the right origin
# ==========================================
#
# The module of a book is that of the program of its walk (walk_book.bend). Read back, it has
# the functions of this program (walk_module.bend), and each home of it has the object that
# the compiler makes of its def.

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/num.bend as Nw
import ../../../../Shared/proofs/kit.bend as K1
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_known.bend as Nk
import ../../../../Compiler/Build/impl.bend as Bd
import ../spec.bend as Sp
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_ends.bend as E
import ../../../shared/proofs/walk_ok.bend as O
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
import ../../../shared/walk.bend as Wk
import ../../../shared/origin.bend as Or
import ../../../shared/proofs/walk_book.bend as Swb
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nms

# Programs, read back
# -------------------

# what the laws of the numbers say of the size, for any functions ss of a program l
def small.of(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, h: {Nw.fits(Nms.n27(), List.length(&2, Nu.Slot, ss)) == True{} : Bool} & {Nw.fits(Nms.n32(), Nat.add(5n, Nu.Slots.size(ss))) == True{} : Bool} &
  {Nw.fits(Nms.n32(), Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))))) == True{} : Bool} & {U32.is_lt(Nu.Slots.top(ss, 0), 32768) == True{} : Bool}) -> Mo.Small(ss, l):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def small.len(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, h: Mo.Small(ss, l)) -> {Nw.fits(Nms.n32(), List.length(&2, Nu.Slot, ss)) == True{} : Bool}:
  (a, _) = h
  Nw.fits.more(Nms.n27(), 5n, List.length(&2, Nu.Slot, ss), a)

# an object with some function has the function 0
def body.first(bs: List<&2, Ob.Body>, u: Nat, -b: Ob.Body, e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}) -> Sigma<&2, &2, Ob.Body, a => {List.get(&2, Ob.Body, bs, 0n) == Some{a} : Maybe<&2, Ob.Body>}>:
  match bs:
    case Nil{}:
      Nk.some.no(Sigma<&2, &2, Ob.Body, a => {List.get(&2, Ob.Body, Nil{}, 0n) == Some{a} : Maybe<&2, Ob.Body>}>, Ob.Body, b, e)
    case Con{+a, _}:
      (a, {==})

def each.at(+h: Nt.Home, +o: Ob.Obj, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool},
  e: {Nu.Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, h) == Some{o} : Maybe<&2, Ob.Obj>}, f: Sigma<&2, &2, Ob.Body, a => {List.get(&2, Ob.Body, Lk.Obj.bodies(o), 0n) == Some{a} : Maybe<&2, Ob.Body>}>) ->
  Sigma<&2, &2, Ob.Body, b => {List.get(&2, Nu.Slot, Nu.Linked.slots(Nu.Parts.linked(rt, ps)), U32.to_nat(Nu.Num.fn(Nu.Parts.linked(rt, ps), h, 0n))) == Some{Nu.Slot.fn{h, 0n, b}} : Maybe<&2, Nu.Slot>}>:
  (+a, g) = f
  (a, Nu.a_function_is_at_its_number(rt, ps, new, fits, h, o, 0n, a, e, g))

# the function 0 of each home is at its number
def each.of(ms: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool},
  k: Nk.Slots.known(ms, Con{Pt.Part{Nt.Home.rt{}, rt}, ps})) -> Sh.Each(ms, Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps)):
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

def linked.read(+rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool},
  +known: Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Pt.Part{Nt.Home.rt{}, rt}, ps}), sized: So.Parts.sized(Con{Pt.Part{Nt.Home.rt{}, rt}, ps})) ->
  {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(rt, ps))) == Some{Sp.Linked.functions(Nu.Parts.linked(rt, ps), rt, ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  +s = {small.of(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps), Nu.a_module_that_fits_is_small(rt, ps, new, fits)) : Mo.Small(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps))}
  %functions.of(Nu.Parts.linked(rt, ps), rt, ps) : {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(rt, ps))) == Some{_} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(List<&2, Word(8n)>, Lk.Linked.bytes(Nu.Parts.linked(rt, ps)), Nu.Slots.module(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps)), Nu.the_module_is_its_functions(rt, ps, new, fits)) :
    {Sp.Module.functions(_) == Some{Sp.Slots.functions(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps))} : Maybe<&2, List<&2, Sp.Function>>}
  Mo.slots.read(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps), So.slots.sized(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, known, sized), s,
    Sh.named.right(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps), small.len(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps), s), each.of(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, new, fits, known)))

# Modules of homes
# ----------------

# what the law says of the module w of the homes ps. m: what the compiler makes the
# functions of; own: its own ones
def Read(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, -own: Ob.Obj, -w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nu.Part>, ps => Sigma<&2, &2, Sp.Parts.are_made(ps, m, t), _ => Sigma<&2, &2, {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, own}]) == True{} : Bool}, _ =>
    Sigma<&2, &2, Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Pt.Part{Nt.Home.rt{}, own}, ps}), _ =>
      {Sp.Module.functions(w) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}>>>>

# each function that the linker puts at a number is one of the program: a fact on the numbers
def Numbers() -> Type:
  @+rt: Ob.Obj -> @+ps: List<&2, Nu.Part> -> @new: {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool} -> @fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool} ->
    Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Pt.Part{Nt.Home.rt{}, rt}, ps})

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

def parts.fit(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, own}]) == True{} : Bool},
  sized: So.Parts.sized(Con{Pt.Part{Nt.Home.rt{}, own}, ps}), +known: Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Pt.Part{Nt.Home.rt{}, own}, ps}),
  +fits: {Lk.Linked.fits(Nu.Parts.linked(own, ps)) == True{} : Bool}, q: {Lk.Linked.bytes(Nu.Parts.linked(own, ps)) == w : List<&2, Word(8n)>}) -> Read(m, t, own, w):
  (ps, (made, (new, (known.of(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Pt.Part{Nt.Home.rt{}, own}, ps}, known),
    (%q : {Sp.Module.functions(_) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}; linked.read(own, ps, new, fits, known, sized))))))

def parts.if(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, own}]) == True{} : Bool},
  sized: So.Parts.sized(Con{Pt.Part{Nt.Home.rt{}, own}, ps}), known: Numbers(), h: K.P2({Lk.Linked.fits(Nu.Parts.linked(own, ps)) == True{} : Bool}, {Lk.Linked.bytes(Nu.Parts.linked(own, ps)) == w : List<&2, Word(8n)>})) -> Read(m, t, own, w):
  (+fits, q) = h
  parts.fit(m, t, own, ps, w, made, new, sized, known(own, ps, new, fits), fits, q)

# FACT: the module w of the homes ps
def parts.read(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, own}]) == True{} : Bool},
  sized: So.Parts.sized(Con{Pt.Part{Nt.Home.rt{}, own}, ps}), known: Numbers(), e: {Lk.Linked.module(Nu.Parts.linked(own, ps)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Read(m, t, own, w):
  parts.if(m, t, own, ps, w, made, new, sized, known, module.fits(Nu.Parts.linked(own, ps), w, e))

# Books
# -----

# what Object makes for a side of a def has the size of its bytes
def made.sized(m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, +o: Ob.Obj, e: {Swb.Def.obj(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, kn, s, m) == Some{o} : Maybe<&2, Ob.Obj>}) -> So.Bodies.sized(Lk.Obj.bodies(o)):
  match m:
    case Some{+d}:
      %Equal.sym(Ob.Obj, o, Ob.Obj.of(Sl.Home.funs(~Tune.limits(), Bp.Def.blocks(~Tune.limits(), kn, s, d))), Swb.obj.blocks(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, kn, s, d, o, e)) : So.Bodies.sized(Lk.Obj.bodies(_))
      So.bodies.sized(Ob.Obj.of(Sl.Home.funs(~Tune.limits(), Bp.Def.blocks(~Tune.limits(), kn, s, d))), So.of.sized(Sl.Home.funs(~Tune.limits(), Bp.Def.blocks(~Tune.limits(), kn, s, d))))
    case None{}:
      K1.none.some(Ob.Obj, So.Bodies.sized(Lk.Obj.bodies(o)), o, e)

def items.sized(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nu.Part>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, -ss: List<&2, Nt.Home>, h: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g)), g: So.Parts.sized(r)) -> So.Parts.sized(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      g
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      items.sized(rest, Con{Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, r}, t, kn, ss, o, (made.sized(Nm.Trie.get(Bk.Def, k, t), kn, s, S.Seen.obj(Ob.Obj, v), e), g))

# a walk k of a book, and the module w of what it links. rs: the functions of the runtime;
# fs: those that start the program
def walk.read(+rs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, +w: List<&2, Word(8n)>, +k: Wk.Walk<Bd.Book, Ob.Obj>, +ss: List<&2, Nt.Home>,
  h: O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, k, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => q => {y == Bd.Book{t, kn} : Bd.Book}), known: Numbers(),
  e: {Lk.Linked.module(Bui.Walk.linked(k, Lk.Runtime.with(Ob.Obj.of(rs), fs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Read(Sp.Made.book{kn}, t, Lk.Runtime.with(Ob.Obj.of(rs), fs), w):
  (+qs, +x) = h
  +own = Lk.Runtime.with(Ob.Obj.of(rs), fs)
  +io = {Wp.facts.items(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), Swb.ended.facts(Ob.Obj, Bui.Obj.homes, Bd.Book, k, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => q => {y == Bd.Book{t, kn} : Bd.Book}, qs, x)) : S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g))}
  parts.read(Sp.Made.book{kn}, t, own, Wb.Items.parts(qs, Nil{}), w, Sa.parts.made(qs, Nil{}, t, kn, ss, io, Unit{}), Sa.parts.once(qs, own, E.ok.once(~Ob.Obj, ~Bui.Obj.homes, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), io)),
    (So.bodies.sized(own, So.with.sized(rs, fs)), items.sized(qs, Nil{}, t, kn, ss, io, Unit{})), known,
    (%Wb.linked.same(k, own, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g), y => q => {y == Bd.Book{t, kn} : Bd.Book}, x) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

# FACT: a module of the book ds
def book.read(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, known: Numbers(), e: {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Read(Sp.Made.book{Bd.Known.of(~Tune.limits(), n, ds)}, Bd.Defs.of(ds), Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(Bd.Known.of(~Tune.limits(), n, ds))), w):
  +kn = Bd.Known.of(~Tune.limits(), n, ds)
  +t = Bd.Defs.of(ds)
  +ss = Ob.Obj.homes(Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(kn)), Nil{})
  walk.read(rs, Bd.Start.funs(kn), t, kn, w, Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, t, ss, Bd.Book{t, kn}), ss, Wb.book.walk(Bd.Book{t, kn}, ss), known,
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

def own.book(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(~Tune.limits(), n, ds))) == Sp.Made.own(Sp.Tried.made(Or.Tried.book{}, n, ds), rt) : Ob.Obj}:
  {==}

def own.plain(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(~Tune.limits(), 0n, ds))) == Sp.Made.own(Sp.Tried.made(Or.Tried.plain{}, n, ds), rt) : Ob.Obj}:
  {==}

def own.none(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> {Bui.Status.runtime(rt, Nt.Status.memory()) == Sp.Made.own(Sp.Tried.made(Or.Tried.none{}, n, ds), rt) : Ob.Obj}:
  {==}

def made.book(+n: Nat, +ds: List<&2, Bk.Def>) -> {Sp.Made.book{Bd.Known.of(~Tune.limits(), n, ds)} == Sp.Tried.made(Or.Tried.book{}, n, ds) : Sp.Made}:
  {==}

def made.plain(+n: Nat, +ds: List<&2, Bk.Def>) -> {Sp.Made.book{Bd.Known.of(~Tune.limits(), 0n, ds)} == Sp.Tried.made(Or.Tried.plain{}, n, ds) : Sp.Made}:
  {==}

def made.none(+n: Nat, +ds: List<&2, Bk.Def>) -> {Sp.Made.none{} == Sp.Tried.made(Or.Tried.none{}, n, ds) : Sp.Made}:
  {==}

def any.book(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, r: Read(Sp.Made.book{Bd.Known.of(~Tune.limits(), n, ds)}, Bd.Defs.of(ds), Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(~Tune.limits(), n, ds))), w)) -> Any(rt, n, ds, w):
  (Or.Tried.book{}, (%own.book(rt, n, ds) : Read(Sp.Tried.made(Or.Tried.book{}, n, ds), Bd.Defs.of(ds), _, w);
    (%made.book(n, ds) : Read(_, Bd.Defs.of(ds), Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(~Tune.limits(), n, ds))), w); r)))

def any.plain(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, r: Read(Sp.Made.book{Bd.Known.of(~Tune.limits(), 0n, ds)}, Bd.Defs.of(ds), Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(~Tune.limits(), 0n, ds))), w)) -> Any(rt, n, ds, w):
  (Or.Tried.plain{}, (%own.plain(rt, n, ds) : Read(Sp.Tried.made(Or.Tried.plain{}, n, ds), Bd.Defs.of(ds), _, w);
    (%made.plain(n, ds) : Read(_, Bd.Defs.of(ds), Lk.Runtime.with(rt, Bd.Start.funs(Bd.Known.of(~Tune.limits(), 0n, ds))), w); r)))

def any.none(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, r: Read(Sp.Made.none{}, Bd.Defs.of(ds), Bui.Status.runtime(rt, Nt.Status.memory()), w)) -> Any(rt, n, ds, w):
  (Or.Tried.none{}, (%own.none(rt, n, ds) : Read(Sp.Tried.made(Or.Tried.none{}, n, ds), Bd.Defs.of(ds), _, w);
    (%made.none(n, ds) : Read(_, Bd.Defs.of(ds), Bui.Status.runtime(rt, Nt.Status.memory()), w); r)))

def first.some(+w: List<&2, Word(8n)>, -o: Unit -> List<&2, Word(8n)>) -> {w == Bd.Module.first(Some{w}, o) : List<&2, Word(8n)>}:
  {==}

def first.none(+w: List<&2, Word(8n)>) -> {w == Bd.Module.first(None{}, u => w) : List<&2, Word(8n)>}:
  {==}

# m, k: the module of the book, and that without the optimizer; z: that of no book
def cases(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, m: Maybe<&2, List<&2, Word(8n)>>, k: Maybe<&2, List<&2, Word(8n)>>, +z: List<&2, Word(8n)>, known: Numbers(),
  e: {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == m : Maybe<&2, List<&2, Word(8n)>>}, f: {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == k : Maybe<&2, List<&2, Word(8n)>>},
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

def build.fun() -> {Bui.Book.build == (r => m => +es => Bui.Book.build.of(r, Bd.Defs.of(es), Bd.Known.of(~Tune.limits(), m, es))) : @rt: Ob.Obj -> @n: Nat -> @+ds: List<&2, Bk.Def> -> List<&2, Word(8n)>}:
  {==}

def plain.of(+n: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds)) == Bd.Known.of(~Tune.limits(), 0n, ds) : Bd.Known}:
  {==}

def build.same(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bui.Book.build(rt, n, ds) : List<&2, Word(8n)>}:
  %Equal.sym(@rt: Ob.Obj -> @n: Nat -> @+ds: List<&2, Bk.Def> -> List<&2, Word(8n)>, Bui.Book.build, (r => m => +es => Bui.Book.build.of(r, Bd.Defs.of(es), Bd.Known.of(~Tune.limits(), m, es))), build.fun()) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) == _(rt, n, ds) : List<&2, Word(8n)>}
  %Equal.sym(@+rt: Ob.Obj -> @+t: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> List<&2, Word(8n)>, Bui.Book.build.of, (+r => +t => +k => Bd.Module.first(Bui.Book.module(r, t, k), u => Bd.Module.first(Bui.Book.module(r, t, Bd.Known.plain(k)), v => Bui.Status.module(r, Nt.Status.memory())))), build.of()) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory()))) == _(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) : List<&2, Word(8n)>}
  %plain.of(n, ds) : {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), _), v => Bui.Status.module(rt, Nt.Status.memory()))) == Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), v => Bui.Status.module(rt, Nt.Status.memory()))) : List<&2, Word(8n)>}
  {==}

# FACT: the law, for any runtime rs whose program that ends at once has a module
def right(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, known: Numbers(), fits: {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(rs), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Any(Ob.Obj.of(rs), n, ds, Bui.Book.build(Ob.Obj.of(rs), n, ds)):
  %build.same(Ob.Obj.of(rs), n, ds) : Any(Ob.Obj.of(rs), n, ds, _)
  cases(rs, n, ds, Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Bui.Status.module(Ob.Obj.of(rs), Nt.Status.memory()), known, {==}, {==}, fits)

# the same in the words of the law
def Found(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> Type:
  Sigma<Or.Tried, c => Sigma<List<&2, Nu.Part>, ps =>
  Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}]) == True{} : Bool} &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)), Con{Pt.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(rs), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)} : Maybe<&2, List<&2, Sp.Function>>}>>

def right.law(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, h: Any(Ob.Obj.of(rs), n, ds, Bui.Book.build(Ob.Obj.of(rs), n, ds))) -> Found(rs, n, ds):
  (c, (ps, (a, (b, (d, e))))) = h
  (c, (ps, (a, (b, (d, e)))))

# the runtime of a compile has such a module
def status.word() -> {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}:
  {==}

def status.fits() -> {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Nt.Status.memory()), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}:
  %status.word() : {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), _), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), _)} : Maybe<&2, List<&2, Word(8n)>>}
  St.own.module(Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{}), St.runtime.few(), St.rest.little(False{}))

# The parts of the shared statement (Targets/shared/origin.bend) for the real runtime. They have names: a template writes its arguments
# out, and a function in place among them, with the whole runtime in it, takes all memory of our compiler
def Origin.own(c: Or.Tried, n: Nat, ds: List<&2, Bk.Def>) -> Ob.Obj:
  Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())))

def Origin.build(n: Nat, ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Bui.Book.build(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), n, ds)

def Origin.made(c: Or.Tried, n: Nat, ds: List<&2, Bk.Def>, ps: List<&2, Nu.Part>) -> Type:
  Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds))

def Origin.unique(c: Or.Tried, n: Nat, ds: List<&2, Bk.Def>, ps: List<&2, Nu.Part>) -> Type:
  {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, Origin.own(c, n, ds)}]) == True{} : Bool}

def Origin.placed(c: Or.Tried, n: Nat, ds: List<&2, Bk.Def>, ps: List<&2, Nu.Part>) -> Type:
  Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Origin.own(c, n, ds), ps)), Con{Pt.Part{Nt.Home.rt{}, Origin.own(c, n, ds)}, ps})

def Origin.matches(c: Or.Tried, n: Nat, ds: List<&2, Bk.Def>, ps: List<&2, Nu.Part>, w: List<&2, Word(8n)>) -> Type:
  {Sp.Module.functions(w) == Some{Sp.Linked.functions(Nu.Parts.linked(Origin.own(c, n, ds), ps), Origin.own(c, n, ds), ps)} : Maybe<&2, List<&2, Sp.Function>>}

def build.is(+n: Nat, +ds: List<&2, Bk.Def>) -> {Bui.Book.build(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), n, ds) == Origin.build(n, ds) : List<&2, Word(8n)>}:
  {==}

# one runtime with two names. The facts below are moved from one to the other, so that a checker does not build it to compare them
def own.is(+c: Or.Tried, +n: Nat, +ds: List<&2, Bk.Def>) -> {Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs(~Tune.layout()))) == Origin.own(c, n, ds) : Ob.Obj}:
  {==}

def made.to(+c: Or.Tried, +n: Nat, +ds: List<&2, Bk.Def>, +ps: List<&2, Nu.Part>, h: Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds))) -> Origin.made(c, n, ds, ps):
  h

def made.from(+c: Or.Tried, +n: Nat, +ds: List<&2, Bk.Def>, +ps: List<&2, Nu.Part>, h: Origin.made(c, n, ds, ps)) -> Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)):
  h

def matches.to(+c: Or.Tried, +n: Nat, +ds: List<&2, Bk.Def>, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, +own: Ob.Obj, eo: {own == Origin.own(c, n, ds) : Ob.Obj}, ew: {w == Origin.build(n, ds) : List<&2, Word(8n)>},
  h: {Sp.Module.functions(w) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}) -> Origin.matches(c, n, ds, ps, Origin.build(n, ds)):
  %ew : {Sp.Module.functions(_) == Some{Sp.Linked.functions(Nu.Parts.linked(Origin.own(c, n, ds), ps), Origin.own(c, n, ds), ps)} : Maybe<&2, List<&2, Sp.Function>>}
  %eo : {Sp.Module.functions(w) == Some{Sp.Linked.functions(Nu.Parts.linked(_, ps), _, ps)} : Maybe<&2, List<&2, Sp.Function>>}
  h

def matches.from(+c: Or.Tried, +n: Nat, +ds: List<&2, Bk.Def>, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, +own: Ob.Obj, eo: {Origin.own(c, n, ds) == own : Ob.Obj}, ew: {Origin.build(n, ds) == w : List<&2, Word(8n)>}, h: Origin.matches(c, n, ds, ps, Origin.build(n, ds))) ->
  {Sp.Module.functions(w) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  %ew : {Sp.Module.functions(_) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}
  %eo : {Sp.Module.functions(Origin.build(n, ds)) == Some{Sp.Linked.functions(Nu.Parts.linked(_, ps), _, ps)} : Maybe<&2, List<&2, Sp.Function>>}
  h

def Origins(+n: Nat, +ds: List<&2, Bk.Def>) -> Type:
  Sigma<Or.Tried, c => Sigma<List<&2, Nu.Part>, ps =>
    Origin.made(c, n, ds, ps) & Origin.unique(c, n, ds, ps) & Origin.placed(c, n, ds, ps) & Origin.matches(c, n, ds, ps, Origin.build(n, ds))>>

def origins.of(+n: Nat, +ds: List<&2, Bk.Def>, h: Found(Rt.Runtime.funs(~Tune.layout()), n, ds)) -> Origins(n, ds):
  (+c, (+ps, (a, (b, (d, e))))) = h
  (c, (ps, (made.to(c, n, ds, ps, a), ((%own.is(c, n, ds) : {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, _}]) == True{} : Bool}; b),
    ((%own.is(c, n, ds) : Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(_, ps)), Con{Pt.Part{Nt.Home.rt{}, _}, ps}); d),
      matches.to(c, n, ds, ps, Bui.Book.build(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), n, ds), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs(~Tune.layout()))), own.is(c, n, ds), build.is(n, ds), e))))))

# FACT: the law below, as a use of the statement for any target
def origins() -> Or.Origin(~Nu.Part, ~Origin.build, ~Origin.made, ~Origin.unique, ~Origin.placed, ~Origin.matches):
  +n => +ds => origins.of(n, ds, right.law(Rt.Runtime.funs(~Tune.layout()), n, ds, right(Rt.Runtime.funs(~Tune.layout()), n, ds, rt => ps => new => fits => Nk.slots.known(rt, ps, new, fits), status.fits())))

def origins.from(+n: Nat, +ds: List<&2, Bk.Def>, h: Origins(n, ds)) -> Found(Rt.Runtime.funs(~Tune.layout()), n, ds):
  (+c, (+ps, (a, (b, (d, e))))) = h
  +eo = {Equal.sym(Ob.Obj, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs(~Tune.layout()))), Origin.own(c, n, ds), own.is(c, n, ds)) : {Origin.own(c, n, ds) == Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs(~Tune.layout()))) : Ob.Obj}}
  (c, (ps, (made.from(c, n, ds, ps, a), ((%eo : {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, _}]) == True{} : Bool}; b),
    ((%eo : Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(_, ps)), Con{Pt.Part{Nt.Home.rt{}, _}, ps}); d),
      matches.from(c, n, ds, ps, Bui.Book.build(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), n, ds), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs(~Tune.layout()))), eo, Equal.sym(List<&2, Word(8n)>, Bui.Book.build(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), n, ds), Origin.build(n, ds), build.is(n, ds)), e))))))

# in the words of the law, for any runtime, so that a checker does not build it
def wasm.law(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, h: Found(rs, n, ds)) -> & c: Sp.Tried -> & ps: List<&2, Nu.Part> ->
  Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}]) == True{} : Bool} &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)), Con{Pt.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(rs), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  (c, (ps, (a, (b, (d, e))))) = h
  (c, (ps, (a, (b, (d, e)))))

# LAW
def Sp.every_function_has_the_right_origin(n, ds):
  wasm.law(Rt.Runtime.funs(~Tune.layout()), n, ds, origins.from(n, ds, origins()(n, ds)))
