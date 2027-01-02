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
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/kit.bend as K1
import ./walk_zip.bend as Wal
import ./walk_read.bend as Wal2
import ../../Link/proofs/terms.bend as Te
import ../../../../Incremental/Engine/proofs/terms.bend as Te2

# Programs, read back
# -------------------

# what the laws of the numbers say of the size, for any functions ss of a program l
def small.of(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, h: K1.Yes(Nw.fits(27n, List.length(&2, Nu.Slot, ss))) & K1.Yes(Nw.fits(32n, Nat.add(5n, Nu.Slots.size(ss)))) &
  K1.Yes(Nw.fits(32n, Nat.add(11n, List.length(&2, Word(8n), Te.nat.count(ss, l))))) & K1.Yes(U32.is_lt(Nu.Slots.top(ss, 0), 32768))) -> Mo.Small(ss, l):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def small.len(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, h: Mo.Small(ss, l)) -> K1.Yes(Nw.fits(32n, List.length(&2, Nu.Slot, ss))):
  (a, _) = h
  Nw.fits.more(27n, 5n, List.length(&2, Nu.Slot, ss), a)

# the function 0 of each home is at its number
def each.of(ms: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: K1.Yes(Te.are_new.Part(ps, rt)), +fits: K1.Yes(Te.fits.linked(rt, ps)),
  k: Nk.Slots.known(ms, Con{Nu.Part{Nt.Home.rt{}, rt}, ps})) -> Sh.Each(ms, Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.Parts.linked(rt, ps)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{Nu.Slot.fn{+h, +u, +b}, +rest}:
      ((+o, (e, g)), r) = k
      (({\{Tuple: +a3 => g2 => (a3, Nu.a_function_is_at_its_number(rt, ps, new, fits, h, o, 0n, a3, e, g2)); \{}} : @f2: Sigma<&2, &2, Ob.Body, a4 => {List.get(&2, Ob.Body, Lk.Obj.bodies(o), 0n) == Some{a4} : Maybe<&2, Ob.Body>}> -> Sigma<&2, &2, Ob.Body, b3 => {List.get(&2, Nu.Slot, Nu.Linked.slots(Nu.Parts.linked(rt, ps)), U32.to_nat(Nu.Num.fn(Nu.Parts.linked(rt, ps), h, 0n))) == Some{Nu.Slot.fn{h, 0n, b3}} : Maybe<&2, Nu.Slot>}>}({\{Nil: e2 => Nk.some.no(Sigma<&2, &2, Ob.Body, a => {List.get(&2, Ob.Body, Nil{}, 0n) == Some{a} : Maybe<&2, Ob.Body>}>, Ob.Body, b, e2); \{Con: a => _ => e2 => (a, {==}); \{}}} : @bs2: List<&2, Ob.Body> -> @e2: {List.get(&2, Ob.Body, bs2, u) == Some{b} : Maybe<&2, Ob.Body>} -> Sigma<&2, &2, Ob.Body, a2 => {List.get(&2, Ob.Body, bs2, 0n) == Some{a2} : Maybe<&2, Ob.Body>}>}(Lk.Obj.bodies(o), g))), each.of(rest, rt, ps, new, fits, r))
    case Con{Nu.Slot.empty{}, +rest}:
      each.of(rest, rt, ps, new, fits, k)

# Modules of homes
# ----------------

# what the law says of the module w of the homes ps. m: what the compiler makes the
# functions of; own: its own ones
def Read(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, -own: Ob.Obj, -w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nu.Part>, ps => Sigma<&2, &2, Sp.Parts.are_made(ps, m, t), _ => Sigma<&2, &2, K1.Yes(Te.are_new.Part(ps, own)), _ =>
    Sigma<&2, &2, Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Nu.Part{Nt.Home.rt{}, own}, ps}), _ =>
      {Sp.Module.functions(w) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}>>>>

# each function that the linker puts at a number is one of the program: a fact on the numbers
def Numbers() -> Type:
  @+rt: Ob.Obj -> @+ps: List<&2, Nu.Part> -> @new: K1.Yes(Te.are_new.Part(ps, rt)) -> @fits: K1.Yes(Te.fits.linked(rt, ps)) ->
    Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps})

def known.of(ss: List<&2, Nu.Slot>, -ps: List<&2, Nu.Part>, h: Nk.Slots.known(ss, ps)) -> Sp.Slots.are_of(ss, ps):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Nu.Slot.empty{}, +rest}:
      known.of(rest, ps, h)
    case Con{Nu.Slot.fn{_, _, _}, +rest}:
      ((+o, (e, f)), k) = h
      (o, (e, (f, known.of(rest, ps, k))))

def parts.fit(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: K1.Yes(Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, own}])),
  sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, own}, ps}), +known: Nk.Slots.known(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Nu.Part{Nt.Home.rt{}, own}, ps}),
  +fits: K1.Yes(Lk.Linked.fits(Nu.Parts.linked(own, ps))), q: {Lk.Linked.bytes(Nu.Parts.linked(own, ps)) == w : List<&2, Word(8n)>}) -> Read(m, t, own, w):
  (ps, (made, (new, (known.of(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Nu.Part{Nt.Home.rt{}, own}, ps}, known),
    (%q : {Sp.Module.functions(_) == Some{Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps)} : Maybe<&2, List<&2, Sp.Function>>}; (+s = {small.of(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Nu.Parts.linked(own, ps), Nu.a_module_that_fits_is_small(own, ps, new, fits)) : Mo.Small(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Nu.Parts.linked(own, ps))}; %{{==} : {Sp.Slots.functions(Nu.Linked.slots(Nu.Parts.linked(own, ps)), own, ps, Nu.Parts.linked(own, ps)) == Sp.Linked.functions(Nu.Parts.linked(own, ps), own, ps) : List<&2, Sp.Function>}} : {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(own, ps))) == Some{_} : Maybe<&2, List<&2, Sp.Function>>}; %Equal.sym(List<&2, Word(8n)>, Lk.Linked.bytes(Nu.Parts.linked(own, ps)), Nu.Slots.module(Nu.Linked.slots(Nu.Parts.linked(own, ps)), own, ps, Nu.Parts.linked(own, ps)), Nu.the_module_is_its_functions(own, ps, new, fits)) : {Sp.Module.functions(_) == Some{Sp.Slots.functions(Nu.Linked.slots(Nu.Parts.linked(own, ps)), own, ps, Nu.Parts.linked(own, ps))} : Maybe<&2, List<&2, Sp.Function>>}; Mo.slots.read(Nu.Linked.slots(Nu.Parts.linked(own, ps)), own, ps, Nu.Parts.linked(own, ps), So.slots.sized(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Con{Nu.Part{Nt.Home.rt{}, own}, ps}, known, sized), s, Sh.named.right(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Nu.Parts.linked(own, ps), small.len(Nu.Linked.slots(Nu.Parts.linked(own, ps)), Nu.Parts.linked(own, ps), s), each.of(Nu.Linked.slots(Nu.Parts.linked(own, ps)), own, ps, new, fits, known)))))))))

def parts.if(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: K1.Yes(Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, own}])),
  sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, own}, ps}), known: Numbers(), h: K1.P2(K1.Yes(Lk.Linked.fits(Nu.Parts.linked(own, ps))), {Lk.Linked.bytes(Nu.Parts.linked(own, ps)) == w : List<&2, Word(8n)>})) -> Read(m, t, own, w):
  (+fits, q) = h
  parts.fit(m, t, own, ps, w, made, new, sized, known(own, ps, new, fits), fits, q)

# FACT: the module w of the homes ps
def parts.read(-m: Sp.Made, -t: Nm.Trie<Bk.Def>, +own: Ob.Obj, +ps: List<&2, Nu.Part>, +w: List<&2, Word(8n)>, made: Sp.Parts.are_made(ps, m, t), +new: K1.Yes(Te.are_new.Part(ps, own)),
  sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, own}, ps}), known: Numbers(), e: {Lk.Linked.module(Nu.Parts.linked(own, ps)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Read(m, t, own, w):
  -t1 = Nu.Parts.linked(own, ps)
  parts.if(m, t, own, ps, w, made, new, sized, known, Sz.bool(Te.fits.linked(own, ps), b => @e2: {Lk.Linked.module.if(b, t1) == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> K1.P2(K1.Yes(b), {Lk.Linked.bytes(t1) == w : List<&2, Word(8n)>}), e2 => ({==}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, m => Sz.maybe(List<&2, Word(8n)>, m, m2 => List<&2, Word(8n)>, w, w2 => w2), Some{Lk.Linked.bytes(t1)}, Some{w}, e2)), e2 => K1.ff(K1.P2(K1.Yes(False{}), {Lk.Linked.bytes(t1) == w : List<&2, Word(8n)>}), (%e2 : {Maybe.is_some(&2, List<&2, Word(8n)>, None{}) == Maybe.is_some(&2, List<&2, Word(8n)>, _) : Bool}; {==})))((%{{==} : {Lk.Linked.module(t1) == Lk.Linked.module.if(Te.fits.linked(own, ps), t1) : Maybe<&2, List<&2, Word(8n)>>}} : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))

def items.sized(qs: List<&2, H.Item>, +r: List<&2, Nu.Part>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, -ss: List<&2, Nt.Home>, h: S.Items.ok(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g)), g: So.Parts.sized(r)) -> So.Parts.sized(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      g
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      -t2 = So.Bodies.sized(Lk.Obj.bodies(S.Seen.obj(v)))
      items.sized(rest, Con{Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r}, t, kn, ss, o, (Sz.maybe(Bk.Def, Nm.Trie.get(Bk.Def, k, t), m => @e2: {Sp.Def.obj(kn, s, m) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>} -> t2, e2 => Wp.none.some(t2, S.Seen.obj(v), e2), +d => e2 => (+t1 = Sl.Home.funs(Bp.Def.blocks(kn, s, d)); (%Equal.sym(Ob.Obj, S.Seen.obj(v), Ob.Obj.of(t1), Wp.obj.blocks(kn, s, d, S.Seen.obj(v), e2)) : So.Bodies.sized(Lk.Obj.bodies(_)); So.bodies.sized(Ob.Obj.of(t1), So.of.sized(t1)))))(e), g))

# FACT: a module of the book ds
def book.read(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, known: Numbers(), e: {Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Read(Sp.Made.book{Bd.Known.of(n, ds)}, Bd.Defs.of(ds), Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(Bd.Known.of(n, ds))), w):
  +kn = Bd.Known.of(n, ds)
  +t3 = Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(kn))
  +t = Bd.Defs.of(ds)
  +t1: Bd.Book = Bd.Book{t, kn}
  +ss = Ob.Obj.homes(t3, Nil{})
  +t2 = Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t, ss, t1)
  {\{Tuple: +qs => +x => (+own = t3; +io = {Wp.facts.items(qs, ss, g => Wb.Obj(t1, g), Wp.walk.facts(t2, ss, g => Wb.Obj(t1, g), y => q => {y == t1 : Bd.Book}, qs, x)) : S.Items.ok(qs, ss, g => Wb.Obj(t1, g))}; parts.read(Sp.Made.book{kn}, t, own, Wb.Items.parts(qs, Nil{}), w, Sa.parts.made(qs, Nil{}, t, kn, ss, io, Unit{}), Sa.parts.once(qs, own, E.ok.once(qs, ss, g => Wb.Obj(t1, g), io)), (So.bodies.sized(own, So.with.sized(rs, Bd.Start.funs(kn))), items.sized(qs, Nil{}, t, kn, ss, io, Unit{})), known, (%Wb.linked.same(t2, own, qs, ss, g => Wb.Obj(t1, g), y => q => {y == t1 : Bd.Book}, x) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; (%Wp.book.same(Ob.Obj.of(rs), t, kn) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))); \{}} : @h2: O.Walked(Bd.Book, t2, ss, g2 => Wb.Obj(t1, g2), y2 => q2 => {y2 == t1 : Bd.Book}) -> Read(Sp.Made.book{kn}, t, t3, w)}(Wb.book.walk(t1, ss))

# The law
# -------

# the module w of the book ds, by what the compiler tried
def Any(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, -w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Sp.Tried, c => Read(Sp.Tried.made(c, n, ds), Bd.Defs.of(ds), Sp.Made.own(Sp.Tried.made(c, n, ds), rt), w)>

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
      -t2 = Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(Bd.Known.of(n, ds)))
      -t1 = Sp.Tried.made(Sp.Tried.book{}, n, ds)
      %first.some(w, u => Bd.Module.first(k0, v => z)) : Any(Ob.Obj.of(rs), n, ds, _)
      (Sp.Tried.book{}, (%{{==} : {t2 == Sp.Made.own(t1, Ob.Obj.of(rs)) : Ob.Obj}} : Read(t1, Bd.Defs.of(ds), _, w); (%{{==} : {Sp.Made.book{Bd.Known.of(n, ds)} == t1 : Sp.Made}} : Read(_, Bd.Defs.of(ds), t2, w); book.read(rs, n, ds, w, known, e))))
    case None{} Some{+w}:
      -t4 = Lk.Runtime.with(Ob.Obj.of(rs), Bd.Start.funs(Bd.Known.of(0n, ds)))
      -t3 = Sp.Tried.made(Sp.Tried.plain{}, n, ds)
      %first.none(Bd.Module.first(k, v => z)) : Any(Ob.Obj.of(rs), n, ds, _)
      %first.some(w, v => z) : Any(Ob.Obj.of(rs), n, ds, _)
      (Sp.Tried.plain{}, (%{{==} : {t4 == Sp.Made.own(t3, Ob.Obj.of(rs)) : Ob.Obj}} : Read(t3, Bd.Defs.of(ds), _, w); (%{{==} : {Sp.Made.book{Bd.Known.of(0n, ds)} == t3 : Sp.Made}} : Read(_, Bd.Defs.of(ds), t4, w); book.read(rs, 0n, ds, w, known, f))))
    case None{} None{}:
      -t6 = Sp.Tried.made(Sp.Tried.none{}, n, ds)
      +t5 = Bui.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory())
      %first.none(Bd.Module.first(m, v => z)) : Any(Ob.Obj.of(rs), n, ds, _)
      %first.none(z) : Any(Ob.Obj.of(rs), n, ds, _)
      (Sp.Tried.none{}, (%{{==} : {t5 == Sp.Made.own(t6, Ob.Obj.of(rs)) : Ob.Obj}} : Read(t6, Bd.Defs.of(ds), _, z); (%{{==} : {Sp.Made.none{} == t6 : Sp.Made}} : Read(_, Bd.Defs.of(ds), t5, z); (+own = t5; parts.read(Sp.Made.none{}, Bd.Defs.of(ds), own, Nil{}, z, Unit{}, {==}, (So.bodies.sized(own, (%St.status.own(Ob.Obj.of(rs), Nt.Status.memory()) : So.Bodies.sized(Oj.Obj.bs(_)); So.with.sized(rs, St.Status.start(Nt.Status.memory())))), Unit{}), known, fits)))))

# Two defs as functions, opened: so the kernel finds equal text after one step, and evaluates no program
def build.of() -> {Bui.Book.build.of == (+r => +t => +k => Bd.Module.first(Bui.Book.module(r, t, k), u => Bd.Module.first(Bui.Book.module(r, t, Bd.Known.plain(k)), v => Te2.module.memory(r)))) : @+rt: Ob.Obj -> @+t: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> List<&2, Word(8n)>}:
  {==}

def build.fun() -> {Bui.Book.build == (r => m => +es => Bui.Book.build.of(r, Bd.Defs.of(es), Bd.Known.of(m, es))) : @rt: Ob.Obj -> @n: Nat -> @+ds: List<&2, Bk.Def> -> List<&2, Word(8n)>}:
  {==}

def build.same(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Te2.module.memory(rt))) == Bui.Book.build(rt, n, ds) : List<&2, Word(8n)>}:
  -t5 = Te2.module.memory(rt)
  -t4 = Bd.Known.of(n, ds)
  -t3 = Bd.Defs.of(ds)
  -t2 = Bui.Book.module(rt, t3, t4)
  -t1 = Bd.Module.first(t2, u => Bd.Module.first(Bui.Book.module(rt, t3, Bd.Known.of(0n, ds)), v => t5))
  %Equal.sym(@rt: Ob.Obj -> @n: Nat -> @+ds: List<&2, Bk.Def> -> List<&2, Word(8n)>, Bui.Book.build, (r => m => +es => Bui.Book.build.of(r, Bd.Defs.of(es), Bd.Known.of(m, es))), build.fun()) : {t1 == _(rt, n, ds) : List<&2, Word(8n)>}
  %Equal.sym(@+rt: Ob.Obj -> @+t: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> List<&2, Word(8n)>, Bui.Book.build.of, (+r => +t => +k => Bd.Module.first(Bui.Book.module(r, t, k), u => Bd.Module.first(Bui.Book.module(r, t, Bd.Known.plain(k)), v => Te2.module.memory(r)))), build.of()) : {t1 == _(rt, t3, t4) : List<&2, Word(8n)>}
  %{{==} : {Bd.Known.plain(t4) == Bd.Known.of(0n, ds) : Bd.Known}} : {Bd.Module.first(t2, u => Bd.Module.first(Bui.Book.module(rt, t3, _), v => t5)) == Bd.Module.first(t2, u => Bd.Module.first(Bui.Book.module(rt, t3, Bd.Known.plain(t4)), v => t5)) : List<&2, Word(8n)>}
  {==}

# FACT: the law, for any runtime rs whose program that ends at once has a module
def right(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, known: Numbers(), fits: {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), Nt.Status.memory()), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(rs), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Any(Ob.Obj.of(rs), n, ds, Bui.Book.build(Ob.Obj.of(rs), n, ds)):
  %build.same(Ob.Obj.of(rs), n, ds) : Any(Ob.Obj.of(rs), n, ds, _)
  cases(rs, n, ds, Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Bui.Book.module(Ob.Obj.of(rs), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Bui.Status.module(Ob.Obj.of(rs), Nt.Status.memory()), known, {==}, {==}, fits)

# the same in the words of the law
def right.law(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, h: Any(Ob.Obj.of(rs), n, ds, Bui.Book.build(Ob.Obj.of(rs), n, ds))) -> & c: Sp.Tried -> & ps: List<&2, Nu.Part> ->
  Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    K1.Yes(Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}])) &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)), Con{Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(rs), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  (c, (ps, (a, (b, (d, e))))) = h
  (c, (ps, (a, (b, (d, e)))))

def status.fits() -> {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory()), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory())} : Maybe<&2, List<&2, Word(8n)>>}:
  %{{==} : {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}} : {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(Rt.Runtime.funs()), _), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _)} : Maybe<&2, List<&2, Word(8n)>>}
  St.own.module(Rt.Runtime.funs(), Ss.Status.word(False{}), St.runtime.few(), St.rest.little(False{}))

# LAW
def Sp.every_function_has_the_right_origin(n, ds):
  right.law(Rt.Runtime.funs(), n, ds, right(Rt.Runtime.funs(), n, ds, rt => ps => new => fits => Nk.slots.known(rt, ps, new, fits), status.fits()))
