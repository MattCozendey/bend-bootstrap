# roles: the functions of the runtime of the main role
# ====================================================
#
# Generated from the places that gc_funs.bend gives: the collector's own functions are there as they were, and the ones of
# collect.bend for Rt.alloc and Rt.collect.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../slots.bend as Ss
import ../collect.bend as Co
import ../main.bend as Ma
import ../pays.bend as Py

def Fs() -> Data:
  List<&2, Nt.Fun>

# the runtime as the role has it; y: the layout of the target
def Funs(+b: Nat, +y: Rt.Layout, +pays: Py.Pays) -> Fs():
  Ma.Runtime.role(Co.Runtime.funs(~(n => 0n), ~(c => Ma.Mark.off(c)), ~(u => n => a => Ma.Collect.on(u, n, a)), Ma.Code.collect(b), y), b, Ss.Layout.role(y), pays)

def z() -> Nat:
  Rt.Sweep.pages()

# what the role makes of one function
def Turn(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, f: Nt.Fun) -> Nt.Fun:
  Ma.Fun.role(Co.Fun.keep(f, Ma.Code.collect(b), Ss.Slots.of(y), Ss.Layout.role(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a)), b, Ss.Layout.role(y), pays)

def Turned(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, fs: Fs()) -> Fs():
  Ma.Runtime.role(Co.Funs.keep(~(n => 0n), ~(c => Ma.Mark.off(c)), ~(u => n => a => Ma.Collect.on(u, n, a)), fs, Ma.Code.collect(b), Ss.Slots.of(y), Ss.Layout.role(y)), b, Ss.Layout.role(y), pays)

def turn.at(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, ds: Fs(), i: Nat, +d: Nt.Fun, h: {Fu.Fun.at(ds, i) == Some{d} : Maybe<&2, Nt.Fun>}) -> {Fu.Fun.at(Turned(b, y, pays, ds), i) == Some{Turn(b, y, pays, d)} : Maybe<&2, Nt.Fun>}:
  match ds i h:
    case Nil{} 0n h:
      K.none.some(Nt.Fun, {Fu.Fun.at(Turned(b, y, pays, Nil{}), 0n) == Some{Turn(b, y, pays, d)} : Maybe<&2, Nt.Fun>}, d, h)
    case Nil{} 1n+(+p) h:
      K.none.some(Nt.Fun, {Fu.Fun.at(Turned(b, y, pays, Nil{}), 1n+p) == Some{Turn(b, y, pays, d)} : Maybe<&2, Nt.Fun>}, d, h)
    case Con{+c, _} 0n h:
      Equal.cong(Nt.Fun, Maybe<&2, Nt.Fun>, f => Some{Turn(b, y, pays, f)}, c, d, K.some.inj(Nt.Fun, c, d, h))
    case Con{_, +rest} 1n+(+p) h:
      turn.at(b, y, pays, rest, p, d, h)

# the function i, which was d, is e now
def find(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs), +i: Nat, +d: Nt.Fun, +e: Nt.Fun, at: {Fu.Fun.at(Rt.Runtime.funs.of(Ss.Layout.role(y)), i) == Some{d} : Maybe<&2, Nt.Fun>}, t: {Turn(b, y, pays, d) == e : Nt.Fun}) -> {Nt.Fun.find(fs, D.Fun.name(e)) == Some{e} : Maybe<&2, Nt.Fun>}:
  Fu.find(Funs(b, y, pays), i, e, fs, linked, Equal.trans(Maybe<&2, Nt.Fun>, Fu.Fun.at(Funs(b, y, pays), i), Some{Turn(b, y, pays, d)}, Some{e}, turn.at(b, y, pays, Rt.Runtime.funs.of(Ss.Layout.role(y)), i, d, at), Equal.cong(Nt.Fun, Maybe<&2, Nt.Fun>, f => Some{f}, Turn(b, y, pays, d), e, t)))

# The collector's own functions
# -----------------------------

def core.ensure(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(Ss.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, 8n, Rt.Fun.ensure(Ss.Layout.role(y)), Rt.Fun.ensure(Ss.Layout.role(y)), {==}, {==})

def core.copy(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, 9n, Rt.Fun.copy(), Rt.Fun.copy(), {==}, {==})

def core.move(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, 10n, Rt.Fun.move(), Rt.Fun.move(), {==}, {==})

def core.scan(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, 11n, Rt.Fun.scan(), Rt.Fun.scan(), {==}, {==})

def core.slide(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, 12n, Rt.Fun.slide(), Rt.Fun.slide(), {==}, {==})

def core.reserve(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rt.Fun.reserve(Ss.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, 13n, Rt.Fun.reserve(Ss.Layout.role(y)), Rt.Fun.reserve(Ss.Layout.role(y)), {==}, {==})

def core.reserve.from(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{Rt.Fun.reserve.from(Ss.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, 14n, Rt.Fun.reserve.from(Ss.Layout.role(y)), Rt.Fun.reserve.from(Ss.Layout.role(y)), {==}, {==})

def core.gather(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{Rt.Fun.gather(Ss.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, 15n, Rt.Fun.gather(Ss.Layout.role(y)), Rt.Fun.gather(Ss.Layout.role(y)), {==}, {==})

def core.room(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Rt.Fun.room(Ss.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n16(), Rt.Fun.room(Ss.Layout.role(y)), Rt.Fun.room(Ss.Layout.role(y)), {==}, {==})

def core.major(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.major()}) == Some{Rt.Fun.major(Ss.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n17(), Rt.Fun.major(Ss.Layout.role(y)), Rt.Fun.major(Ss.Layout.role(y)), {==}, {==})

def core.follow(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n103(), Rt.Fun.follow(), Rt.Fun.follow(), {==}, {==})

def core.array.high(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.high()}) == Some{Rt.Fun.array.high()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n90(), Rt.Fun.array.high(), Rt.Fun.array.high(), {==}, {==})

def core.tidy(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy()}) == Some{Rt.Fun.tidy(Ss.Layout.role(y), z())} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n92(), Rt.Fun.tidy(Ss.Layout.role(y), z()), Rt.Fun.tidy(Ss.Layout.role(y), z()), {==}, {==})

def core.tidy.sweep(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(Ss.Layout.role(y), z())} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n93(), Rt.Fun.tidy.sweep(Ss.Layout.role(y), z()), Rt.Fun.tidy.sweep(Ss.Layout.role(y), z()), {==}, {==})

def core.tidy.clear(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.clear()}) == Some{Rt.Fun.tidy.clear()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n94(), Rt.Fun.tidy.clear(), Rt.Fun.tidy.clear(), {==}, {==})

def core.tidy.scan(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.scan()}) == Some{Rt.Fun.tidy.scan()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n95(), Rt.Fun.tidy.scan(), Rt.Fun.tidy.scan(), {==}, {==})

def core.tidy.next(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.next()}) == Some{Rt.Fun.tidy.next()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n96(), Rt.Fun.tidy.next(), Rt.Fun.tidy.next(), {==}, {==})

def core.tidy.live(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.live()}) == Some{Rt.Fun.tidy.live()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n97(), Rt.Fun.tidy.live(), Rt.Fun.tidy.live(), {==}, {==})

def core.tidy.walk(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.walk()}) == Some{Rt.Fun.tidy.walk(Ss.Layout.role(y), z())} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n98(), Rt.Fun.tidy.walk(Ss.Layout.role(y), z()), Rt.Fun.tidy.walk(Ss.Layout.role(y), z()), {==}, {==})

def core.array.copy(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.copy()}) == Some{Rt.Fun.array.copy()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n77(), Rt.Fun.array.copy(), Rt.Fun.array.copy(), {==}, {==})

def core.array.room(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Rt.Fun.array.room()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n76(), Rt.Fun.array.room(), Rt.Fun.array.room(), {==}, {==})

def core.array.find.gap(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find.gap()}) == Some{Rt.Fun.array.find.gap()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n91(), Rt.Fun.array.find.gap(), Rt.Fun.array.find.gap(), {==}, {==})

def core.array.all(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n78(), Rt.Fun.array.all(), Rt.Fun.array.all(), {==}, {==})

def core.array.find(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n84(), Rt.Fun.array.find(), Rt.Fun.array.find(), {==}, {==})

def core.array.old(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.old()}) == Some{Rt.Fun.array.old()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n74(), Rt.Fun.array.old(), Rt.Fun.array.old(), {==}, {==})

def core.array.move(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.move()}) == Some{Rt.Fun.array.move()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n88(), Rt.Fun.array.move(), Rt.Fun.array.move(), {==}, {==})

def core.array.put(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.put()}) == Some{Rt.Fun.array.put()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n87(), Rt.Fun.array.put(), Rt.Fun.array.put(), {==}, {==})

def core.array.seal(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n79(), Rt.Fun.array.seal(), Rt.Fun.array.seal(), {==}, {==})

def core.array.take(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.take()}) == Some{Rt.Fun.array.take()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n99(), Rt.Fun.array.take(), Rt.Fun.array.take(), {==}, {==})

def core.tidy.heal(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.heal()}) == Some{Rt.Fun.tidy.heal()} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n101(), Rt.Fun.tidy.heal(), Rt.Fun.tidy.heal(), {==}, {==})

def core.in(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> Sp.Funs.in(Gc.Core.funs(Ss.Layout.role(y), z()), fs):
  (core.ensure(b, y, pays, fs, linked), (core.copy(b, y, pays, fs, linked), (core.move(b, y, pays, fs, linked), (core.scan(b, y, pays, fs, linked), (core.slide(b, y, pays, fs, linked), (core.reserve(b, y, pays, fs, linked), (core.reserve.from(b, y, pays, fs, linked), (core.gather(b, y, pays, fs, linked), (core.room(b, y, pays, fs, linked), (core.major(b, y, pays, fs, linked), (core.follow(b, y, pays, fs, linked), (core.array.high(b, y, pays, fs, linked), (core.tidy(b, y, pays, fs, linked), (core.tidy.sweep(b, y, pays, fs, linked), (core.tidy.clear(b, y, pays, fs, linked), (core.tidy.scan(b, y, pays, fs, linked), (core.tidy.next(b, y, pays, fs, linked), (core.tidy.live(b, y, pays, fs, linked), (core.tidy.walk(b, y, pays, fs, linked), (core.array.copy(b, y, pays, fs, linked), (core.array.room(b, y, pays, fs, linked), (core.array.find.gap(b, y, pays, fs, linked), (core.array.all(b, y, pays, fs, linked), (core.array.find(b, y, pays, fs, linked), (core.array.old(b, y, pays, fs, linked), (core.array.move(b, y, pays, fs, linked), (core.array.put(b, y, pays, fs, linked), (core.array.seal(b, y, pays, fs, linked), (core.array.take(b, y, pays, fs, linked), (core.tidy.heal(b, y, pays, fs, linked), Unit{}))))))))))))))))))))))))))))))

# LEMMA: the role has them
def core(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> Gc.Core(Ss.Layout.role(y), fs):
  (z(), (core.in(b, y, pays, fs, linked), (Fu.words.some(z(), {==}), Fu.words.fit(z(), {==}))))

# LEMMA: Rt.alloc
def start(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Co.Fun.start(Ma.Code.collect(b), Ss.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  find(b, y, pays, fs, linked, Nu.n23(), Rt.Fun.alloc(Ss.Layout.role(y)), Co.Fun.start(Ma.Code.collect(b), Ss.Layout.role(y)), {==}, {==})

# Rt.collect of n words
def Has(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +n: Nat) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n)}) == Some{Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), n)} : Maybe<&2, Nt.Fun>}

def Each(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), k: Nat, +n: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Sp.And(Has(b, y, pays, fs, n), Each(b, y, pays, fs, p, 1n+n))

def each.at(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), k: Nat, i: Nat, +n: Nat, le: Sp.Le(1n+i, k), h: Each(b, y, pays, fs, k, n)) -> Has(b, y, pays, fs, Nat.add(i, n)):
  match k i le h:
    case 0n +j l _:
      K.ff(Has(b, y, pays, fs, Nat.add(j, n)), l)
    case 1n+_ 0n _ Tuple{e, _}:
      e
    case 1n+(+p) 1n+(+j) l Tuple{_, more}:
      %K.add.succ(j, n) : Has(b, y, pays, fs, _)
      each.at(b, y, pays, fs, p, j, 1n+n, l, more)

def each(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs)) -> Each(b, y, pays, fs, 41n, 0n):
  (find(b, y, pays, fs, linked, Nu.n42(), Rt.Fun.collect(0n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 0n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n43(), Rt.Fun.collect(1n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 1n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n44(), Rt.Fun.collect(2n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 2n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n45(), Rt.Fun.collect(3n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 3n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n46(), Rt.Fun.collect(4n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 4n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n47(), Rt.Fun.collect(5n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 5n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n48(), Rt.Fun.collect(6n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 6n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n49(), Rt.Fun.collect(7n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 7n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n50(), Rt.Fun.collect(8n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 8n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n51(), Rt.Fun.collect(9n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 9n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n52(), Rt.Fun.collect(10n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 10n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n53(), Rt.Fun.collect(11n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 11n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n54(), Rt.Fun.collect(12n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 12n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n55(), Rt.Fun.collect(13n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 13n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n56(), Rt.Fun.collect(14n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 14n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n57(), Rt.Fun.collect(15n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 15n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n58(), Rt.Fun.collect(16n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 16n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n59(), Rt.Fun.collect(17n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 17n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n60(), Rt.Fun.collect(18n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 18n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n61(), Rt.Fun.collect(19n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 19n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n62(), Rt.Fun.collect(20n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 20n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n63(), Rt.Fun.collect(21n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 21n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n64(), Rt.Fun.collect(22n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 22n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n65(), Rt.Fun.collect(23n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 23n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n66(), Rt.Fun.collect(24n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 24n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n111(), Rt.Fun.collect(25n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 25n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n112(), Rt.Fun.collect(26n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 26n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n113(), Rt.Fun.collect(27n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 27n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n114(), Rt.Fun.collect(28n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 28n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n115(), Rt.Fun.collect(29n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 29n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n116(), Rt.Fun.collect(30n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 30n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n117(), Rt.Fun.collect(31n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 31n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n118(), Rt.Fun.collect(32n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 32n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n119(), Rt.Fun.collect(33n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 33n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n120(), Rt.Fun.collect(34n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 34n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n121(), Rt.Fun.collect(35n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 35n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n122(), Rt.Fun.collect(36n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 36n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n123(), Rt.Fun.collect(37n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 37n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n124(), Rt.Fun.collect(38n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 38n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n125(), Rt.Fun.collect(39n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 39n), {==}, {==}),
    (find(b, y, pays, fs, linked, Nu.n126(), Rt.Fun.collect(40n), Co.Fun.collect(Ma.Code.collect(b), Ss.Slots.of(y), n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), 40n), {==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))))))

# LEMMA: the role has its own function for each of them
def collect(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: Fs(), +linked: Sp.Funs.in(Funs(b, y, pays), fs), +n: Nat, +few: Sp.Le(n, Nu.n40())) -> Has(b, y, pays, fs, n):
  %K.add.zero(n) : Has(b, y, pays, fs, _)
  each.at(b, y, pays, fs, 41n, n, 0n, few, each(b, y, pays, fs, linked))
