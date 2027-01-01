# The message to the outside is not longer than Message.most
# ==========================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../shared/target.bend as T
import ../../Model/impl.bend as F
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./sizes.bend as Sz
import ./turns.bend as Tu
import ./lessens.bend as Le0
import ./tally.bend as Ta
import ./tally_row.bend as Tw
import ./tally_evict.bend as Te
import ./most.bend as M

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Bs() -> Data:
  T.Bytes()

def Es() -> Data:
  List<&2, Ro.Entry>

def Ns() -> Data:
  List<&2, Ro.Note>

# Entries and notes
# -----------------

# the bytes of the entries, and those of the blocks that they name
def entries(+es: Es()) -> Nat:
  Nat.add(Ro.size(Ro.Entries.put(es)), Ro.Entries.size(es))

def notes(ns: Ns()) -> Nat:
  Ro.size(Ro.Notes.put(ns))

def head(+k: U32, +kids: L.Us()) -> Le(Ro.size(Ro.Name.put(k, Ro.Names.list(kids, Nil{}))), Nat.add(6n, Nat.mul(6n, M.len(kids)))):
  +xs = Ro.Names.list(kids, Nil{})
  Li.lin([Ro.size(Ro.Name.put(k, xs)), Ro.size(xs), M.len(kids)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{2n}}, Li.Ex.k{0n}}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{6n, Li.Ex.v{2n}}}, {==}, Tuple{M.name(k, xs), Tuple{M.list(kids, Nil{}), {==}}})

def block.le(+a: Nat, +b: Nat, +c: Nat, +s: Nat, +k: Nat, +t: Nat, +z: Nat, h: Le(a, Nat.add(5n, b)), g: Le(b, 1n+Nat.add(s, c)), i: Le(c, 1n+Nat.add(Nat.mul(2n, Nat.add(6n, Nat.mul(6n, k))), t))) ->
  Le(Nat.add(a, Nat.add(s, z)), Nat.add(Nat.mul(3n, Nat.add(s, Nat.add(32n, Nat.mul(5n, k)))), Nat.add(t, z))):
  Li.lin([a, b, c, s, k, t, z],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}},
      Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{6n, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{5n, Li.Ex.v{4n}}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, {==}, Tuple{h, Tuple{g, Tuple{i, {==}}}})

def block(+n: U32, +size: Nat, +k: U32, +kids: L.Us(), +es: Es()) -> Le(entries(Con{Ro.Entry.block{Ro.Spot{U32.to_nat(n), size}, k, kids}, es}), Nat.add(Nat.mul(3n, Nat.add(size, Nat.add(32n, Nat.mul(5n, M.len(kids))))), entries(es))):
  +h = Ro.Name.put(k, Ro.Names.list(kids, Nil{}))
  +tail = Ro.Entries.put(es)
  +r2 = Ro.Bytes.put(h, tail)
  +r1 = F.Field.put(size, r2)
  block.le(Ro.size(Ro.Name.put(n, r1)), Ro.size(r1), Ro.size(r2), size, M.len(kids), Ro.size(tail), Ro.Entries.size(es), M.name(n, r1), M.number(size, r2), M.bytes(h, tail, Nat.add(6n, Nat.mul(6n, M.len(kids))), head(k, kids)))

def more.le(+x: Nat, +y: Nat, +a: Nat, +b: Nat, +z: Nat, h: Le(x, Nat.add(Nat.mul(3n, a), y)), g: Le(y, Nat.add(Nat.mul(3n, b), z))) -> Le(x, Nat.add(Nat.mul(3n, Nat.add(a, b)), z)):
  Li.lin([x, y, a, b, z], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{2n}}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, Tuple{h, Tuple{g, {==}}})

# LAW: the entries for the blocks of a command
def slices(ss: Ta.Slices(), +es: Es()) -> Le(entries(L.Slices.entries(ss, es)), Nat.add(Nat.mul(3n, Ta.weight(ss)), entries(es))):
  match ss:
    case Nil{}:
      K.le.refl(entries(es))
    case Con{Ro.Slice{+k, +kids, L.Body{+n, +size}}, +rest}:
      +ys = L.Slices.entries(rest, es)
      more.le(entries(Con{Ro.Entry.block{Ro.Spot{U32.to_nat(n), size}, k, kids}, ys}), entries(ys), Nat.add(size, Nat.add(32n, Nat.mul(5n, M.len(kids)))), Ta.weight(rest), entries(es), block(n, size, k, kids, ys), slices(rest, es))

def retire.le(+a: Nat, +y: Nat, +t: Nat, +z: Nat, +k: Nat, h: Le(a, 1n+Nat.add(10n, t)), g: Le(Nat.add(t, z), Nat.add(Nat.mul(15n, k), y))) -> Le(Nat.add(2n+a, z), Nat.add(Nat.mul(15n, 1n+k), y)):
  Li.lin([a, y, t, z, k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{11n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{15n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{15n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}, Li.Ex.v{1n}}, {==}, Tuple{h, Tuple{g, {==}}})

# LAW: the entries for the keys that are given up
def retire(ks: L.Us(), +es: Es()) -> Le(entries(L.Us.retire(ks, es)), Nat.add(Nat.mul(15n, M.len(ks)), entries(es))):
  match ks:
    case Nil{}:
      K.le.refl(entries(es))
    case Con{+k, +rest}:
      +ys = L.Us.retire(rest, es)
      +h = Ro.Name.put(k, Nil{})
      retire.le(Ro.size(Ro.Bytes.put(h, Ro.Entries.put(ys))), entries(es), Ro.size(Ro.Entries.put(ys)), Ro.Entries.size(ys), M.len(rest), M.bytes(h, Ro.Entries.put(ys), 5n, M.name(k, Nil{})), retire(rest, es))

def note.le(+a: Nat, +b: Nat, +t: Nat, h: Le(a, Nat.add(b, t)), g: Le(b, 15n)) -> Le(1n+a, Nat.add(16n, t)):
  Li.lin([a, b, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, {==}, Tuple{h, Tuple{g, {==}}})

# LAW: the bytes of a note
def note(x: Ro.Note, +ns: Ns()) -> Le(notes(Con{x, ns}), Nat.add(16n, notes(ns))):
  match x:
    case Ro.Note.fork{None{}, +t, +at}:
      note.le(Ro.size(Ro.Names.put([t, at], Ro.Notes.put(ns))), 10n, notes(ns), M.names([t, at], Ro.Notes.put(ns)), {==})
    case Ro.Note.fork{Some{+p}, +t, +at}:
      note.le(Ro.size(Ro.Names.put([t, at, p], Ro.Notes.put(ns))), 15n, notes(ns), M.names([t, at, p], Ro.Notes.put(ns)), {==})
    case Ro.Note.ready{+t, +at}:
      note.le(Ro.size(Ro.Names.put([t, at], Ro.Notes.put(ns))), 10n, notes(ns), M.names([t, at], Ro.Notes.put(ns)), {==})
    case Ro.Note.none{+t}:
      note.le(Ro.size(Ro.Names.put([t], Ro.Notes.put(ns))), 5n, notes(ns), M.names([t], Ro.Notes.put(ns)), {==})
    case Ro.Note.drop{+t}:
      note.le(Ro.size(Ro.Names.put([t], Ro.Notes.put(ns))), 5n, notes(ns), M.names([t], Ro.Notes.put(ns)), {==})

# All commands
# ------------

def Odd.keys(p: L.Put) -> Nat:
  match p:
    case L.Put.evict{ks}:
      M.len(ks)
    case _:
      0n

def Odds.keys(ps: Ta.Puts()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, rest}:
      Nat.add(Odd.keys(p), Odds.keys(rest))

# c, w, k: the commands, their blocks and the keys. e, n: what was there before
def Saids(x: L.Said, -c: Nat, -w: Nat, -k: Nat, -e: Nat, -n: Nat) -> Data:
  match x:
    case L.Said{+es, +ns}:
      K.P2(Le(entries(es), Nat.add(Nat.mul(3n, w), Nat.add(Nat.mul(15n, k), e))), Le(notes(ns), Nat.add(Nat.mul(16n, c), n)))

def tell.one(p: L.Put, +es: Es(), +ns: Ns()) -> Saids(L.Put.tell(p, L.Said{es, ns}), Ta.Put.count(p), Ta.weight(Ta.Put.slices(p)), Odd.keys(p), entries(es), notes(ns)):
  match p:
    case L.Put.call{+q, +c, +cell, +ss}:
      Tuple{slices(ss, es), note(Ro.Note.fork{q, c, cell}, ns)}
    case L.Put.value{+t, +cell, +ss}:
      Tuple{slices(ss, es), note(Ro.Note.ready{t, cell}, ns)}
    case L.Put.stop{+c}:
      Tuple{K.le.refl(entries(es)), note(Ro.Note.drop{c}, ns)}
    case L.Put.local{+t}:
      Tuple{K.le.refl(entries(es)), note(Ro.Note.none{t}, ns)}
    case L.Put.evict{+ks}:
      Tuple{retire(ks, es), K.le.refl(notes(ns))}
    case L.Put.say{_}:
      Tuple{K.le.refl(entries(es)), K.le.refl(notes(ns))}

def join.le(+x: Nat, +y: Nat, +z: Nat, +w: Nat, +k: Nat, +w2: Nat, +k2: Nat, h: Le(x, Nat.add(Nat.mul(3n, w2), Nat.add(Nat.mul(15n, k2), y))), g: Le(y, Nat.add(Nat.mul(3n, w), Nat.add(Nat.mul(15n, k), z)))) ->
  Le(x, Nat.add(Nat.mul(3n, Nat.add(w, w2)), Nat.add(Nat.mul(15n, Nat.add(k, k2)), z))):
  Li.lin([x, y, z, w, k, w2, k2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.mul{15n, Li.Ex.v{6n}}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{15n, Li.Ex.v{4n}}, Li.Ex.v{2n}}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.mul{15n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}}, Li.Ex.v{2n}}}, {==}, Tuple{h, Tuple{g, {==}}})

def notes.le(+x: Nat, +y: Nat, +z: Nat, +c: Nat, +c2: Nat, h: Le(x, Nat.add(Nat.mul(16n, c2), y)), g: Le(y, Nat.add(Nat.mul(16n, c), z))) -> Le(x, Nat.add(Nat.mul(16n, Nat.add(c, c2)), z)):
  Li.lin([x, y, z, c, c2], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.v{3n}}, Li.Ex.v{2n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{2n}}, {==}, Tuple{h, Tuple{g, {==}}})

def saids.join(x: L.Said, +c: Nat, +w: Nat, +k: Nat, +c2: Nat, +w2: Nat, +k2: Nat, +e: Nat, +n: Nat, +e2: Nat, +n2: Nat, a: Saids(x, c2, w2, k2, e2, n2), h: Le(e2, Nat.add(Nat.mul(3n, w), Nat.add(Nat.mul(15n, k), e))), g: Le(n2, Nat.add(Nat.mul(16n, c), n))) ->
  Saids(x, Nat.add(c, c2), Nat.add(w, w2), Nat.add(k, k2), e, n):
  match x a:
    case L.Said{+es, +ns} Tuple{a1, a2}:
      Tuple{join.le(entries(es), e2, e, w, k, w2, k2, a1, h), notes.le(notes(ns), n2, n, c, c2, a2, g)}

def tell.next(+p: L.Put, +rest: Ta.Puts(), +es: Es(), +ns: Ns(), y: L.Said, a: Saids(y, Ta.Put.count(p), Ta.weight(Ta.Put.slices(p)), Odd.keys(p), entries(es), notes(ns)),
  ih: @+fs: Es() -> @+ms: Ns() -> Saids(L.Puts.tell(rest, L.Said{fs, ms}), Ta.count(rest), Ta.load(rest), Odds.keys(rest), entries(fs), notes(ms))) ->
  Saids(L.Puts.tell(rest, y), Ta.count(Con{p, rest}), Ta.load(Con{p, rest}), Odds.keys(Con{p, rest}), entries(es), notes(ns)):
  match y a:
    case L.Said{+fs, +ms} Tuple{a1, a2}:
      saids.join(L.Puts.tell(rest, L.Said{fs, ms}), Ta.Put.count(p), Ta.weight(Ta.Put.slices(p)), Odd.keys(p), Ta.count(rest), Ta.load(rest), Odds.keys(rest), entries(es), notes(ns), entries(fs), notes(ms), ih(fs)(ms), a1, a2)

# LAW: the entries and the notes of a message, by its commands
def tell(ps: Ta.Puts(), +es: Es(), +ns: Ns()) -> Saids(L.Puts.tell(ps, L.Said{es, ns}), Ta.count(ps), Ta.load(ps), Odds.keys(ps), entries(es), notes(ns)):
  match ps:
    case Nil{}:
      Tuple{K.le.refl(entries(es)), K.le.refl(notes(ns))}
    case Con{+p, +rest}:
      tell.next(p, rest, es, ns, L.Put.tell(p, L.Said{es, ns}), tell.one(p, es, ns), +fs => +ms => tell(rest, fs, ms))

# The last word
# -------------

def on.length(on: Maybe<&2, L.Us()>) -> Nat:
  match on:
    case Some{cs}:
      M.len(cs)
    case None{}:
      0n

def Tell.all(+w: Ro.Tell) -> Nat:
  Nat.add(Ro.size(Ro.Tell.bytes(w)), Ro.Tell.size(w))

def total(+n: Nat, +e: Nat, +q: Nat, +on: Nat) -> Nat:
  Nat.add(10n, Nat.add(Nat.mul(2n, q), Nat.add(Nat.mul(12n, on), Nat.add(Nat.mul(2n, n), e))))

def go.le(+a: Nat, +n: Nat, +t: Nat, +z: Nat, +q: Nat, +on: Nat, h: Le(a, 1n+Nat.add(Nat.mul(2n, 1n+n), t))) -> Le(Nat.add(a, z), total(n, Nat.add(t, z), q, on)):
  Li.lin([a, n, t, z, q, on], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}}, {==}, Tuple{h, {==}})

def wait.le(+a: Nat, +n: Nat, +t: Nat, +z: Nat, +c: Nat, h: Le(a, 1n+Nat.add(Nat.mul(2n, 2n+Nat.add(Nat.mul(6n, c), n)), t))) -> Le(Nat.add(a, z), total(n, Nat.add(t, z), 0n, c)):
  Li.lin([a, n, t, z, c], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{4n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}}, {==}, Tuple{h, {==}})

def ask.le(+a: Nat, +b: Nat, +n: Nat, +t: Nat, +z: Nat, +s: Nat, +on: Nat, h: Le(a, 1n+Nat.add(Nat.mul(2n, 1n+n), b)), g: Le(b, Nat.add(7n, Nat.add(s, t)))) -> Le(Nat.add(a, Nat.add(s, z)), total(n, Nat.add(t, z), s, on)):
  Li.lin([a, b, n, t, z, s, on], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}}, {==}, Tuple{h, Tuple{g, {==}}})

def ask.entry(+n: U32, +s: Nat, +tail: Bs()) -> Le(Ro.size(Ro.Entry.put(U32.to_nat(n), s, Nil{}, tail)), Nat.add(7n, Nat.add(s, Ro.size(tail)))):
  +r2 = Ro.Bytes.put(Nil{}, tail)
  +r1 = F.Field.put(s, r2)
  Li.lin([Ro.size(Ro.Name.put(n, r1)), Ro.size(r1), s, Ro.size(tail)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, Tuple{M.name(n, r1), Tuple{M.number(s, r2), {==}}})

# LAW: the bytes of a message, by its entries, its notes and its last word
def last(q: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, +es: Es(), +ns: Ns()) -> Le(Tell.all(Ro.Tell{es, ns, L.Last.of(q, on)}), total(notes(ns), entries(es), Sz.Ask.size(q), on.length(on))):
  match q on:
    case Some{L.Body{+n, +s}} +o:
      +b = {Ro.Entry.put(U32.to_nat(n), s, Nil{}, Ro.Entries.put(es)) : Bs()}
      +hd = {Ro.Names.put([0], Ro.Notes.put(ns)) : Bs()}
      ask.le(Ro.size(Ro.Bytes.put(hd, b)), Ro.size(b), notes(ns), Ro.size(Ro.Entries.put(es)), Ro.Entries.size(es), s, on.length(o), M.bytes(hd, b, 1n+notes(ns), K.le.refl(1n+notes(ns))), ask.entry(n, s, Ro.Entries.put(es)))
    case None{} None{}:
      +hd = {Ro.Names.put([7], Ro.Notes.put(ns)) : Bs()}
      go.le(Ro.size(Ro.Bytes.put(hd, Ro.Entries.put(es))), notes(ns), Ro.size(Ro.Entries.put(es)), Ro.Entries.size(es), 0n, 0n, M.bytes(hd, Ro.Entries.put(es), 1n+notes(ns), K.le.refl(1n+notes(ns))))
    case None{} Some{+cs}:
      +hd = {Ro.Names.put([3], Ro.Names.list(cs, Ro.Notes.put(ns))) : Bs()}
      wait.le(Ro.size(Ro.Bytes.put(hd, Ro.Entries.put(es))), notes(ns), Ro.size(Ro.Entries.put(es)), Ro.Entries.size(es), M.len(cs), M.bytes(hd, Ro.Entries.put(es), 2n+Nat.add(Nat.mul(6n, M.len(cs)), notes(ns)), M.list(cs, Ro.Notes.put(ns))))

# What the pair waits for
# -----------------------

type Own is Data:
  Own{ask: Maybe<&2, L.Body>, cs: L.Us()}

def own(+l: L.Link) -> Own:
  Own{L.Link.ask(l), Le0.names(L.Link.side(l, L.Who.one{}))}

def Own.ask(o: Own) -> Maybe<&2, L.Body>:
  match o:
    case Own{q, _}:
      q

def Own.named(o: Own) -> Nat:
  match o:
    case Own{_, cs}:
      M.len(cs)

# o: what the link had at first
def Rests(+o: Own, r: L.Rest) -> Data:
  match r:
    case L.Rest{l, on}:
      K.P2({own(l) == o : Own}, Le(on.length(on), Own.named(o)))

def Wokens(+o: Own, x: L.Woken) -> Data:
  match x:
    case L.Woken{l, _}:
      {own(l) == o : Own}

def set.own(l: L.Link, w: L.Who, -s: L.Side, e: {Le0.names(s) == Le0.names(L.Link.side(l, w)) : L.Us()}) -> {own(L.Link.set(l, w, s)) == own(l) : Own}:
  match l w:
    case L.Link{_, _, _, _, _, _, +one, _, _, _, +ask, _, _, _} L.Who.one{}:
      Equal.cong(L.Us(), Own, cs => Own{ask, cs}, Le0.names(s), Le0.names(one), e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def waits(s: L.Side, -x: L.Wait, h: {I.Wait.names(x) == Le0.names(s) : L.Us()}) -> {Le0.names(L.Side.with_wait(s, x)) == Le0.names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def near.of(x: L.Wait, +l: L.Link, +w: L.Who, +e: {x == L.Side.wait(L.Link.side(l, w)) : L.Wait}) -> Wokens(own(l), L.Wait.near(x, l, w)):
  match x:
    case L.Wait.named{+cs, +wake}:
      +more = {L.Calls.near(wake, l, w) : L.Us()}
      +y = {L.Wait.named{cs, more} : L.Wait}
      set.own(l, w, L.Side.with_wait(L.Link.side(l, w), y), waits(L.Link.side(l, w), y, Equal.cong(L.Wait, L.Us(), z => I.Wait.names(z), L.Wait.named{cs, wake}, L.Side.wait(L.Link.side(l, w)), e)))
    case L.Wait.any{}:
      {==}
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}

def near.if(b: Bool, +l: L.Link, +w: L.Who) -> Wokens(own(l), L.Woken.if(b, l, w)):
  match b:
    case True{}:
      near.of(L.Side.wait(L.Link.side(l, w)), l, w, {==})
    case False{}:
      {==}

def near(+l: L.Link, +w: L.Who) -> Wokens(own(l), L.Link.near(l, w)):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w)

def on.wait(x: L.Wait) -> Le(on.length(L.Wait.on(x)), M.len(I.Wait.names(x))):
  match x:
    case L.Wait.named{+cs, _}:
      K.le.refl(M.len(cs))
    case L.Wait.any{}:
      {==}
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}

def on.pick(b: Bool, +x: L.Wait) -> Le(on.length(Bool.pick(Maybe<&2, L.Us()>, b, L.Wait.on(x), None{})), M.len(I.Wait.names(x))):
  match b:
    case True{}:
      on.wait(x)
    case False{}:
      K.le.of_zero(M.len(I.Wait.names(x)))

def stuck(+s: L.Side, m: Maybe<&2, U32>) -> Le(on.length(L.Side.stuck(s, m)), M.len(Le0.names(s))):
  match m:
    case Some{_}:
      K.le.of_zero(M.len(Le0.names(s)))
    case None{}:
      on.pick(L.Side.is_idle(s) && Bool.not(L.Side.hears(s)), L.Side.wait(s))

# main waits
def rest.one(x: L.Woken, +o: Own, h: Wokens(o, x)) -> Rests(o, L.Woken.rest(x, L.Who.one{})):
  match x:
    case L.Woken{+l, +m}:
      +s = {L.Link.side(l, L.Who.one{}) : L.Side}
      +e = {h : {own(l) == o : Own}}
      Tuple{e, (%e : Le(on.length(L.Side.stuck(s, m)), Own.named(_)); stuck(s, m))}

# a helper waits for any offer
def or.of(+l: L.Link, on: Maybe<&2, L.Us()>, +o: Own, h: {own(l) == o : Own}, more: L.Link -> L.Rest, ih: @+k: L.Link -> {own(k) == o : Own} -> Rests(o, more(k))) -> Rests(o, L.Rest.or(L.Rest{l, on}, more)):
  match on:
    case Some{_}:
      Tuple{h, K.le.of_zero(Own.named(o))}
    case None{}:
      ih(l)(h)

def rest.or(x: L.Woken, +w: L.Who, +o: Own, h: Wokens(o, x), more: L.Link -> L.Rest, ih: @+l: L.Link -> {own(l) == o : Own} -> Rests(o, more(l))) -> Rests(o, L.Rest.or(L.Woken.rest(x, w), more)):
  match x:
    case L.Woken{+l, +m}:
      or.of(l, L.Side.stuck(L.Link.side(l, w), m), o, h, more, ih)

def rest.all(r: L.Rest, b: Bool, +o: Own, a: Rests(o, r)) -> Rests(o, L.Rest.all(r, b)):
  match r b a:
    case L.Rest{_, _} True{} a0:
      a0
    case L.Rest{_, _} False{} Tuple{e, _}:
      Tuple{e, K.le.of_zero(Own.named(o))}

def rest(b: Bool, +l: L.Link, +is_last: Bool) -> Rests(own(l), L.Link.rest(b, l, is_last)):
  match b:
    case True{}:
      rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), is_last || Bool.not(L.Link.runs(l)), own(l), rest.one(L.Link.near(l, L.Who.one{}), own(l), near(l, L.Who.one{})))
    case False{}:
      rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})),
        Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), own(l),
        rest.or(L.Link.near(l, L.Who.one{}), L.Who.one{}, own(l), near(l, L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}),
          +m => +e => rest.or(L.Link.near(m, L.Who.two{}), L.Who.two{}, own(l), (%e : Wokens(_, L.Link.near(m, L.Who.two{})); near(m, L.Who.two{})), k => L.Rest{k, None{}}, +k => f => Tuple{f, K.le.of_zero(Own.named(own(l)))})))

# The message
# -----------

# no heap is needed here: the blocks of a message are counted by what the link says of them
def empty() -> Sz.Heap():
  Ne.Heap{L.Supply.new(), Tr.Tree.none{}}

type Ln is Data:
  Ln{l: L.Link}

def ln.know(q: Ln) -> Data:
  Unit

def ln.goal(q: Ln, +n: U32) -> Data:
  match q:
    case Ln{l}:
      Sz.Shape.fits(empty(), n, I.shape(l, n))

def ln.at(+n: U32, x: Maybe<&2, L.Shape>) -> Sz.Shape.fits(empty(), n, x):
  match x:
    case Some{+y}:
      K.le.of_zero(W.Shape.size(y))
    case None{}:
      Unit{}

def ln.each(+q: Ln, +h: ln.know(q), +n: U32) -> ln.goal(q, n):
  match q:
    case Ln{+l}:
      ln.at(n, I.shape(l, n))

def blank(+l: L.Link) -> Sz.Shapes.fit(empty(), l):
  Ev.in(~Ln, ~ln.know, ~ln.goal, ~ln.each, Ln{l}, Unit{})

def evicted(ks: L.Us()) -> K.P2({Ta.others(L.Puts.evict(ks, Nil{})) == L.Puts.evict(ks, Nil{}) : Ta.Puts()}, K.P2({Ta.load(L.Puts.evict(ks, Nil{})) == 0n : Nat}, K.P2({Ta.count(L.Puts.evict(ks, Nil{})) == 0n : Nat}, K.P2(Ta.Loads.fit(empty(), L.Puts.evict(ks, Nil{})), {Odds.keys(L.Puts.evict(ks, Nil{})) == M.len(ks) : Nat})))):
  match ks:
    case Nil{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{Unit{}, {==}}}}}
    case Con{+k, +rest}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{Tuple{Unit{}, Unit{}}, K.add.zero(M.len(Con{k, rest}))}}}}

def Heard() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

def worded(u: Heard(), rest: Ta.Puts()) -> Ta.Puts():
  match u:
    case Some{s}:
      Con{L.Put.say{s}, rest}
    case None{}:
      rest

def worded.keys(u: Heard(), -rest: Ta.Puts()) -> {Odds.keys(worded(u, rest)) == Odds.keys(rest) : Nat}:
  match u:
    case Some{_}:
      {==}
    case None{}:
      {==}

def other.keys(p: L.Put, -rest: Ta.Puts()) -> {Odds.keys(Ta.other(p, rest)) == Nat.add(Odd.keys(p), Odds.keys(rest)) : Nat}:
  match p:
    case L.Put.say{_}:
      {==}
    case L.Put.evict{_}:
      {==}
    case L.Put.call{_, _, _, _}:
      {==}
    case L.Put.stop{_}:
      {==}
    case L.Put.value{_, _, _}:
      {==}
    case L.Put.local{_}:
      {==}

def others.keys(ps: Ta.Puts()) -> {Odds.keys(Ta.others(ps)) == Odds.keys(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.trans(Nat, Odds.keys(Ta.other(p, Ta.others(rest))), Nat.add(Odd.keys(p), Odds.keys(Ta.others(rest))), Nat.add(Odd.keys(p), Odds.keys(rest)), other.keys(p, Ta.others(rest)),
        Equal.cong(Nat, Nat, n => Nat.add(Odd.keys(p), n), Odds.keys(Ta.others(rest)), Odds.keys(rest), others.keys(rest)))

def said(l: L.Link, -ns: L.Us()) -> {Le0.still(L.Link.gone_too(l, ns)) == Le0.still(l) : Le0.Still}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.calls(l: L.Link, -ns: L.Us()) -> {L.Link.calls(l) == L.Link.calls(L.Link.gone_too(l, ns)) : Tu.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def Begin(+m: L.Link, +cap: Nat, u: Heard(), +ks: L.Us()) -> Ta.Start:
  Ta.Start{Le0.still(m), cap, Sz.turns(m), worded(u, L.Puts.evict(ks, Nil{}))}

# m: the link after the evict, n: that without the queues of the outside
def first(u: Heard(), +m: L.Link, +n: L.Link, +cap: Nat, +ks: L.Us(), -o: Bool, d: Le0.Down(m, n), h: K.P2({Ta.others(L.Puts.evict(ks, Nil{})) == L.Puts.evict(ks, Nil{}) : Ta.Puts()}, K.P2({Ta.load(L.Puts.evict(ks, Nil{})) == 0n : Nat}, K.P2({Ta.count(L.Puts.evict(ks, Nil{})) == 0n : Nat}, K.P2(Ta.Loads.fit(empty(), L.Puts.evict(ks, Nil{})), {Odds.keys(L.Puts.evict(ks, Nil{})) == M.len(ks) : Nat}))))) ->
  Ta.Tally(empty(), Begin(m, cap, u, ks), L.Line.user(L.Line{n, L.Puts.evict(ks, Nil{}), cap, o}, u)):
  match u d h:
    case Some{+s} Tuple{e, g} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, _}}}}:
      +ns = {L.Say.body(s) : L.Us()}
      Tuple{Equal.trans(Le0.Still, Le0.still(L.Link.gone_too(n, ns)), Le0.still(n), Le0.still(m), said(n, ns), e),
        Tuple{(%Equal.sym(Nat, Ta.load(L.Puts.evict(ks, Nil{})), 0n, h2) : Le(Nat.add(_, cap), cap); K.le.refl(cap)),
          Tuple{(%Equal.sym(Nat, Ta.count(L.Puts.evict(ks, Nil{})), 0n, h3) : Le(Nat.add(_, Sz.turns(L.Link.gone_too(n, ns))), Sz.turns(m)); %said.calls(n, ns) : Le(I.sum(~L.Call, ~Sz.Call.turns, _, 0), Sz.turns(m)); Tu.total.le(L.Link.calls(n), L.Link.calls(m), g)),
            Tuple{Equal.cong(Ta.Puts(), Ta.Puts(), r => Con{L.Put.say{s}, r}, Ta.others(L.Puts.evict(ks, Nil{})), L.Puts.evict(ks, Nil{}), h1), Tuple{Unit{}, h4}}}}}
    case None{} Tuple{e, g} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, _}}}}:
      Tuple{e, Tuple{(%Equal.sym(Nat, Ta.load(L.Puts.evict(ks, Nil{})), 0n, h2) : Le(Nat.add(_, cap), cap); K.le.refl(cap)),
        Tuple{(%Equal.sym(Nat, Ta.count(L.Puts.evict(ks, Nil{})), 0n, h3) : Le(Nat.add(_, Sz.turns(n)), Sz.turns(m)); Tu.total.le(L.Link.calls(n), L.Link.calls(m), g)), Tuple{h1, h4}}}}

def message.le(+x: Nat, +n: Nat, +e: Nat, +q: Nat, +on: Nat, +c: Nat, +w: Nat, +k: Nat, +cap: Nat, +named: Nat, +turns: Nat, +room: Nat, +left: Nat, h: Le(x, total(n, e, q, on)), hn: Le(n, Nat.add(Nat.mul(16n, c), 0n)), he: Le(e, Nat.add(Nat.mul(3n, w), Nat.add(Nat.mul(15n, k), 0n))),
  hc: Le(Nat.add(c, left), turns), hw: Le(Nat.add(w, room), cap), hk: Le(Nat.mul(5n, k), cap), ho: Le(on, named)) -> Le(x, Sz.Message.most(cap, q, named, turns)):
  Li.lin([x, n, e, q, on, c, w, k, cap, named, turns, room, left],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}}},
      Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.v{5n}}, Li.Ex.k{0n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.mul{15n, Li.Ex.v{7n}}, Li.Ex.k{0n}}}},
      Li.Hy{32n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{12n}}, Li.Ex.v{10n}}, Li.Hy{3n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{11n}}, Li.Ex.v{8n}}, Li.Hy{3n, Li.Ex.mul{5n, Li.Ex.v{7n}}, Li.Ex.v{8n}}, Li.Hy{12n, Li.Ex.v{4n}, Li.Ex.v{9n}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{9n}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{8n}}, Li.Ex.mul{32n, Li.Ex.v{10n}}}}}}, {==},
    Tuple{h, Tuple{hn, Tuple{he, Tuple{hc, Tuple{hw, Tuple{hk, Tuple{ho, {==}}}}}}}})

def evicted.keys(ks: L.Us()) -> {Odds.keys(L.Puts.evict(ks, Nil{})) == M.len(ks) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.add.zero(M.len(Con{k, rest}))

# LAW: from the row and the last word to the message. l: the link at first
def ended(x: L.Said, r: L.Rest, +l: L.Link, +c: Nat, +w: Nat, +k: Nat, +room: Nat, +left: Nat, a: Saids(x, c, w, k, 0n, 0n), b: Rests(own(l), r), hc: Le(Nat.add(c, left), Sz.turns(l)), hw: Le(Nat.add(w, room), L.Link.cap(l)), hk: Le(Nat.mul(5n, k), L.Link.cap(l))) ->
  Le(Sz.Out.bytes(L.Said.end(x, r)), Sz.Message.most(L.Link.cap(l), Sz.Ask.size(L.Link.ask(l)), Sz.named(l), Sz.turns(l))):
  match x r a b:
    case L.Said{+es, +ns} L.Rest{+m, +on} Tuple{a1, a2} Tuple{e, h}:
      %Equal.cong(Own, Maybe<&2, L.Body>, o => Own.ask(o), own(m), own(l), e) : Le(Tell.all(Ro.Tell{es, ns, L.Last.of(L.Link.ask(m), on)}), Sz.Message.most(L.Link.cap(l), Sz.Ask.size(_), Sz.named(l), Sz.turns(l)))
      message.le(Tell.all(Ro.Tell{es, ns, L.Last.of(L.Link.ask(m), on)}), notes(ns), entries(es), Sz.Ask.size(L.Link.ask(m)), on.length(on), c, w, k, L.Link.cap(l), Sz.named(l), Sz.turns(l), room, left,
        last(L.Link.ask(m), on, es, ns), a2, a1, hc, hw, hk, h)

def Still.own(s: Le0.Still) -> Own:
  match s:
    case Le0.Still{_, _, q, cs}:
      Own{q, cs}

def Kin.own(s: Te.Kin) -> Own:
  match s:
    case Te.Kin{_, _, q, cs, _}:
      Own{q, cs}

def Kin.cap(s: Te.Kin) -> Nat:
  match s:
    case Te.Kin{_, n, _, _, _}:
      n

def Kin.turns(s: Te.Kin) -> Nat:
  match s:
    case Te.Kin{cs, _, _, _, _}:
      I.sum(~L.Call, ~Sz.Call.turns, cs, 0)

# m: the link after the evict. ks: the keys that it gave up
def row(y: L.Line, +l: L.Link, +m: L.Link, +u: Heard(), +ks: L.Us(), +is_last: Bool, +k: Te.Same(l, m), hk: Le(Nat.mul(5n, M.len(ks)), L.Link.cap(l)), a: Ta.Tally(empty(), Begin(m, L.Link.cap(l), u, ks), y)) ->
  Le(Sz.Out.bytes(L.Line.out(y, is_last)), Sz.Message.most(L.Link.cap(l), Sz.Ask.size(L.Link.ask(l)), Sz.named(l), Sz.turns(l))):
  match y a:
    case L.Line{+n, +rev, +room, _} Tuple{+a1, Tuple{a2, Tuple{a3, Tuple{a4, _}}}}:
      +b = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(n, L.Who.out{})))) : Bool}
      +r = {L.Rest.all(L.Link.rest(L.Link.main(n), n, is_last), b) : L.Rest}
      +e = {Equal.trans(Own, own(n), own(m), own(l), Equal.cong(Le0.Still, Own, s => Still.own(s), Le0.still(n), Le0.still(m), a1), Equal.cong(Te.Kin, Own, s => Kin.own(s), Te.kin(m), Te.kin(l), k)) : {own(n) == own(l) : Own}}
      +g = {Equal.trans(Nat, Odds.keys(rev), Odds.keys(Ta.others(rev)), M.len(ks), Equal.sym(Nat, Odds.keys(Ta.others(rev)), Odds.keys(rev), others.keys(rev)),
        (%Equal.sym(Ta.Puts(), Ta.others(rev), worded(u, L.Puts.evict(ks, Nil{})), a4) : {Odds.keys(_) == M.len(ks) : Nat};
          Equal.trans(Nat, Odds.keys(worded(u, L.Puts.evict(ks, Nil{}))), Odds.keys(L.Puts.evict(ks, Nil{})), M.len(ks), worded.keys(u, L.Puts.evict(ks, Nil{})), evicted.keys(ks)))) : {Odds.keys(rev) == M.len(ks) : Nat}}
      ended(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), r, l, Ta.count(rev), Ta.load(rev), Odds.keys(rev), room, Sz.turns(n), tell(rev, Nil{}, Nil{}),
        (%e : Rests(_, r); rest.all(L.Link.rest(L.Link.main(n), n, is_last), b, own(n), rest(L.Link.main(n), n, is_last))),
        (%Equal.cong(Te.Kin, Nat, s => Kin.turns(s), Te.kin(m), Te.kin(l), k) : Le(Nat.add(Ta.count(rev), Sz.turns(n)), _); a3), a2,
        (%Equal.sym(Nat, Odds.keys(rev), M.len(ks), g) : Le(Nat.mul(5n, _), L.Link.cap(l)); hk))

def heard(x: L.Line, +l: L.Link, +is_last: Bool, h: Te.Evicts(l, Nil{}, L.Link.cap(l), x)) -> Le(Sz.Out.bytes(L.Line.out(L.Link.line(L.Who.out{}, x), is_last)), Sz.Message.most(L.Link.cap(l), Sz.Ask.size(L.Link.ask(l)), Sz.named(l), Sz.turns(l))):
  match x h:
    case L.Line{+m, +rev, +room, +o} Tuple{+k, Tuple{+e, Tuple{+ks, Tuple{+f, hk}}}}:
      +s = {L.Link.side(m, L.Who.out{}) : L.Side}
      +u = {L.Side.user(s) : Heard()}
      %Equal.sym(Nat, room, L.Link.cap(l), e) : Le(Sz.Out.bytes(L.Line.out(L.Link.line(L.Who.out{}, L.Line{m, rev, _, o}), is_last)), Sz.Message.most(L.Link.cap(l), Sz.Ask.size(L.Link.ask(l)), Sz.named(l), Sz.turns(l)))
      %Equal.sym(Ta.Puts(), rev, L.Puts.evict(ks, Nil{}), f) : Le(Sz.Out.bytes(L.Line.out(L.Link.line(L.Who.out{}, L.Line{m, _, L.Link.cap(l), o}), is_last)), Sz.Message.most(L.Link.cap(l), Sz.Ask.size(L.Link.ask(l)), Sz.named(l), Sz.turns(l)))
      +y = {L.Line{m, L.Puts.evict(ks, Nil{}), L.Link.cap(l), o} : L.Line}
      +t = {L.Side.unheard(s) : L.Side}
      row(L.Link.line(L.Who.out{}, y), l, m, u, ks, is_last, k, hk,
        Tw.line(Begin(m, L.Link.cap(l), u, ks), L.Who.out{}, y, empty(), blank(m), first(u, m, L.Link.set(m, L.Who.out{}, t), L.Link.cap(l), ks, o, Le0.set(m, L.Who.out{}, t, Le0.unheard(s)), evicted(ks))))

# LAW: the message that the outside gets
def message(+l: L.Link, +is_last: Bool) -> Sz.Message.law(l, is_last):
  heard(L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}), l, is_last, Te.evict(l, Nil{}, L.Link.cap(l), True{}, L.Who.out{}))
