# The first open entry after Show
# ===============================
#
# The save counts one more entry when the record of the entry Fc is zero (Over of ./lanes_saves_on.bend). LEMMA marks: with Show that entry is the first new one, and its record is zero only if nobody can take it; so Marks of ./lanes_shows_task.bend holds for the count that is saved.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ./lanes_more_count.bend as Mco
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ./lanes_save_plain.bend as Spl
import ./lanes_shows_task.bend as Ta

def Bs() -> Data:
  Mm.Buffers

def Es() -> Data:
  List<&2, S.Entry>

def opens(os: Es(), h: Gc.Le(Ta.Len(os), 0n)) -> {S.Entries.open(os) == Nil{} : List<&2, Nat>}:
  match os:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      K.ff({S.Entries.open(Con{e, rest}) == Nil{} : List<&2, Nat>}, h)

def none.more(+o: Nat, +d: Nat, +s: Nat, +h: Gc.Le(Nat.add(o, Nat.add(d, s)), Nat.add(o, d))) -> Gc.Le(s, 0n):
  Li.le([o, d, s], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.v{2n}, Li.E.k{0n}, (h, Unit{}), {==})

def le.same(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Gc.Le(b, a):
  %e : Gc.Le(_, a)
  K.le.refl(a)

# no old entry is open
def olds(+w: Bs(), +two: Nat, +o: Nat, +es: Es(), +l44: S.Link.is(w, two, 44, Gr.U(Nat.add(o, Ta.Len(es)))), h: N.Entries.count(w, two, o, es)) -> {S.Entries.open(es) == Nil{} : List<&2, Nat>}:
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{+ee, Tuple{+op, Tuple{_, Tuple{+le, Tuple{+h44, _}}}}}}}:
      +el = {(%Equal.sym(Es(), es, List.append(&2, S.Entry, ds, os), ee) : {Ta.Len(_) == Nat.add(Ta.Len(ds), Ta.Len(os)) : Nat}; Ta.len.app(ds, os)) : {Ta.Len(es) == Nat.add(Ta.Len(ds), Ta.Len(os)) : Nat}}
      +dk = {K.le.mono(o, Ta.Len(ds), Ta.Len(es), (%Equal.sym(Nat, Ta.Len(es), Nat.add(Ta.Len(ds), Ta.Len(os)), el) : Gc.Le(Ta.Len(ds), _); K.le.add(Ta.Len(ds), Ta.Len(os)))) : Gc.Le(Nat.add(o, Ta.Len(ds)), Nat.add(o, Ta.Len(es)))}
      +l24 = {K.le.trans(Nat.add(o, Ta.Len(es)), 8n, 24n, le, {==}) : Gc.Le(Nat.add(o, Ta.Len(es)), 24n)}
      +q = {Mco.nat.same(Nat.add(o, Ta.Len(ds)), Nat.add(o, Ta.Len(es)), Mco.fits(Nat.add(o, Ta.Len(ds)), K.le.trans(Nat.add(o, Ta.Len(ds)), Nat.add(o, Ta.Len(es)), 24n, dk, l24)), Mco.fits(Nat.add(o, Ta.Len(es)), l24), Mco.some(S.Link(w, two, 44), Gr.U(Nat.add(o, Ta.Len(ds))), Gr.U(Nat.add(o, Ta.Len(es))), h44, l44)) : {Nat.add(o, Ta.Len(ds)) == Nat.add(o, Ta.Len(es)) : Nat}}
      %Equal.sym(Es(), es, List.append(&2, S.Entry, ds, os), ee) : {S.Entries.open(_) == Nil{} : List<&2, Nat>}
      Ta.open.app(ds, os, op, opens(os, none.more(o, Ta.Len(ds), Ta.Len(os), (%el : Gc.Le(Nat.add(o, _), Nat.add(o, Ta.Len(ds))); le.same(Nat.add(o, Ta.Len(ds)), Nat.add(o, Ta.Len(es)), q)))))

# the record of the first new entry
def First(xs: Rl.News(), +a: Nat, +x: U32) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+n, _}:
      {x == Rl.Given(n, a) : U32}

def closed(+f: Fl.Frame, +fs: S.Frames(), +m: Nat, +c: Nat, +fl: U32, +fh: U32, +fw: U32, +rest: Rl.News(), +es: Es(), +o: Nat, +a: Nat, +op: {S.Entries.open(es) == Nil{} : List<&2, Nat>}) -> Ta.Marks(o, Ta.Es(es, Con{Rl.New.closed{f, fs, m, c, fl, fh, fw}, rest}, a), U32.add(Gr.U(Nat.add(o, Ta.Len(es))), 1)):
  Ta.more(es, f, fs, Rl.Entries(rest, Rs.Next(Rl.New.one(Rl.New.closed{f, fs, m, c, fl, fh, fw}), a)), Ta.Es(es, Con{Rl.New.closed{f, fs, m, c, fl, fh, fw}, rest}, a), o, Gr.U(Nat.add(o, Ta.Len(es))), {==}, op, Ta.wait.new(rest, Rs.Next(Rl.New.one(Rl.New.closed{f, fs, m, c, fl, fh, fw}), a)), {==})

def skip.new(x: Rl.New, +rest: Rl.News(), +es: Es(), +o: Nat, +a: Nat, +nz: {U32.is_eq(S.Bytes(a), 0) == False{} : Bool}, +op: {S.Entries.open(es) == Nil{} : List<&2, Nat>}, g: {U32.is_eq(Rl.Given(x, a), 0) == True{} : Bool}) -> Ta.Marks(o, Ta.Es(es, Con{x, rest}, a), U32.add(Gr.U(Nat.add(o, Ta.Len(es))), 1)):
  match x:
    case Rl.New.offer{+of, +fs, +m, +c, +fl, +fh, +fw}:
      K.ft(Ta.Marks(o, Ta.Es(es, Con{Rl.New.offer{of, fs, m, c, fl, fh, fw}, rest}, a), U32.add(Gr.U(Nat.add(o, Ta.Len(es))), 1)), Equal.trans(Bool, True{}, U32.is_eq(S.Bytes(a), 0), False{}, Equal.sym(Bool, U32.is_eq(S.Bytes(a), 0), True{}, g), nz))
    case Rl.New.closed{+f, +fs, +m, +c, +fl, +fh, +fw}:
      closed(f, fs, m, c, fl, fh, fw, rest, es, o, a, op)

def skip(xs: Rl.News(), +zs: Ta.Noteds(), +es: Es(), +o: Nat, +a: Nat, +x: U32, +nz: {U32.is_eq(S.Bytes(a), 0) == False{} : Bool}, +op: {S.Entries.open(es) == Nil{} : List<&2, Nat>}, +l1: {U32.is_lt(Gr.U(Nat.add(o, Ta.Len(es))), Gr.U(Nat.add(Nat.add(o, Ta.Len(es)), Ta.Lens(Ta.All(xs, zs))))) == True{} : Bool}, +l2: {U32.is_lt(Gr.U(Nat.add(o, Ta.Len(es))), 8) == True{} : Bool}, +f: Ta.Full(Nat.add(Nat.add(o, Ta.Len(es)), Rl.Count(Rl.Ones(xs))), zs), fi: First(xs, a, x), z: {U32.is_eq(x, 0) == True{} : Bool}) -> Ta.Marks(o, Ta.Es(es, xs, a), U32.add(Gr.U(Nat.add(o, Ta.Len(es))), 1)):
  match xs:
    case Nil{}:
      Empty.absurd(Ta.Marks(o, Ta.Es(es, Nil{}, a), U32.add(Gr.U(Nat.add(o, Ta.Len(es))), 1)), Ta.none(Nat.add(o, Ta.Len(es)), zs, Gr.U(Nat.add(o, Ta.Len(es))), {==}, l1, l2, (%K.add.zero(Nat.add(o, Ta.Len(es))) : Ta.Full(_, zs); f)))
    case Con{+n, +rest}:
      skip.new(n, rest, es, o, a, nz, op, (%fi : {U32.is_eq(_, 0) == True{} : Bool}; z))

# LEMMA. b: the save counts one more, x: the record that it looks at
def marks(b: Bool, +w: Bs(), +two: Nat, +o: Nat, +es: Es(), +xs: Rl.News(), +zs: Ta.Noteds(), +a: Nat, +x: U32, +nz: {U32.is_eq(S.Bytes(a), 0) == False{} : Bool}, +l44: S.Link.is(w, two, 44, Gr.U(Nat.add(o, Ta.Len(es)))), +h: N.Entries.count(w, two, o, es), +f: Ta.Full(Nat.add(Nat.add(o, Ta.Len(es)), Rl.Count(Rl.Ones(xs))), zs), +fi: First(xs, a, x),
  +e: {Bool.and(Bool.and(U32.is_lt(Gr.U(Nat.add(o, Ta.Len(es))), Gr.U(Nat.add(Nat.add(o, Ta.Len(es)), Ta.Lens(Ta.All(xs, zs))))), U32.is_lt(Gr.U(Nat.add(o, Ta.Len(es))), 8)), U32.is_eq(x, 0)) == b : Bool}) -> Ta.Marks(o, Ta.Es(es, xs, a), Spl.Fc.now(b, Gr.U(Nat.add(o, Ta.Len(es))))):
  match b:
    case False{}:
      Ta.marks(w, two, o, es, xs, a, Gr.U(Nat.add(o, Ta.Len(es))), l44, h)
    case True{}:
      +p = {U32.is_lt(Gr.U(Nat.add(o, Ta.Len(es))), Gr.U(Nat.add(Nat.add(o, Ta.Len(es)), Ta.Lens(Ta.All(xs, zs))))) : Bool}
      +q = {U32.is_lt(Gr.U(Nat.add(o, Ta.Len(es))), 8) : Bool}
      +pq = {K.and.l(Bool.and(p, q), U32.is_eq(x, 0), e) : {Bool.and(p, q) == True{} : Bool}}
      skip(xs, zs, es, o, a, x, nz, olds(w, two, o, es, l44, h), K.and.l(p, q, pq), K.and.r(p, q, pq), f, fi, K.and.r(Bool.and(p, q), U32.is_eq(x, 0), e))
