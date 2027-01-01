# What a lane knows of itself stays when its work fails
# ======================================================
#
# As ./lanes_known_on.bend, but from what ./lanes_fail_writes.bend says of a failing pass: it writes one word of control (Words), and the variables in Kept stay.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nf
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_jumps.bend as J
import ./lanes_main.bend as M
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zero.bend as Q0
import ./lanes_known_on.bend as Ko
import ./lanes_joins_keeps.bend as Jk
import ./lanes_quits_sets.bend as Qt
import ./lanes_quits_words.bend as Qw
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_told.bend as Td
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_rest_word.bend as Rw
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_stays.bend as Ls

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Words(+l: Nat, +two: Nat, +ps: Vs()) -> Zo.Zones():
  Wi.Words(Ko.Start(l, two), Ko.Rel(two), ps)

# The words that are read
# -----------------------

# a word below the links of the lane
def under(+l: Nat, +two: Nat, +ps: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +p: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +f: Fn.Fits(p), +lt: Gc.Le(1n+p, Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 87n))), +h: Sa.From(Words(l, two, ps), bs, ds)) -> Ko.Reads(ds, bs, 0, Gr.U(p)):
  +e = {Pc.to.u(p, f) : {U32.to_nat(Gr.U(p)) == p : Nat}}
  +a = {Nat.mul(l, Sl.Slice.size(two)) : Nat}
  +k = {Sl.Slice.links(two) : Nat}
  +x = {(%Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, e) : Gc.Le(1n+_, U32.to_nat(Wi.Link(Ko.Start(l, two), Ko.Rel(two), G.At.full()))); (%Equal.sym(Nat, U32.to_nat(Wi.Link(Ko.Start(l, two), Ko.Rel(two), G.At.full())), Nat.add(a, Nat.add(k, 87n)), Q0.full.at(l, two, hl, ro)) : Gc.Le(1n+p, _); lt)) : Gc.Le(1n+U32.to_nat(Gr.U(p)), U32.to_nat(Wi.Link(Ko.Start(l, two), Ko.Rel(two), G.At.full())))}
  +y = {(%Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, e) : Gc.Le(1n+_, U32.to_nat(Wi.Link(Ko.Start(l, two), Ko.Rel(two), G.At.count()))); (%Equal.sym(Nat, U32.to_nat(Wi.Link(Ko.Start(l, two), Ko.Rel(two), G.At.count())), Nat.add(a, Nat.add(k, 88n)), Q0.count.at(l, two, hl, ro)) : Gc.Le(1n+p, _); K.le.trans(1n+p, Nat.add(a, Nat.add(k, 87n)), Nat.add(a, Nat.add(k, 88n)), lt, K.le.mono(a, Nat.add(k, 87n), Nat.add(k, 88n), K.le.mono(k, 87n, 88n, {==}))))) : Gc.Le(1n+U32.to_nat(Gr.U(p)), U32.to_nat(Wi.Link(Ko.Start(l, two), Ko.Rel(two), G.At.count())))}
  V.same.read(bs, ds, 0, Gr.U(p), Pl.keeps(Words(l, two, ps), bs, ds, 0, Gr.U(p), Wi.before(Ko.Start(l, two), Ko.Rel(two), ps, Gr.U(p), x, y), Pl.keeps.from(Words(l, two, ps), bs, bs, ds, Pl.from.none(Words(l, two, ps), bs), h), {==}))

def turns(+l: Nat, +two: Nat, +ps: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +h: Sa.From(Words(l, two, ps), bs, ds)) -> Ko.Reads(ds, bs, 0, 2):
  +a = {Nat.mul(l, Sl.Slice.size(two)) : Nat}
  under(l, two, ps, bs, ds, 2n, hl, ro, {==}, K.le.trans(3n, Nat.add(Sl.Slice.links(two), 87n), Nat.add(a, Nat.add(Sl.Slice.links(two), 87n)), {==}, K.le.right(a, Nat.add(Sl.Slice.links(two), 87n))), h)

def program(+l: Nat, +two: Nat, +ps: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +q: U32, h: Sa.From(Words(l, two, ps), bs, ds)) -> Ko.Reads(ds, bs, 3, q):
  match h:
    case Tuple{+qs, Tuple{+e, +i}}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, q)), Mm.Buffers.at(ds, 3), Mm.Buffers.at(bs, 3), V.puts(qs, Words(l, two, ps), bs, ds, 3, Wi.free(Ko.Start(l, two), Ko.Rel(two), ps, 3, {==}, {==}), e, i))

def raw(+l: Nat, +two: Nat, +i: U32, +bs: Mm.Buffers, +ds: Mm.Buffers, h: Ko.Reads(ds, bs, 0, Rw.Raw(l, two, i))) -> Ko.Reads(ds, bs, 0, Ko.Link(l, two, i)):
  %Pc.u.to(i) : Ko.Reads(ds, bs, 0, U32.add(Ko.Start(l, two), U32.add(Ko.Rel(two), _)))
  %Gr.nat(Sl.Slice.links(two), U32.to_nat(i)) : Ko.Reads(ds, bs, 0, U32.add(Ko.Start(l, two), _))
  h

def link(+l: Nat, +two: Nat, +ps: Vs(), +i: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +t: Qw.Yes(Re.Told.has(Qw.Stay(), i)), +hb: S.Vars.has(vs, G.Base(), Ko.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +h: Sa.From(Words(l, two, ps), bs, ds)) -> Ko.Asked(Ko.Link.exp(i), 0, n, vs, bs, ds):
  Ko.link(l, two, i, n, vs, bs, ds, hb, hr, raw(l, two, i, bs, ds, V.same.read(bs, ds, 0, Rw.Raw(l, two, i), Qw.same(l, two, ps, bs, ds, i, hl, ro, t, Qw.keeps(l, two, ps, bs, bs, ds, hl, ro, Pl.from.none(Qw.Few(Jk.Start(l, two), two, ps), bs), h)))))

def ahead(+q: Nat, +two: Nat, +ps: Vs(), +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(2n+q, 64n), +ro: Re.Room(two), +lb: Gc.Le(b, 1n), +hb: S.Vars.has(vs, G.Base(), Ko.Start(1n+q, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +hk: S.Vars.has(vs, G.Bank(), Gr.U(b)), +h: Sa.From(Words(1n+q, two, ps), bs, ds)) -> Ko.Asked(Ko.First.exp(), 0, Gr.U(1n+q), vs, bs, ds):
  +k = Sl.Slice.links(two)
  +z = Sl.Slice.size(two)
  +a = {Nat.mul(1n+q, z) : Nat}
  +sz = {Li.le([b, k], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.k{52n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (lb, Unit{}), {==}) : Gc.Le(1n+Ko.First.at(two, b), z)}
  +f = {Nf.fits.le(Nu.n32(), Ko.First.at(two, b), z, K.le.trans(Ko.First.at(two, b), 1n+Ko.First.at(two, b), z, K.le.succ(Ko.First.at(two, b), Ko.First.at(two, b), K.le.refl(Ko.First.at(two, b))), sz), Td.small.fits(two, Td.small(two, ro))) : Fn.Fits(Ko.First.at(two, b))}
  +lt = {K.le.trans(1n+Ko.First.at(two, b), a, Nat.add(a, Nat.add(k, 87n)), K.le.trans(1n+Ko.First.at(two, b), z, a, sz, Ko.more(q, two)), K.le.add(a, Nat.add(k, 87n))) : Gc.Le(1n+Ko.First.at(two, b), Nat.add(a, Nat.add(k, 87n)))}
  Ko.first(1n+q, two, b, Gr.U(1n+q), vs, bs, ds, hb, hr, hk, under(1n+q, two, ps, bs, ds, Ko.First.at(two, b), hl, ro, f, lt, h))

# The three codes
# ---------------

def fixed(+l: Nat, +two: Nat, +ps: Vs(), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, Qt.Rest()), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +h: Sa.From(Words(l, two, ps), bs, ds), k: L.Holds(L.Fixed.code(), Gr.U(l), Me.St{vs, bs})) -> L.Holds(L.Fixed.code(), Gr.U(l), Me.St{ws, ds}):
  +p = {program(l, two, ps, bs, ds, 4, h) : Ko.Reads(ds, bs, 3, 4)}
  Ls.stays(L.Fixed.code(), Gr.U(l), vs, bs, ws, ds, Qt.Rest(), r, r2, j, {==}, {==}, (Unit{}, ((Unit{}, (Unit{}, ((Unit{}, p), Unit{}))), ((Unit{}, turns(l, two, ps, bs, ds, hl, ro, h)), ((Unit{}, p), ((Unit{}, (Unit{}, Unit{})), (Unit{}, Unit{})))))), k)

def words(l: Nat, +two: Nat, +ps: Vs(), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, Qt.Rest()), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hb: S.Vars.has(vs, G.Base(), Ko.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), bk: Ko.Banked(vs), +h: Sa.From(Words(l, two, ps), bs, ds), k: L.Stays(L.Words.code(l), Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Words.code(l), Gr.U(l), Me.St{ws, ds}):
  match l hl hb bk h k:
    case 0n +hl +hb _ +h k:
      Ls.stays(G.Group.slice(L.Words.code(0n)), Gr.U(0n), vs, bs, ws, ds, Qt.Rest(), r, r2, j, {==}, {==},
        ((Ko.quiet(), link(0n, two, ps, 48, 0, vs, bs, ds, hl, ro, {==}, hb, hr, h)), ((Ko.quiet(), link(0n, two, ps, 49, 0, vs, bs, ds, hl, ro, {==}, hb, hr, h)), ((Ko.quiet(), link(0n, two, ps, 119, 0, vs, bs, ds, hl, ro, {==}, hb, hr, h)), ((Unit{}, ((Ko.quiet(), link(0n, two, ps, 100, 0, vs, bs, ds, hl, ro, {==}, hb, hr, h)), Unit{})), Unit{})))), k)
    case 1n+(+q) +hl +hb Tuple{+b, Tuple{+lb, +hk}} +h k:
      Ls.stays(G.Group.slice(L.Words.code(1n)), Gr.U(1n+q), vs, bs, ws, ds, Qt.Rest(), r, r2, j, {==}, {==}, (Unit{}, (Unit{}, ((Unit{}, ((((Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))), ahead(q, two, ps, b, vs, bs, ds, hl, ro, lb, hb, hr, hk, h)), Unit{}), Unit{})), Unit{}))), k)

def lo(l: Nat, +two: Nat, +ps: Vs(), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, Qt.Rest()), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hb: S.Vars.has(vs, G.Base(), Ko.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), bk: Ko.Banked(vs), +h: Sa.From(Words(l, two, ps), bs, ds), k: L.Stays(L.Lo.code(l), Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Lo.code(l), Gr.U(l), Me.St{ws, ds}):
  match l hl hb bk h k:
    case 0n _ _ _ _ _:
      {==}
    case 1n+(+q) +hl +hb Tuple{+b, Tuple{+lb, +hk}} +h k:
      Ls.stays(G.Group.slice(L.Lo.code(1n)), Gr.U(1n+q), vs, bs, ws, ds, Qt.Rest(), r, r2, j, {==}, {==}, ((((((Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))), ahead(q, two, ps, b, vs, bs, ds, hl, ro, lb, hb, hr, hk, h)), Unit{}), ((Unit{}, Unit{}), Unit{})), Unit{}), Unit{}), k)

# LEMMA
# -----

def known(+h: L.Here, +ps: Vs(), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, Qt.Rest()), +hl: Gc.Le(1n+L.Here.l(h), 64n), +ro: Re.Room(L.Here.two(h)), +hb: S.Vars.has(vs, G.Base(), Ko.Start(L.Here.l(h), L.Here.two(h))), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +bk: Ko.Banked(vs),
  +f: Sa.From(Words(L.Here.l(h), L.Here.two(h), ps), bs, ds), k: L.Known(h, Me.St{vs, bs}), kl: L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{vs, bs})) -> Gc.And(L.Known(h, Me.St{ws, ds}), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{ws, ds})):
  match k:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, g}}}}:
      +l = L.Here.l(h)
      +two = L.Here.two(h)
      ((fixed(l, two, ps, vs, bs, ws, ds, r, r2, j, hl, ro, f, a), (words(l, two, ps, vs, bs, ws, ds, r, r2, j, hl, ro, hb, hr, bk, f, b),
          (T.sets.stay(vs, ws, Qt.Rest(), G.Bank(), N.Other(L.Turn.r(L.Here.t(h))), r, {==}, j, c),
            (T.sets.stay(vs, ws, Qt.Rest(), G.Vars(), Gr.U(M.Turn.w(L.Here.t(h))), r, {==}, j, d), Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Ko.long(vs, ws, Qt.Rest(), j), g))))),
        lo(l, two, ps, vs, bs, ws, ds, r, r2, j, hl, ro, hb, hr, bk, f, kl))
