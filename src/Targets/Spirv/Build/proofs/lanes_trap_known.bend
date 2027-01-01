# What a lane knows of itself stays when it comes to a jump with a wrong number of words
# =======================================================================================
#
# As ./lanes_quits_known.bend, for a pass that writes the status as well, last of all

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
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_jumps.bend as J
import ./lanes_main.bend as M
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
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
import ./lanes_quits_known.bend as Qk
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/writes.bend as W

def Vs() -> Data:
  List<&2, U32>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Six(+j: U32, +ds: Mm.Buffers, +ds6: Mm.Buffers) -> Data:
  Gc.And({Me.Read(ds, 0, j) == Some{0} : Maybe<&2, U32>}, {Me.Write(ds, 0, j, 6) == Some{ds6} : Maybe<&2, Mm.Buffers>})

# the pass wrote the words of a lane that fails, and last of all 6 over the 0 of the status
def Did(+l: Nat, +two: Nat, +ps: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, d0 => Gc.And(Sa.From(Qk.Words(l, two, ps), bs, d0), Six(Ko.Start(l, two), d0, ds)))

# The status is another word
# --------------------------

def by.no(+q: Bool, e: No(q)) -> {Bool.or(False{}, Bool.not(q)) == True{} : Bool}:
  %Equal.sym(Bool, q, False{}, e) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}
  {==}

def back(+l: Nat, +two: Nat, +d0: Mm.Buffers, +ds: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +q: U32, +w: {Me.Write(d0, 0, Ko.Start(l, two), 6) == Some{ds} : Maybe<&2, Mm.Buffers>}, +g: {W.Apart(0, Ko.Start(l, two), b, q) == True{} : Bool}, h: Ko.Reads(d0, bs, b, q)) -> Ko.Reads(ds, bs, b, q):
  Equal.trans(Maybe<&2, U32>, Me.Read(ds, b, q), Me.Read(d0, b, q), Me.Read(bs, b, q), W.other(d0, 0, Ko.Start(l, two), 6, ds, b, q, w, g), h)

def start.at(+l: Nat, +two: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> {U32.to_nat(Ko.Start(l, two)) == Nat.mul(l, Sl.Slice.size(two)) : Nat}:
  +a = {Nat.mul(l, Sl.Slice.size(two)) : Nat}
  Pc.to.u(a, (%K.add.zero(a) : Pc.Fits(_); V.places.fit(l, two, 0n, hl, {==}, V.fits(two, ro))))

def ne.if(+b: Bool, +q: U32, +s: U32, +x: Nat, +y: Nat, +e1: {U32.to_nat(q) == x : Nat}, +e2: {U32.to_nat(s) == y : Nat}, +n: No(Nat.is_eq(x, y)), +e: {U32.is_eq(q, s) == b : Bool}) -> No(b):
  match b e:
    case False{} _:
      {==}
    case True{} +e:
      +z = {(%e2 : {x == _ : Nat}; (%Q.eq.of(q, s, e) : {x == U32.to_nat(_) : Nat}; Equal.sym(Nat, U32.to_nat(q), x, e1))) : {x == y : Nat}}
      K.ft(No(True{}), (%n : {True{} == _ : Bool}; (%z : {True{} == Nat.is_eq(x, _) : Bool}; Equal.sym(Bool, Nat.is_eq(x, x), True{}, K.eq.refl(x)))))

def ne(+q: U32, +s: U32, +x: Nat, +y: Nat, +e1: {U32.to_nat(q) == x : Nat}, +e2: {U32.to_nat(s) == y : Nat}, +n: No(Nat.is_eq(x, y))) -> No(U32.is_eq(q, s)):
  ne.if(U32.is_eq(q, s), q, s, x, y, e1, e2, n, {==})

def less(+a: Nat, +p: Nat, +h: Gc.Le(1n, p)) -> {Nat.is_lt(a, Nat.add(a, p)) == True{} : Bool}:
  K.le.lt(a, Nat.add(a, p), Li.le([a, p], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (h, Unit{}), {==}))

def more(+a: Nat, +p: Nat, +h: Gc.Le(1n, p)) -> No(Nat.is_eq(Nat.add(a, p), a)):
  Equal.trans(Bool, Nat.is_eq(Nat.add(a, p), a), Nat.is_eq(a, Nat.add(a, p)), False{}, Q.neq.sym(Nat.add(a, p), a), K.lt.ne(a, Nat.add(a, p), less(a, p, h)))

def ne.raw(+l: Nat, +two: Nat, +i: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hi: Gc.Le(1n+U32.to_nat(i), 128n)) -> No(U32.is_eq(Rw.Raw(l, two, i), Ko.Start(l, two))):
  +a = {Nat.mul(l, Sl.Slice.size(two)) : Nat}
  +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
  ne(Rw.Raw(l, two, i), Ko.Start(l, two), Nat.add(a, p), a, V.here(l, two, p, V.places.fit(l, two, p, hl, Sl.link.word(two, U32.to_nat(i), hi), V.fits(two, ro))), start.at(l, two, hl, ro),
    more(a, p, K.le.trans(1n, Sl.Slice.links(two), p, {==}, K.le.add(Sl.Slice.links(two), U32.to_nat(i)))))

def two.no(l: Nat, +two: Nat) -> No(Nat.is_eq(2n, Nat.mul(l, Sl.Slice.size(two)))):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

def ne.turns(+l: Nat, +two: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> No(U32.is_eq(Gr.U(2n), Ko.Start(l, two))):
  ne(Gr.U(2n), Ko.Start(l, two), 2n, Nat.mul(l, Sl.Slice.size(two)), {==}, start.at(l, two, hl, ro), two.no(l, two))

def ne.ahead(+q: Nat, +two: Nat, +p: Nat, +hl: Gc.Le(2n+q, 64n), +ro: Re.Room(two), +f: Pc.Fits(p), +lt: Gc.Le(1n+p, Nat.mul(1n+q, Sl.Slice.size(two)))) -> No(U32.is_eq(Gr.U(p), Ko.Start(1n+q, two))):
  ne(Gr.U(p), Ko.Start(1n+q, two), p, Nat.mul(1n+q, Sl.Slice.size(two)), Pc.to.u(p, f), start.at(1n+q, two, hl, ro), K.lt.ne(p, Nat.mul(1n+q, Sl.Slice.size(two)), K.le.lt(p, Nat.mul(1n+q, Sl.Slice.size(two)), lt)))

def under(+l: Nat, +two: Nat, +ps: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +p: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +f: Fn.Fits(p), +lt: Gc.Le(1n+p, Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 87n))), +ne: No(U32.is_eq(Gr.U(p), Ko.Start(l, two))), h: Did(l, two, ps, bs, ds)) -> Ko.Reads(ds, bs, 0, Gr.U(p)):
  match h:
    case Tuple{+d0, Tuple{+h0, Tuple{_, +w}}}:
      back(l, two, d0, ds, bs, 0, Gr.U(p), w, by.no(U32.is_eq(Gr.U(p), Ko.Start(l, two)), ne), Qk.under(l, two, ps, bs, d0, p, hl, ro, f, lt, h0))

def turns(+l: Nat, +two: Nat, +ps: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +h: Did(l, two, ps, bs, ds)) -> Ko.Reads(ds, bs, 0, 2):
  +a = {Nat.mul(l, Sl.Slice.size(two)) : Nat}
  under(l, two, ps, bs, ds, 2n, hl, ro, {==}, K.le.trans(3n, Nat.add(Sl.Slice.links(two), 87n), Nat.add(a, Nat.add(Sl.Slice.links(two), 87n)), {==}, K.le.right(a, Nat.add(Sl.Slice.links(two), 87n))), ne.turns(l, two, hl, ro), h)

def program(+l: Nat, +two: Nat, +ps: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +q: U32, h: Did(l, two, ps, bs, ds)) -> Ko.Reads(ds, bs, 3, q):
  match h:
    case Tuple{+d0, Tuple{+h0, Tuple{_, +w}}}:
      back(l, two, d0, ds, bs, 3, q, w, {==}, Qk.program(l, two, ps, bs, d0, q, h0))

def link(+l: Nat, +two: Nat, +ps: Vs(), +i: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +t: Qw.Yes(Re.Told.has(Qw.Stay(), i)), +hi: Gc.Le(1n+U32.to_nat(i), 128n), +hb: S.Vars.has(vs, G.Base(), Ko.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), h: Did(l, two, ps, bs, ds)) -> Ko.Asked(Ko.Link.exp(i), 0, n, vs, bs, ds):
  match h:
    case Tuple{+d0, Tuple{+h0, Tuple{_, +w}}}:
      Ko.link(l, two, i, n, vs, bs, ds, hb, hr, Qk.raw(l, two, i, bs, ds, back(l, two, d0, ds, bs, 0, Rw.Raw(l, two, i), w, by.no(U32.is_eq(Rw.Raw(l, two, i), Ko.Start(l, two)), ne.raw(l, two, i, hl, ro, hi)), V.same.read(bs, d0, 0, Rw.Raw(l, two, i), Qw.same(l, two, ps, bs, d0, i, hl, ro, t, Qw.keeps(l, two, ps, bs, bs, d0, hl, ro, Pl.from.none(Qw.Few(Jk.Start(l, two), two, ps), bs), h0))))))

def ahead(+q: Nat, +two: Nat, +ps: Vs(), +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(2n+q, 64n), +ro: Re.Room(two), +lb: Gc.Le(b, 1n), +hb: S.Vars.has(vs, G.Base(), Ko.Start(1n+q, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +hk: S.Vars.has(vs, G.Bank(), Gr.U(b)), +h: Did(1n+q, two, ps, bs, ds)) -> Ko.Asked(Ko.First.exp(), 0, Gr.U(1n+q), vs, bs, ds):
  +k = Sl.Slice.links(two)
  +z = Sl.Slice.size(two)
  +a = {Nat.mul(1n+q, z) : Nat}
  +sz = {Li.le([b, k], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.k{52n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (lb, Unit{}), {==}) : Gc.Le(1n+Ko.First.at(two, b), z)}
  +f = {Nf.fits.le(Nu.n32(), Ko.First.at(two, b), z, K.le.trans(Ko.First.at(two, b), 1n+Ko.First.at(two, b), z, K.le.succ(Ko.First.at(two, b), Ko.First.at(two, b), K.le.refl(Ko.First.at(two, b))), sz), Td.small.fits(two, Td.small(two, ro))) : Fn.Fits(Ko.First.at(two, b))}
  +lt = {K.le.trans(1n+Ko.First.at(two, b), a, Nat.add(a, Nat.add(k, 87n)), K.le.trans(1n+Ko.First.at(two, b), z, a, sz, Ko.more(q, two)), K.le.add(a, Nat.add(k, 87n))) : Gc.Le(1n+Ko.First.at(two, b), Nat.add(a, Nat.add(k, 87n)))}
  Ko.first(1n+q, two, b, Gr.U(1n+q), vs, bs, ds, hb, hr, hk, under(1n+q, two, ps, bs, ds, Ko.First.at(two, b), hl, ro, f, lt, ne.ahead(q, two, Ko.First.at(two, b), hl, ro, f, K.le.trans(1n+Ko.First.at(two, b), z, a, sz, Ko.more(q, two))), h))

def fixed(+l: Nat, +two: Nat, +ps: Vs(), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, Qt.Rest()), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +h: Did(l, two, ps, bs, ds), k: L.Holds(L.Fixed.code(), Gr.U(l), Me.St{vs, bs})) -> L.Holds(L.Fixed.code(), Gr.U(l), Me.St{ws, ds}):
  +p = {program(l, two, ps, bs, ds, 4, h) : Ko.Reads(ds, bs, 3, 4)}
  Ls.stays(L.Fixed.code(), Gr.U(l), vs, bs, ws, ds, Qt.Rest(), r, r2, j, {==}, {==}, (Unit{}, ((Unit{}, (Unit{}, ((Unit{}, p), Unit{}))), ((Unit{}, turns(l, two, ps, bs, ds, hl, ro, h)), ((Unit{}, p), ((Unit{}, (Unit{}, Unit{})), (Unit{}, Unit{})))))), k)

def words(l: Nat, +two: Nat, +ps: Vs(), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, Qt.Rest()), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hb: S.Vars.has(vs, G.Base(), Ko.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), bk: Ko.Banked(vs), +h: Did(l, two, ps, bs, ds), k: L.Stays(L.Words.code(l), Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Words.code(l), Gr.U(l), Me.St{ws, ds}):
  match l hl hb bk h k:
    case 0n +hl +hb _ +h k:
      Ls.stays(G.Group.slice(L.Words.code(0n)), Gr.U(0n), vs, bs, ws, ds, Qt.Rest(), r, r2, j, {==}, {==},
        ((Ko.quiet(), link(0n, two, ps, 48, 0, vs, bs, ds, hl, ro, {==}, {==}, hb, hr, h)), ((Ko.quiet(), link(0n, two, ps, 49, 0, vs, bs, ds, hl, ro, {==}, {==}, hb, hr, h)), ((Ko.quiet(), link(0n, two, ps, 119, 0, vs, bs, ds, hl, ro, {==}, {==}, hb, hr, h)), ((Unit{}, ((Ko.quiet(), link(0n, two, ps, 100, 0, vs, bs, ds, hl, ro, {==}, {==}, hb, hr, h)), Unit{})), Unit{})))), k)
    case 1n+(+q) +hl +hb Tuple{+b, Tuple{+lb, +hk}} +h k:
      Ls.stays(G.Group.slice(L.Words.code(1n)), Gr.U(1n+q), vs, bs, ws, ds, Qt.Rest(), r, r2, j, {==}, {==}, (Unit{}, (Unit{}, ((Unit{}, ((((Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))), ahead(q, two, ps, b, vs, bs, ds, hl, ro, lb, hb, hr, hk, h)), Unit{}), Unit{})), Unit{}))), k)

def lo(l: Nat, +two: Nat, +ps: Vs(), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, Qt.Rest()), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hb: S.Vars.has(vs, G.Base(), Ko.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), bk: Ko.Banked(vs), +h: Did(l, two, ps, bs, ds), k: L.Stays(L.Lo.code(l), Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Lo.code(l), Gr.U(l), Me.St{ws, ds}):
  match l hl hb bk h k:
    case 0n _ _ _ _ _:
      {==}
    case 1n+(+q) +hl +hb Tuple{+b, Tuple{+lb, +hk}} +h k:
      Ls.stays(G.Group.slice(L.Lo.code(1n)), Gr.U(1n+q), vs, bs, ws, ds, Qt.Rest(), r, r2, j, {==}, {==}, ((((((Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))), ahead(q, two, ps, b, vs, bs, ds, hl, ro, lb, hb, hr, hk, h)), Unit{}), ((Unit{}, Unit{}), Unit{})), Unit{}), Unit{}), k)

# LEMMA
def known(+h: L.Here, +ps: Vs(), +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, Qt.Rest()), +hl: Gc.Le(1n+L.Here.l(h), 64n), +ro: Re.Room(L.Here.two(h)), +hb: S.Vars.has(vs, G.Base(), Ko.Start(L.Here.l(h), L.Here.two(h))), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +bk: Ko.Banked(vs),
  +f: Did(L.Here.l(h), L.Here.two(h), ps, bs, ds), k: L.Known(h, Me.St{vs, bs}), kl: L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{vs, bs})) -> Gc.And(L.Known(h, Me.St{ws, ds}), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{ws, ds})):
  match k:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, g}}}}:
      +l = L.Here.l(h)
      +two = L.Here.two(h)
      ((fixed(l, two, ps, vs, bs, ws, ds, r, r2, j, hl, ro, f, a), (words(l, two, ps, vs, bs, ws, ds, r, r2, j, hl, ro, hb, hr, bk, f, b),
          (T.sets.stay(vs, ws, Qt.Rest(), G.Bank(), N.Other(L.Turn.r(L.Here.t(h))), r, {==}, j, c),
            (T.sets.stay(vs, ws, Qt.Rest(), G.Vars(), Gr.U(M.Turn.w(L.Here.t(h))), r, {==}, j, d), Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Ko.long(vs, ws, Qt.Rest(), j), g))))),
        lo(l, two, ps, vs, bs, ws, ds, r, r2, j, hl, ro, hb, hr, bk, f, kl))
