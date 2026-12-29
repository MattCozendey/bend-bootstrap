import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/nat.bend as Nn
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../spec.bend as D
import ../laws.bend as La
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_last.bend as Ls
import ./solver_check.bend as Ck
import ./solver_checks.bend as Cs
import ./solver_every.bend as E
import ./solver_failed.bend as Fd
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_parts.bend as Pa
import ./solver_rest.bend as R
import ./solver_told.bend as To
import ./store_grow.bend as Gr

# What the last run of a question says
# ====================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# A part with no hole has no choices
# ----------------------------------

def none_if(a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +open: Names(), eb: {Th.Names.has(open, k) == b : Bool}, h: {Bool.not(Bool.and(a, b)) == True{} : Bool}, ih: {V.Choices.of(kept, open) == Nil{} : List<&2, Sl.Choice>}) ->
  {V.Choices.of(D.Defs.keep.if(a, Bk.Def{k, T, v, o}, kept), open) == Nil{} : List<&2, Sl.Choice>}:
  match a b:
    case True{} True{}:
      K.ff({V.Choices.of(Con{Bk.Def{k, T, v, o}, kept}, open) == Nil{} : List<&2, Sl.Choice>}, h)
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(open, k), False{}, eb) : {V.Choices.if(_, k, v, V.Choices.of(kept, open)) == Nil{} : List<&2, Sl.Choice>}
      ih
    case False{} _:
      ih

def shut_if(a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +open: Names(), eb: {Th.Names.has(open, k) == b : Bool}, h: {V.Choices.of(D.Defs.keep.if(a, Bk.Def{k, T, v, o}, kept), open) == Nil{} : List<&2, Sl.Choice>}) ->
  Sp.And<{Bool.not(Bool.and(a, b)) == True{} : Bool}, {V.Choices.of(kept, open) == Nil{} : List<&2, Sl.Choice>}>:
  match a b:
    case True{} True{}:
      K.ff(Sp.And<{False{} == True{} : Bool}, {V.Choices.of(kept, open) == Nil{} : List<&2, Sl.Choice>}>, Equal.cong(List<&2, Sl.Choice>, Bool, z => Bool.not(V.Choices.any(z)), Con{Sl.Choice{k, v}, V.Choices.of(kept, open)}, Nil{},
        (%eb : {V.Choices.if(_, k, v, V.Choices.of(kept, open)) == Nil{} : List<&2, Sl.Choice>}; h)))
    case True{} False{}:
      Sp.And{{==}, (%eb : {V.Choices.if(_, k, v, V.Choices.of(kept, open)) == Nil{} : List<&2, Sl.Choice>}; h)}
    case False{} _:
      Sp.And{{==}, h}

def shut_none(xs: Defs(), +w: Terms(), +r: Names(), +open: Names(), +h: {Cs.Shuts(xs, r, open) == True{} : Bool}) -> {V.Choices.of(D.Defs.keep(D.Defs.fill(xs, open, w), r), open) == Nil{} : List<&2, Sl.Choice>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +a = Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k)))
      none_if(Th.Names.has(r, k), Th.Names.has(open, k), k, T, D.World.body(open, w, k, v), o, D.Defs.keep(D.Defs.fill(rest, open, w), r), open, {==}, K.and.l(a, Cs.Shuts(rest, r, open), h), shut_none(rest, w, r, open, K.and.r(a, Cs.Shuts(rest, r, open), h)))

def none_shut(xs: Defs(), +w: Terms(), +r: Names(), +open: Names(), +h: {V.Choices.of(D.Defs.keep(D.Defs.fill(xs, open, w), r), open) == Nil{} : List<&2, Sl.Choice>}) -> {Cs.Shuts(xs, r, open) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +y = shut_if(Th.Names.has(r, k), Th.Names.has(open, k), k, T, D.World.body(open, w, k, v), o, D.Defs.keep(D.Defs.fill(rest, open, w), r), open, {==}, h)
      K.and.i(Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))), Cs.Shuts(rest, r, open), E.And.l({Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))) == True{} : Bool}, {V.Choices.of(D.Defs.keep(D.Defs.fill(rest, open, w), r), open) == Nil{} : List<&2, Sl.Choice>}, y), none_shut(rest, w, r, open, E.And.r({Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))) == True{} : Bool}, {V.Choices.of(D.Defs.keep(D.Defs.fill(rest, open, w), r), open) == Nil{} : List<&2, Sl.Choice>}, y)))

def no_hole(b: Bool, +c: Names(), +r: Names(), +open: Names(), +k: Name(), +hc: O.In(c, r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, ho: {Th.Names.has(open, k) == True{} : Bool}, e: {Th.Names.has(c, k) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Th.Names.has(open, k), False{}, Equal.sym(Bool, Th.Names.has(open, k), True{}, ho), Cs.apart_no(r, open, k, ap, O.has_in(c, r, k, hc, e))))
    case False{}:
      {==}

# no name of r is a hole
def meet_apart(os: Names(), +c: Names(), +r: Names(), +open: Names(), +hc: O.In(c, r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +ho: O.In(os, open)) -> {Y.Names.meet(os, V.Marks.of(c)) == False{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : {Y.Or.then(_, u => Y.Names.meet(rest, V.Marks.of(c))) == False{} : Bool}
      %Equal.sym(Bool, Th.Names.has(c, k), False{}, no_hole(Th.Names.has(c, k), c, r, open, k, hc, ap, K.and.l(Th.Names.has(open, k), Th.Names.within(rest, open), ho), {==})) : {Y.Or.then(_, u => Y.Names.meet(rest, V.Marks.of(c))) == False{} : Bool}
      meet_apart(rest, c, r, open, hc, ap, K.and.r(Th.Names.has(open, k), Th.Names.within(rest, open), ho))

# Marks
# -----

def in_marks(ks: Names(), +c: Names(), +h: {Y.Names.in(ks, V.Marks.of(c)) == True{} : Bool}) -> O.In(ks, c):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(c, k), Th.Names.within(rest, c), (%Ck.marks(c, k) : {_ == True{} : Bool}; Ck.and_then_l(Y.Marks.has(k, V.Marks.of(c)), u => Y.Names.in(rest, V.Marks.of(c)), h)), in_marks(rest, c, Ck.and_then_r(Y.Marks.has(k, V.Marks.of(c)), u => Y.Names.in(rest, V.Marks.of(c)), h)))

def marks_in(ks: Names(), +c: Names(), +h: O.In(ks, c)) -> {Y.Names.in(ks, V.Marks.of(c)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Ck.and_then_i(Y.Marks.has(k, V.Marks.of(c)), u => Y.Names.in(rest, V.Marks.of(c)), (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : {_ == True{} : Bool}; K.and.l(Th.Names.has(c, k), Th.Names.within(rest, c), h)), marks_in(rest, c, K.and.r(Th.Names.has(c, k), Th.Names.within(rest, c), h)))

# The letters that the core gives
# -------------------------------

def Len(ds: Defs()) -> Nat:
  List.length(&2, Bk.Def, ds)

def at_lt(bs: List<&2, Word(8n)>, j: Nat, -b: Word(8n), h: {La.Bytes.at(bs, j) == Some{b} : Maybe<&2, Word(8n)>}) -> Le(1n+j, List.length(&2, Word(8n), bs)):
  match bs j:
    case Nil{} _:
      K.none.some(Word(8n), Le(1n+j, 0n), b, h)
    case Con{_, rest} 0n:
      K.le.of_zero(List.length(&2, Word(8n), rest))
    case Con{_, rest} 1n+p:
      at_lt(rest, p, b, h)

# an index that has a letter is a U32
def letter_fits(+n: Sl.Sizes, +ds: Defs(), +j: Nat, -b: Word(8n), h: {La.Bytes.at(V.Core.letters(n, ds), j) == Some{b} : Maybe<&2, Word(8n)>}) -> {Nu.fits(32n, j) == True{} : Bool}:
  +m = U32.to_nat(V.Defs.count(ds))
  Nu.fits.le(32n, j, m, K.le.trans(j, 1n+j, m, K.le.succ(j, j, K.le.refl(j)), (%To.letters_len(n, ds) : Le(1n+j, _); at_lt(V.Core.letters(n, ds), j, b, h))), Gr.nat_ok(V.Defs.count(ds)))

# each def has a letter, when the run is sure
def sure_long(ds: Defs(), bs: List<&2, Word(8n)>, +from: Nat, +why: List<&2, V.Why>, +sure: Bool, h: {Le.Sure(V.Heard.of(ds, bs, from, why, sure)) == True{} : Bool}) -> Le(Len(ds), List.length(&2, Word(8n), bs)):
  match ds bs:
    case Nil{} bs:
      K.le.of_zero(List.length(&2, Word(8n), bs))
    case Con{+d, +rest} Nil{}:
      K.ff(Le(1n+Len(rest), 0n), h)
    case Con{+d, +rest} Con{+b, +more}:
      sure_long(rest, more, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), La.Def.name(d), from, b, why), Bool.and(sure, V.Index.fits(from)), h)

def sure_fits(+n: Sl.Sizes, +ds: Defs(), h: {Le.Sure(V.Core.heard(n, ds)) == True{} : Bool}) -> {Nu.fits(32n, Len(ds)) == True{} : Bool}:
  Nu.fits.le(32n, Len(ds), U32.to_nat(V.Defs.count(ds)), (%To.letters_len(n, ds) : Le(Len(ds), _); sure_long(ds, V.Core.letters(n, ds), 0n, Nil{}, True{}, h)), Gr.nat_ok(V.Defs.count(ds)))

# The core does not say of each def of a book that is too large that it is right
# -------------------------------------------------------------------------------

def none_at(bs: List<&2, Word(8n)>, j: Nat, h: Le(List.length(&2, Word(8n), bs), j)) -> {La.Bytes.at(bs, j) == None{} : Maybe<&2, Word(8n)>}:
  match bs j:
    case Nil{} _:
      {==}
    case Con{+b, +rest} 0n:
      K.ff({La.Bytes.at(Con{b, rest}, 0n) == None{} : Maybe<&2, Word(8n)>}, h)
    case Con{_, rest} 1n+p:
      none_at(rest, p, h)

def less(a: Nat, m: Nat, h: Le(a, 1n+m), e: {Nat.is_eq(a, 1n+m) == False{} : Bool}) -> Le(a, m):
  match a m:
    case 0n m:
      K.le.of_zero(m)
    case 1n+0n 0n:
      K.ft(Le(1n, 0n), e)
    case 1n+(1n+_) 0n:
      h
    case 1n+a 1n+m:
      less(a, m, h, e)

def le_or(b: Bool, +a: Nat, +m: Nat, +e: {Nat.is_eq(a, 1n+m) == b : Bool}, h: Le(a, 1n+m), no: {Nu.fits(32n, 1n+m) == False{} : Bool}, ha: {Nu.fits(32n, a) == True{} : Bool}) -> Le(a, m):
  match b:
    case True{}:
      K.ft(Le(a, m), Equal.trans(Bool, True{}, Nu.fits(32n, a), False{}, Equal.sym(Bool, Nu.fits(32n, a), True{}, ha), (%Equal.sym(Nat, a, 1n+m, K.eq.nat(a, 1n+m, e)) : {Nu.fits(32n, _) == False{} : Bool}; no)))
    case False{}:
      less(a, m, h, e)

def last_none(+n: Sl.Sizes, +ds: Defs(), +m: Nat, +el: {Len(ds) == 1n+m : Nat}, +no: {Nu.fits(32n, 1n+m) == False{} : Bool}) -> {Sl.Letter(n, ds, m) == None{} : Maybe<&2, Word(8n)>}:
  +c = U32.from_nat(Len(ds))
  %Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(Cs.Reply(n, ds, c), Nat.add(12n, m)), La.Bytes.at(V.Bytes.drop(12n, Cs.Reply(n, ds, c)), m), Ck.at_drop(12n, Cs.Reply(n, ds, c), m)) : {_ == None{} : Maybe<&2, Word(8n)>}
  none_at(V.Bytes.drop(12n, Cs.Reply(n, ds, c)), m,
    (%Equal.sym(Nat, List.length(&2, Word(8n), V.Bytes.drop(12n, Cs.Reply(n, ds, c))), U32.to_nat(c), Le.ask_letters(Sl.Commands.whole(n, ds), c)) : Le(_, m);
     le_or(Nat.is_eq(U32.to_nat(c), 1n+m), U32.to_nat(c), m, {==}, (%el : Le(U32.to_nat(c), _); Nn.bits.le(Len(ds))), no, Gr.nat_ok(c))))

def name_there(ds: Defs(), m: Nat, +r: Names(), h: Le(1n+m, Len(ds)), +hr: O.In(Sl.Defs.names(ds), r)) -> {Sl.Name.among(Sl.Name.at(ds, m), r) == True{} : Bool}:
  match ds m:
    case Nil{} _:
      K.ff({Sl.Name.among(Sl.Name.at(Nil{}, m), r) == True{} : Bool}, h)
    case Con{Bk.Def{+k, _, _, _}, rest} 0n:
      K.and.l(Th.Names.has(r, k), Th.Names.within(Sl.Defs.names(rest), r), hr)
    case Con{Bk.Def{+k, _, _, _}, +rest} 1n+p:
      name_there(rest, p, r, h, K.and.r(Th.Names.has(r, k), Th.Names.within(Sl.Defs.names(rest), r), hr))

def huge_at(-G: Type, m: Nat, +n: Sl.Sizes, +ds: Defs(), +r: Names(), +el: {Len(ds) == m : Nat}, +no: {Nu.fits(32n, m) == False{} : Bool}, +hr: O.In(Sl.Defs.names(ds), r), l: Sl.Letters(True{}, n, ds, r, m)) -> G:
  match m l:
    case 0n _:
      K.ft(G, no)
    case 1n++p Tuple{h, _}:
      K.ff(G, (%Equal.trans(Bool, True{}, Sl.Letter.when(Sl.Name.among(Sl.Name.at(ds, p), r), Sl.Letter(n, ds, p), True{}), False{}, Equal.sym(Bool, Sl.Letter.when(Sl.Name.among(Sl.Name.at(ds, p), r), Sl.Letter(n, ds, p), True{}), True{}, h),
        (%Equal.sym(Bool, Sl.Name.among(Sl.Name.at(ds, p), r), True{}, name_there(ds, p, r, (%Equal.sym(Nat, Len(ds), 1n+p, el) : Le(1n+p, _); K.le.refl(1n+p)), hr)) : {Sl.Letter.when(_, Sl.Letter(n, ds, p), True{}) == False{} : Bool};
         %Equal.sym(Maybe<&2, Word(8n)>, Sl.Letter(n, ds, p), None{}, last_none(n, ds, p, el, no)) : {Sl.Letter.when(True{}, _, True{}) == False{} : Bool}; {==})) : {_ == True{} : Bool}; {==}))

# The parts of a question that rests on no hole
# ---------------------------------------------

def no_meet(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}) -> {V.Part.meets(V.Names.part(ks, x), open) == False{} : Bool}:
  %Equal.sym(V.Part, V.Names.part(ks, x), V.Part.of(Pt.C(x, ks)), Pt.part_is(x, D.Defs.fill(book, open, w), sf, ks)) : {V.Part.meets(_, open) == False{} : Bool}
  meet_apart(open, Pt.C(x, ks), r, open, hr, ap, O.in_self(open))

type Clean<-book: Defs(), -open: Names(), -w: Terms(), -x: Sh.Shelf, -ks: Names(), -asked: Names()> is Data:
  Clean{
    ec: {H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked)) == Nil{} : List<&2, Sl.Choice>}, sh: {Cs.Shuts(book, Pt.C(x, asked), open) == True{} : Bool},
    inn: O.In(ks, Pt.C(x, asked))}

def held_in(+ds: Defs(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, ds>, +ks: Names(), +asked: Names(), h: {Y.Names.in(ks, V.Part.s(V.Names.part(asked, x))) == True{} : Bool}) -> O.In(ks, Pt.C(x, asked)):
  in_marks(ks, Pt.C(x, asked), (%Pt.part_is(x, ds, sf, asked) : {Y.Names.in(ks, V.Part.s(_)) == True{} : Bool}; h))

def own_clean(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, x)) -> Clean<book, open, w, x, ks, ks>:
  +sh = Cs.shuts_less(book, Pt.C(x, ks), r, open, hr, ap)
  Clean{shut_none(book, w, Pt.C(x, ks), open, sh), sh, held_in(D.Defs.fill(book, open, w), x, sf, ks, ks, hk)}

def any_none(cs: List<&2, Sl.Choice>, h: {V.Choices.any(cs) == False{} : Bool}) -> {cs == Nil{} : List<&2, Sl.Choice>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.ft({Con{c, rest} == Nil{} : List<&2, Sl.Choice>}, h)

def clean_of(any: Bool, meets: Bool, +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +ks: Names(), +asked: Names(), ea: {V.Choices.any(H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked))) == any : Bool}, hm: {meets == False{} : Bool}, h: {Bool.or(Bool.not(any), meets) == True{} : Bool}, inn: O.In(ks, Pt.C(x, asked))) ->
  Clean<book, open, w, x, ks, asked>:
  match any meets:
    case True{} True{}:
      K.ft(Clean<book, open, w, x, ks, asked>, hm)
    case True{} False{}:
      K.ff(Clean<book, open, w, x, ks, asked>, h)
    case False{} _:
      +ec = any_none(H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked)), ea)
      Clean{ec, none_shut(book, w, Pt.C(x, asked), open, ec), inn}

# each run that serves the question has a part with no hole, and with its names
def made_clean(same: Bool, +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, x), +asked: Names(), +fit: Bool,
  es: {V.Names.same(asked, ks) == same : Bool}, h: {Bool.or(same, Bool.and(fit, Bool.and(Y.Names.in(ks, V.Part.s(V.Names.part(asked, x))), Bool.or(Bool.not(V.Choices.any(H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked)))), V.Part.meets(V.Names.part(ks, x), open))))) == True{} : Bool}) ->
  Clean<book, open, w, x, ks, asked>:
  match same:
    case True{}:
      %Equal.sym(Names(), asked, ks, Go.names_eq(asked, ks, es)) : Clean<book, open, w, x, ks, _>
      own_clean(book, open, w, x, sf, ks, r, hr, ap, hk)
    case False{}:
      +any = V.Choices.any(H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked)))
      +m = V.Part.meets(V.Names.part(ks, x), open)
      +inside = Y.Names.in(ks, V.Part.s(V.Names.part(asked, x)))
      +t = K.and.r(fit, Bool.and(inside, Bool.or(Bool.not(any), m)), h)
      clean_of(any, m, book, open, w, x, ks, asked, {==}, no_meet(book, open, w, x, sf, ks, r, hr, ap), K.and.r(inside, Bool.or(Bool.not(any), m), t), held_in(D.Defs.fill(book, open, w), x, sf, ks, asked, K.and.l(inside, Bool.or(Bool.not(any), m), t)))

# What the run heard
# ------------------

def keep_nil(ds: Defs()) -> {D.Defs.keep(ds, Nil{}) == Nil{} : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, rest}:
      keep_nil(rest)

def none_old(c: Names(), +p: V.Part, +old: V.Part, +step: Nat, +x: Sh.Shelf, +ds: Defs(), +ns: Names(), e: {D.Defs.keep(ds, c) == V.Part.book(p, x) : Defs()}) ->
  {V.Job.heard.if(Y.Names.in(c, Nm.Trie.empty{}), p, V.Part{Nil{}, Nm.Trie.empty{}}, step, x) == V.Core.heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x)) : V.Heard}:
  match c:
    case Nil{}:
      %e : {V.Heard{Nil{}, True{}} == V.Core.heard(V.Sizes.of(step, _), _) : V.Heard}
      %Equal.sym(Defs(), D.Defs.keep(ds, Nil{}), Nil{}, keep_nil(ds)) : {V.Heard{Nil{}, True{}} == V.Core.heard(V.Sizes.of(step, _), _) : V.Heard}
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, Nm.Trie.empty{}), False{}, Ck.marks_empty(k)) : {V.Job.heard.if(Y.And.then(_, u => Y.Names.in(rest, Nm.Trie.empty{})), p, V.Part{Nil{}, Nm.Trie.empty{}}, step, x) == V.Core.heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x)) : V.Heard}
      {==}

# The last run, written out
# -------------------------

# the defs that the run gave to the core
def Ran(book: Defs(), open: Names(), w: Terms(), x: Sh.Shelf, asked: Names()) -> Defs():
  D.Defs.keep(D.Defs.fill(book, open, w), Pt.C(x, asked))

# the defs have indexes that a command can name, or they are all of the question
type Room<-ds: Defs(), -r: Names()> is Data:
  Room.fits{hf: {Nu.fits(32n, Len(ds)) == True{} : Bool}}
  Room.own{hn: O.In(Sl.Defs.names(ds), r)}

type Size<-step: Nat, -ds: Defs(), -why: List<&2, V.Why>, -c: V.Part> is Data:
  Size.large{le: Le(2n, step)}
  Size.whole{hf: {Nu.fits(32n, Len(ds)) == True{} : Bool}, en: {V.Whys.gave_up(why, V.Part.s(c)) == False{} : Bool}}

def Job.choices(j: V.Job) -> List<&2, Sl.Choice>:
  match j:
    case V.Job{_, _, _, _, choices, _}:
      choices

type Facts<-book: Defs(), -open: Names(), -w: Terms(), -x: Sh.Shelf, -ks: Names(), -r: Names(), -f: V.Failed> is Data:
  Facts{
    asked: Names(), step: Nat, cl: Clean<book, open, w, x, ks, asked>, room: Room<Ran(book, open, w, x, asked), r>,
    eh: {V.Core.heard(V.Sizes.of(step, Ran(book, open, w, x, asked)), Ran(book, open, w, x, asked)) == V.Heard{Ls.Failed.why(f), Ls.Failed.sure(f)} : V.Heard},
    wk: H.Whys(Ran(book, open, w, x, asked), Ls.Failed.why(f)), size: Size<step, Ran(book, open, w, x, asked), Ls.Failed.why(f), V.Names.part(ks, x)>,
    inn: {Y.Names.in(ks, V.Part.s(V.Job.p(V.Failed.j(f)))) == True{} : Bool}, ec: {Job.choices(V.Failed.j(f)) == Nil{} : List<&2, Sl.Choice>}}

def index_back(+n: Nat, h: {V.Index.fits(n) == True{} : Bool}) -> {Nu.fits(32n, n) == True{} : Bool}:
  %Equal.sym(Nat, n, U32.to_nat(U32.from_nat(n)), K.eq.nat(n, U32.to_nat(U32.from_nat(n)), (%Le.add_none(U32.from_nat(n)) : {Nat.is_eq(n, U32.to_nat(_)) == True{} : Bool}; h))) : {Nu.fits(32n, _) == True{} : Bool}
  Gr.nat_ok(U32.from_nat(n))

def old_nil(old: V.Part, m: Sp.Part.Marked(old), h: {V.Part.is_empty(old) == True{} : Bool}) -> {old == V.Part{Nil{}, Nm.Trie.empty{}} : V.Part}:
  match old:
    case V.Part{Nil{}, s}:
      Equal.cong(Nm.Trie<Bool>, V.Part, y => V.Part{Nil{}, y}, s, Nm.Trie.empty{}, m)
    case V.Part{Con{+k, +rest}, +s}:
      K.ff({V.Part{Con{k, rest}, s} == V.Part{Nil{}, Nm.Trie.empty{}} : V.Part}, h)

def later_empty(step: Nat, -b: Bool, h: {Bool.or(Nat.is_eq(step, 0n), b) == True{} : Bool}, le: Le(2n, step)) -> {b == True{} : Bool}:
  match step:
    case 0n:
      K.ff({b == True{} : Bool}, le)
    case 1n+_:
      h

def ks_same(p: V.Part) -> {Sp.Part.ks(p) == V.Part.ks(p) : Names()}:
  match p:
    case V.Part{_, _}:
      {==}

# a run that asks for all of its defs
def made_heard(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +asked: Names(), +step: Nat) ->
  {V.Job.heard(Fd.Made(D.Instance{book, open}, w, x, asked, V.Part{Nil{}, Nm.Trie.empty{}}, step), x) == V.Core.heard(V.Sizes.of(step, Ran(book, open, w, x, asked)), Ran(book, open, w, x, asked)) : V.Heard}:
  +ds = D.Defs.fill(book, open, w)
  +p = Pt.P(x, asked)
  %Pt.book_is(x, ds, sf, asked) : {V.Job.heard(Fd.Made(D.Instance{book, open}, w, x, asked, V.Part{Nil{}, Nm.Trie.empty{}}, step), x) == V.Core.heard(V.Sizes.of(step, _), _) : V.Heard}
  none_old(V.Part.ks(p), p, V.Part{Nil{}, Nm.Trie.empty{}}, step, x, ds, Nil{},
    (%ks_same(p) : {D.Defs.keep(ds, _) == V.Part.book(p, x) : Defs()}; Equal.sym(Defs(), V.Part.book(p, x), D.Defs.keep(ds, Pt.C(x, asked)), Pt.book_is(x, ds, sf, asked))))

def fit_len(+ds: Defs(), +open: Names(), h: {Bool.and(V.Index.fits(Len(ds)), Sl.Choices.fit(V.Choices.of(ds, open), open, Sl.Defs.names(ds))) == True{} : Bool}) -> {Nu.fits(32n, Len(ds)) == True{} : Bool}:
  index_back(Len(ds), K.and.l(V.Index.fits(Len(ds)), Sl.Choices.fit(V.Choices.of(ds, open), open, Sl.Defs.names(ds)), h))

def room_of(same: Bool, +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +asked: Names(), -rest: Bool, es: {V.Names.same(asked, ks) == same : Bool},
  h: {Bool.or(same, Bool.and(Fd.Fit(D.Instance{book, open}, Ran(book, open, w, x, asked)), rest)) == True{} : Bool}) -> Room<Ran(book, open, w, x, asked), r>:
  match same:
    case True{}:
      %Equal.sym(Names(), asked, ks, Go.names_eq(asked, ks, es)) : Room<Ran(book, open, w, x, _), r>
      Room.own{R.in_trans(Sl.Defs.names(Ran(book, open, w, x, ks)), Pt.C(x, ks), r, Pt.keep_names(D.Defs.fill(book, open, w), Pt.C(x, ks)), hr)}
    case False{}:
      Room.fits{fit_len(Ran(book, open, w, x, asked), open, K.and.l(Fd.Fit(D.Instance{book, open}, Ran(book, open, w, x, asked)), rest, h))}

def whole_len(sure: Bool, +n: Sl.Sizes, +ds: Defs(), +open: Names(), -why: List<&2, V.Why>, eh: {V.Core.heard(n, ds) == V.Heard{why, sure} : V.Heard}, h: {Bool.or(sure, Bool.and(V.Index.fits(Len(ds)), Sl.Choices.fit(V.Choices.of(ds, open), open, Sl.Defs.names(ds)))) == True{} : Bool}) -> {Nu.fits(32n, Len(ds)) == True{} : Bool}:
  match sure:
    case True{}:
      sure_fits(n, ds, Equal.cong(V.Heard, Bool, y => Le.Sure(y), V.Core.heard(n, ds), V.Heard{why, True{}}, eh))
    case False{}:
      fit_len(ds, open, h)

def last_empty(f: V.Failed, -c: V.Part, k: Ls.Ends<f, c>, ho: {Bool.or(Nat.is_eq(V.Failed.step(f), 0n), V.Part.is_empty(V.Job.old(V.Failed.j(f)))) == True{} : Bool}) -> {V.Part.is_empty(V.Job.old(V.Failed.j(f))) == True{} : Bool}:
  match f k:
    case V.Failed{V.Job{_, _, +old, +step, _, _}, _, _} Ls.Ends.large{le}:
      later_empty(step, V.Part.is_empty(old), ho, le)
    case V.Failed{V.Job{_, _, +old, +step, _, _}, _, _} Ls.Ends.whole{eo, _, _, _}:
      eo

def size_of(+step: Nat, +ds: Defs(), +open: Names(), +asked: Names(), +p: V.Part, +old: V.Part, +choices: List<&2, Sl.Choice>, +why: List<&2, V.Why>, +sure: Bool, +c: V.Part, eh: {V.Core.heard(V.Sizes.of(step, ds), ds) == V.Heard{why, sure} : V.Heard},
  k: Ls.Ends<V.Failed{V.Job{asked, p, old, step, choices, Bool.and(V.Index.fits(Len(ds)), Sl.Choices.fit(V.Choices.of(ds, open), open, Sl.Defs.names(ds)))}, why, sure}, c>) -> Size<step, ds, why, c>:
  match k:
    case Ls.Ends.large{le}:
      Size.large{le}
    case Ls.Ends.whole{_, es, en, _}:
      Size.whole{whole_len(sure, V.Sizes.of(step, ds), ds, open, why, eh, es), en}

def clean_none(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +ks: Names(), +asked: Names(), cl: Clean<book, open, w, x, ks, asked>) -> {H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked)) == Nil{} : List<&2, Sl.Choice>}:
  match cl:
    case Clean{ec, _, _}:
      ec

# the run is the one that is made for its names
def made_facts(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, x),
  +asked: Names(), +old: V.Part, +step: Nat, +why: List<&2, V.Why>, +sure: Bool, +hs: {V.Job.serves(Fd.Made(D.Instance{book, open}, w, x, asked, old, step), ks, V.Names.part(ks, x), open) == True{} : Bool},
  k: Ls.Ends<V.Failed{Fd.Made(D.Instance{book, open}, w, x, asked, old, step), why, sure}, V.Names.part(ks, x)>, eo: {old == V.Part{Nil{}, Nm.Trie.empty{}} : V.Part},
  +eh: {V.Job.heard(Fd.Made(D.Instance{book, open}, w, x, asked, old, step), x) == V.Heard{why, sure} : V.Heard}) -> Facts<book, open, w, x, ks, r, V.Failed{Fd.Made(D.Instance{book, open}, w, x, asked, old, step), why, sure}>:
  +i = {D.Instance{book, open} : D.Instance}
  +ds = Ran(book, open, w, x, asked)
  +c = V.Names.part(ks, x)
  +inside = Y.Names.in(ks, V.Part.s(V.Names.part(asked, x)))
  +any = Bool.or(Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked)))), V.Part.meets(c, open))
  +cl = made_clean(V.Names.same(asked, ks), book, open, w, x, sf, ks, r, hr, ap, hk, asked, Fd.Fit(i, ds), {==}, hs)
  +e2 = Equal.trans(V.Heard, V.Core.heard(V.Sizes.of(step, ds), ds), V.Job.heard(Fd.Made(i, w, x, asked, old, step), x), V.Heard{why, sure},
    (%Equal.sym(V.Part, old, V.Part{Nil{}, Nm.Trie.empty{}}, eo) : {V.Core.heard(V.Sizes.of(step, ds), ds) == V.Job.heard(Fd.Made(i, w, x, asked, _, step), x) : V.Heard};
     Equal.sym(V.Heard, V.Job.heard(Fd.Made(i, w, x, asked, V.Part{Nil{}, Nm.Trie.empty{}}, step), x), V.Core.heard(V.Sizes.of(step, ds), ds), made_heard(book, open, w, x, sf, asked, step))), eh)
  Facts{asked, step, cl, room_of(V.Names.same(asked, ks), book, open, w, x, ks, r, hr, asked, Bool.and(inside, any), {==}, hs), e2,
    Fd.whys_of(i, w, x, sf, asked, old, step, why, sure, eh), size_of(step, ds, open, asked, Pt.P(x, asked), old, H.Chosen(i, w, Pt.C(x, asked)), why, sure, c, e2, k),
    Go.job_holds(Fd.Made(i, w, x, asked, old, step), x, ks, c, open, {==}, hs, hk), clean_none(book, open, w, x, ks, asked, cl)}

# A run of the core that stays is never the last one
def kept_step(step: Nat, -A: Data, +asked: Names(), +p: V.Part, +old: V.Part, +choices: List<&2, Sl.Choice>, +fit: Bool, hs: {V.Job.stays(V.Job{asked, p, old, step, choices, fit}) == True{} : Bool}, le: Go.Le(2n, step)) -> A:
  match step:
    case 0n:
      K.ff(A, le)
    case 1n+m:
      K.ff(A, hs)

def kept_last(-A: Data, +asked: Names(), +p: V.Part, +old: V.Part, +step: Nat, +choices: List<&2, Sl.Choice>, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, -c: V.Part,
  hs: {V.Job.stays(V.Job{asked, p, old, step, choices, fit}) == True{} : Bool}, k: Ls.Ends<V.Failed{V.Job{asked, p, old, step, choices, fit}, why, sure}, c>) -> A:
  match k:
    case Ls.Ends.large{le}:
      kept_step(step, A, asked, p, old, choices, fit, hs, le)
    case Ls.Ends.whole{_, _, _, ns}:
      K.ff(A, (%ns : {_ == True{} : Bool}; hs))

def last_facts(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, x),
  f: V.Failed, hs: {V.Job.serves(V.Failed.j(f), ks, V.Names.part(ks, x), open) == True{} : Bool}, +k: Ls.Ends<f, V.Names.part(ks, x)>, ok: Sp.Failed.Ok(D.Instance{book, open}, w, x, f)) -> Facts<book, open, w, x, ks, r, f>:
  match f ok:
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure} Sp.And{_, Sp.Heard.kept{_, _, hs, _, _, _, _}}:
      kept_last(Facts<book, open, w, x, ks, r, V.Failed{V.Job{asked, p, old, step, choices, fit}, why, sure}>, asked, p, old, step, choices, fit, why, sure, V.Names.part(ks, x), hs, k)
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure} Sp.And{Sp.And{+ej, Sp.And{Sp.And{mk, ho}, _}}, Sp.Heard.fresh{eh}}:
      +i = {D.Instance{book, open} : D.Instance}
      +c = V.Names.part(ks, x)
      +j = {V.Job{asked, p, old, step, choices, fit} : V.Job}
      +m = Fd.Made(i, w, x, asked, old, step)
      +e = Equal.trans(V.Job, j, Sp.Job.over(asked, old, step, i, x), m, ej, Fd.job_is(i, w, x, sf, asked, old, step))
      %Equal.sym(V.Job, j, m, e) : Facts<book, open, w, x, ks, r, V.Failed{_, why, sure}>
      made_facts(book, open, w, x, sf, ks, r, hr, ap, hk, asked, old, step, why, sure, (%e : {V.Job.serves(_, ks, c, open) == True{} : Bool}; hs), (%e : Ls.Ends<V.Failed{_, why, sure}, c>; k),
        old_nil(old, mk, last_empty(V.Failed{j, why, sure}, c, k, ho)), (%e : {V.Job.heard(_, x) == V.Heard{why, sure} : V.Heard}; eh))
