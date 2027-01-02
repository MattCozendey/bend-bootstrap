import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/nat.bend as Nn
import ../../../Compiler/Names/impl.bend as Nm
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
import ./solver_rest.bend as R
import ./solver_told.bend as To
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/double.bend as Do
import ./solver_index.bend as Ssolver
import ./solver_grow.bend as Ssolver2
import ./solver_stay.bend as Ssolver3
import ./terms.bend as Te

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
  K.Yes(Nat.is_le(a, b))

def shut_if(a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +open: Names(), eb: {Th.Names.has(open, k) == b : Bool}, h: {V.Choices.of(D.Defs.keep.if(a, Bk.Def{k, T, v, o}, kept), open) == Nil{} : List<&2, Sl.Choice>}) ->
  Sp.And<K.Yes(Bool.not(Bool.and(a, b))), {V.Choices.of(kept, open) == Nil{} : List<&2, Sl.Choice>}>:
  match a b:
    case True{} True{}:
      -t1 = V.Choices.of(kept, open)
      K.ff(Sp.And<{False{} == a : Bool}, {t1 == Nil{} : List<&2, Sl.Choice>}>, Equal.cong(List<&2, Sl.Choice>, Bool, z => Bool.not(V.Choices.any(z)), Con{Sl.Choice{k, v}, t1}, Nil{},
        (%eb : {V.Choices.if(_, k, v, t1) == Nil{} : List<&2, Sl.Choice>}; h)))
    case True{} False{}:
      Sp.And{{==}, (%eb : {V.Choices.if(_, k, v, V.Choices.of(kept, open)) == Nil{} : List<&2, Sl.Choice>}; h)}
    case False{} _:
      Sp.And{{==}, h}

def shut_none(xs: Defs(), +w: Terms(), +r: Names(), +open: Names(), +h: K.Yes(Cs.Shuts(xs, r, open))) -> {V.Choices.of(Te.keep.fill2(xs, open, w, r), open) == Nil{} : List<&2, Sl.Choice>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      -t2 = Te.keep.fill2(rest, open, w, r)
      +a = Bool.not(Te.and.has(r, k, open))
      +t1 = shut_none(rest, w, r, open, K.and.r(a, Cs.Shuts(rest, r, open), h))
      {\{True: \{True: eb2 => h2 => K.ff({V.Choices.of(Con{Te.Def.body(k, T, open, w, v, o), t2}, open) == Nil{} : List<&2, Sl.Choice>}, h2); \{False: eb2 => h2 => (%Equal.sym(Bool, Th.Names.has(open, k), False{}, eb2) : {V.Choices.if(_, k, D.World.body(open, w, k, v), V.Choices.of(t2, open)) == Nil{} : List<&2, Sl.Choice>}; t1); \{}}}; \{False: _ => eb2 => h2 => t1; \{}}} : @a2: Bool -> @b2: Bool -> @eb2: {Th.Names.has(open, k) == b2 : Bool} -> @h2: K.Yes(Bool.not(Bool.and(a2, b2))) -> {V.Choices.of(D.Defs.keep.if(a2, Te.Def.body(k, T, open, w, v, o), t2), open) == Nil{} : List<&2, Sl.Choice>}}(Th.Names.has(r, k), Th.Names.has(open, k), {==}, K.and.l(a, Cs.Shuts(rest, r, open), h))

def none_shut(xs: Defs(), +w: Terms(), +r: Names(), +open: Names(), +h: {V.Choices.of(Te.keep.fill2(xs, open, w, r), open) == Nil{} : List<&2, Sl.Choice>}) -> K.Yes(Cs.Shuts(xs, r, open)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t2 = Te.keep.fill2(rest, open, w, r)
      -t1 = Bool.not(Te.and.has(r, k, open))
      +y = shut_if(Th.Names.has(r, k), Th.Names.has(open, k), k, T, D.World.body(open, w, k, v), o, t2, open, {==}, h)
      K.and.i(t1, Cs.Shuts(rest, r, open), E.And.l(K.Yes(t1), {V.Choices.of(t2, open) == Nil{} : List<&2, Sl.Choice>}, y), none_shut(rest, w, r, open, E.And.r(K.Yes(t1), {V.Choices.of(t2, open) == Nil{} : List<&2, Sl.Choice>}, y)))

# no name of r is a hole
def meet_apart(os: Names(), +c: Names(), +r: Names(), +open: Names(), +hc: O.In(c, r), +ap: K.Yes(Sl.Names.apart(r, open)), +ho: O.In(os, open)) -> K.No(Y.Names.meet(os, V.Marks.of(c))):
  match os:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : K.No(Bool.or(_, Y.Names.meet(rest, V.Marks.of(c))))
      %Equal.sym(Bool, Th.Names.has(c, k), False{}, By.bool.of(Th.Names.has(c, k), b => K.No(b), e => K.ft(K.No(True{}), (%K.and.l(Th.Names.has(open, k), Th.Names.within(rest, open), ho) : {_ == False{} : Bool}; Cs.apart_no(r, open, k, ap, O.has_in(c, r, k, hc, e)))), e => {==})) : K.No(Bool.or(_, Y.Names.meet(rest, V.Marks.of(c))))
      meet_apart(rest, c, r, open, hc, ap, K.and.r(Th.Names.has(open, k), Th.Names.within(rest, open), ho))

# Marks
# -----

def marks_in(ks: Names(), +c: Names(), +h: O.In(ks, c)) -> K.Yes(Y.Names.in(ks, V.Marks.of(c))):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Y.Marks.has(k, V.Marks.of(c)), Y.Names.in(rest, V.Marks.of(c)), (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : K.Yes(_); K.and.l(Th.Names.has(c, k), Th.Names.within(rest, c), h)), marks_in(rest, c, K.and.r(Th.Names.has(c, k), Th.Names.within(rest, c), h)))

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

# each def has a letter, when the run is sure
def sure_long(ds: Defs(), bs: List<&2, Word(8n)>, +from: Nat, +why: List<&2, V.Why>, +sure: Bool, h: K.Yes(Le.Sure(V.Heard.of(ds, bs, from, why, sure)))) -> Le(Len(ds), List.length(&2, Word(8n), bs)):
  match ds bs:
    case Nil{} bs:
      K.le.of_zero(List.length(&2, Word(8n), bs))
    case Con{_, +rest} Nil{}:
      K.ff(Le(1n+Len(rest), 0n), h)
    case Con{+d, +rest} Con{+b, +more}:
      sure_long(rest, more, 1n+from, V.Why.put(Te.and.is_one(from, b), La.Def.name(d), from, b, why), Bool.and(sure, V.Index.fits(from)), h)

# The core does not say of each def of a book that is too large that it is right
# -------------------------------------------------------------------------------

def none_at(bs: List<&2, Word(8n)>, j: Nat, h: Le(List.length(&2, Word(8n), bs), j)) -> {La.Bytes.at(bs, j) == None{} : Maybe<&2, Word(8n)>}:
  match bs j:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      K.ff({La.Bytes.at(bs, 0n) == None{} : Maybe<&2, Word(8n)>}, h)
    case Con{_, rest} 1n+p:
      none_at(rest, p, h)

def less(a: Nat, m: Nat, h: Le(a, 1n+m), e: K.No(Nat.is_eq(a, 1n+m))) -> Le(a, m):
  match a m:
    case 0n m:
      K.le.of_zero(m)
    case 1n+0n 0n:
      K.ft(Le(1n, 0n), e)
    case 1n+(1n+_) 0n:
      h
    case 1n+a 1n+m:
      less(a, m, h, e)

def name_there(ds: Defs(), m: Nat, +r: Names(), h: Le(1n+m, Len(ds)), +hr: O.In(Sl.Defs.names(ds), r)) -> K.Yes(Sl.Name.among(Sl.Name.at(ds, m), r)):
  match ds m:
    case Nil{} _:
      K.ff(K.Yes(Sl.Name.among(Sl.Name.at(ds, m), r)), h)
    case Con{Bk.Def{+k, _, _, _}, rest} 0n:
      K.and.l(Th.Names.has(r, k), Te.within.names(rest, r), hr)
    case Con{Bk.Def{+k, _, _, _}, +rest} 1n+p:
      name_there(rest, p, r, h, K.and.r(Th.Names.has(r, k), Te.within.names(rest, r), hr))

def huge_at(-G: Type, m: Nat, +n: Sl.Sizes, +ds: Defs(), +r: Names(), +el: {Len(ds) == m : Nat}, +no: K.No(Nu.fits(32n, m)), +hr: O.In(Sl.Defs.names(ds), r), l: Sl.Letters(True{}, n, ds, r, m)) -> G:
  match m l:
    case 0n _:
      K.ft(G, no)
    case 1n++p Tuple{h, _}:
      -t1 = Sl.Letter.when(Sl.Name.among(Sl.Name.at(ds, p), r), Sl.Letter(n, ds, p), True{})
      K.ff(G, (%Equal.trans(Bool, True{}, t1, False{}, Equal.sym(Bool, t1, True{}, h),
        (%Equal.sym(Bool, Sl.Name.among(Sl.Name.at(ds, p), r), True{}, name_there(ds, p, r, (%Equal.sym(Nat, Len(ds), 1n+p, el) : Le(1n+p, _); K.le.refl(1n+p)), hr)) : K.No(Sl.Letter.when(_, Sl.Letter(n, ds, p), True{}));
         %Equal.sym(Maybe<&2, Word(8n)>, Sl.Letter(n, ds, p), None{}, (+c = U32.from_nat(Len(ds)); +t2 = V.Bytes.drop(12n, Cs.Reply(n, ds, c)); %Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(Cs.Reply(n, ds, c), Nat.add(12n, p)), La.Bytes.at(t2, p), Ck.at_drop(12n, Cs.Reply(n, ds, c), p)) : {_ == None{} : Maybe<&2, Word(8n)>}; none_at(t2, p, (%Equal.sym(Nat, List.length(&2, Word(8n), t2), U32.to_nat(c), Le.ask_letters(Sl.Commands.whole(n, ds), c)) : Le(_, p); By.bool.of(Nat.is_eq(U32.to_nat(c), 1n+p), b => Le(U32.to_nat(c), p), +e => K.ft(Le(U32.to_nat(c), p), (%Do.fits.u32(c) : {_ == False{} : Bool}; (%Equal.sym(Nat, U32.to_nat(c), 1n+p, K.eq.nat(U32.to_nat(c), 1n+p, e)) : K.No(Nu.fits(32n, _)); no))), e => less(U32.to_nat(c), p, (%el : Le(U32.to_nat(c), _); Nn.bits.le(Len(ds))), e)))))) : K.No(Sl.Letter.when(True{}, _, True{})); {==})) : K.Yes(_); {==}))

# The parts of a question that rests on no hole
# ---------------------------------------------

def no_meet(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: K.Yes(Sl.Names.apart(r, open))) -> K.No(V.Part.meets(V.Names.part(ks, x), open)):
  %Equal.sym(V.Part, V.Names.part(ks, x), V.Part.of(Pt.C(x, ks)), Pt.part_is(x, D.Defs.fill(book, open, w), sf, ks)) : K.No(V.Part.meets(_, open))
  meet_apart(open, Pt.C(x, ks), r, open, hr, ap, O.in_self(open))

type Clean<-book: Defs(), -open: Names(), -w: Terms(), -x: Sh.Shelf, -ks: Names(), -asked: Names()> is Data:
  Clean{
    ec: {H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked)) == Nil{} : List<&2, Sl.Choice>}, sh: K.Yes(Cs.Shuts(book, Pt.C(x, asked), open)),
    inn: O.In(ks, Pt.C(x, asked))}

def held_in(+ds: Defs(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, ds>, +ks: Names(), +asked: Names(), h: K.Yes(Y.Names.in(ks, V.Part.s(V.Names.part(asked, x))))) -> O.In(ks, Pt.C(x, asked)):
  Ssolver.in_list(ks, Pt.C(x, asked), (%Pt.part_is(x, ds, sf, asked) : K.Yes(Y.Names.in(ks, V.Part.s(_))); h))

# each run that serves the question has a part with no hole, and with its names
def made_clean(same: Bool, +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: K.Yes(Sl.Names.apart(r, open)), +hk: Go.Part.held(ks, x), +asked: Names(), +fit: Bool,
  es: {V.Names.same(asked, ks) == same : Bool}, h: K.Yes(Bool.or(same, Bool.and(fit, Bool.and(Y.Names.in(ks, V.Part.s(V.Names.part(asked, x))), Bool.or(Bool.not(V.Choices.any(H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked)))), V.Part.meets(V.Names.part(ks, x), open))))))) ->
  Clean<book, open, w, x, ks, asked>:
  match same:
    case True{}:
      %Equal.sym(Names(), asked, ks, Ssolver2.same_eq(asked, ks, es)) : Clean<book, open, w, x, ks, _>
      +sh = Cs.shuts_less(book, Pt.C(x, ks), r, open, hr, ap)
      Clean{shut_none(book, w, Pt.C(x, ks), open, sh), sh, held_in(D.Defs.fill(book, open, w), x, sf, ks, ks, hk)}
    case False{}:
      +t1 = H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked))
      +any = V.Choices.any(t1)
      +m = V.Part.meets(V.Names.part(ks, x), open)
      -t2 = Bool.or(Bool.not(any), m)
      +inside = Y.Names.in(ks, V.Part.s(V.Names.part(asked, x)))
      +t = K.and.r(fit, Bool.and(inside, t2), h)
      {\{True: \{True: ea2 => hm2 => h3 => K.ft(Clean<book, open, w, x, ks, asked>, hm2); \{False: ea2 => hm2 => h3 => K.ff(Clean<book, open, w, x, ks, asked>, h3); \{}}}; \{False: _ => ea2 => hm2 => h3 => (+ec = {\{Nil: h2 => {==}; \{Con: w3273 => w3274 => h2 => K.ft({Con{w3273, w3274} == Nil{} : List<&2, Sl.Choice>}, h2); \{}}} : @cs2: List<&2, Sl.Choice> -> @h2: K.No(V.Choices.any(cs2)) -> {cs2 == Nil{} : List<&2, Sl.Choice>}}(t1, ea2); Clean{ec, none_shut(book, w, Pt.C(x, asked), open, ec), held_in(D.Defs.fill(book, open, w), x, sf, ks, asked, K.and.l(inside, t2, t))}); \{}}} : @any2: Bool -> @meets2: Bool -> @ea2: {V.Choices.any(t1) == any2 : Bool} -> @hm2: K.No(meets2) -> @h3: K.Yes.of2(any2, meets2) -> Clean<book, open, w, x, ks, asked>}(any, m, {==}, no_meet(book, open, w, x, sf, ks, r, hr, ap), K.and.r(inside, t2, t))

# What the run heard
# ------------------

# The last run, written out
# -------------------------

# the defs that the run gave to the core
def Ran(book: Defs(), open: Names(), w: Terms(), x: Sh.Shelf, asked: Names()) -> Defs():
  D.Defs.keep(D.Defs.fill(book, open, w), Pt.C(x, asked))

# the defs have indexes that a command can name, or they are all of the question
type Room<-ds: Defs(), -r: Names()> is Data:
  Room.fits{hf: K.Yes(Nu.fits(32n, Len(ds)))}
  Room.own{hn: O.In(Sl.Defs.names(ds), r)}

type Size<-step: Nat, -ds: Defs(), -why: List<&2, V.Why>, -c: V.Part> is Data:
  Size.large{le: Le(2n, step)}
  Size.whole{hf: K.Yes(Nu.fits(32n, Len(ds))), en: K.No(V.Whys.gave_up(why, V.Part.s(c)))}

def Job.choices(j: V.Job) -> List<&2, Sl.Choice>:
  match j:
    case V.Job{_, _, _, _, choices, _}:
      choices

type Facts<-book: Defs(), -open: Names(), -w: Terms(), -x: Sh.Shelf, -ks: Names(), -r: Names(), -f: V.Failed> is Data:
  Facts{
    asked: Names(), step: Nat, cl: Clean<book, open, w, x, ks, asked>, room: Room<Ran(book, open, w, x, asked), r>,
    eh: {V.Core.heard(V.Sizes.of(step, Ran(book, open, w, x, asked)), Ran(book, open, w, x, asked)) == V.Heard{Ls.Failed.why(f), Ls.Failed.sure(f)} : V.Heard},
    wk: H.Whys(Ran(book, open, w, x, asked), Ls.Failed.why(f)), size: Size<step, Ran(book, open, w, x, asked), Ls.Failed.why(f), V.Names.part(ks, x)>,
    inn: K.Yes(Y.Names.in(ks, V.Part.s(V.Job.p(V.Failed.j(f))))), ec: {Job.choices(V.Failed.j(f)) == Nil{} : List<&2, Sl.Choice>}}

def old_nil(old: V.Part, m: Sp.Part.Marked(old), h: K.Yes(V.Part.is_empty(old))) -> {old == V.Part{Nil{}, Nm.Trie.empty{}} : V.Part}:
  match old:
    case V.Part{Nil{}, s}:
      %m : {V.Part{Nil{}, s} == V.Part{Nil{}, _} : V.Part}
      {==}
    case V.Part{Con{_, _}, _}:
      K.ff({old == V.Part{Nil{}, Nm.Trie.empty{}} : V.Part}, h)

def fit_len(+ds: Defs(), +open: Names(), h: K.Yes(Bool.and(V.Index.fits(Len(ds)), Sl.Choices.fit(V.Choices.of(ds, open), open, Sl.Defs.names(ds))))) -> K.Yes(Nu.fits(32n, Len(ds))):
  %Equal.sym(Nat, Len(ds), U32.to_nat(U32.from_nat(Len(ds))), K.eq.nat(Len(ds), U32.to_nat(U32.from_nat(Len(ds))), (%Le.add_none(U32.from_nat(Len(ds))) : K.Yes(Nat.is_eq(Len(ds), U32.to_nat(_))); K.and.l(V.Index.fits(Len(ds)), Sl.Choices.fit(V.Choices.of(ds, open), open, Sl.Defs.names(ds)), h)))) : K.Yes(Nu.fits(32n, _))
  Do.fits.u32(U32.from_nat(Len(ds)))

def last_empty(f: V.Failed, -c: V.Part, k: Ls.Ends<f, c>, ho: K.Yes(Bool.or(Nat.is_eq(V.Failed.step(f), 0n), V.Part.is_empty(V.Job.old(V.Failed.j(f)))))) -> K.Yes(V.Part.is_empty(V.Job.old(V.Failed.j(f)))):
  match f k:
    case V.Failed{V.Job{_, _, +old, +step, _, _}, _, _} Ls.Ends.large{le}:
      By.nat(step, step2 => @h: K.Yes(Bool.or(Nat.is_eq(step2, 0n), V.Part.is_empty(old))) -> @le2: Le(2n, step2) -> K.Yes(V.Part.is_empty(old)), h => le2 => K.ff(K.Yes(V.Part.is_empty(old)), le2), _ => h => le2 => h)(ho)(le)
    case V.Failed{V.Job{_, _, _, _, _, _}, _, _} Ls.Ends.whole{eo, _, _, _}:
      eo

def clean_none(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +ks: Names(), +asked: Names(), cl: Clean<book, open, w, x, ks, asked>) -> {H.Chosen(D.Instance{book, open}, w, Pt.C(x, asked)) == Nil{} : List<&2, Sl.Choice>}:
  match cl:
    case Clean{ec, _, _}:
      ec

def last_facts(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: K.Yes(Sl.Names.apart(r, open)), +hk: Go.Part.held(ks, x),
  f: V.Failed, +hs: K.Yes(V.Job.serves(V.Failed.j(f), ks, V.Names.part(ks, x), open)), +k: Ls.Ends<f, V.Names.part(ks, x)>, ok: Sp.Failed.Ok(D.Instance{book, open}, w, x, f)) -> Facts<book, open, w, x, ks, r, f>:
  match f ok:
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure} Sp.And{_, Sp.Heard.kept{_, _, hs, _, _, _, _}}:
      {\{Ls.Ends.large: le3 => By.nat(step, step2 => @hs2: K.Yes(V.Job.stays(V.Job{asked, p, old, step2, choices, fit})) -> @le2: Go.Le(2n, step2) -> (Facts<book, open, w, x, ks, r, f>), hs2 => le2 => K.ff(Facts<book, open, w, x, ks, r, f>, le2), m2 => hs2 => le2 => K.ff(Facts<book, open, w, x, ks, r, f>, hs2))(hs)(le3); \{Ls.Ends.whole: _ => _ => _ => ns => K.ff(Facts<book, open, w, x, ks, r, f>, (%ns : K.Yes(_); hs)); \{}}} : @k4: Ls.Ends<V.Failed{V.Job{asked, p, old, step, choices, fit}, why, sure}, V.Names.part(ks, x)> -> (Facts<book, open, w, x, ks, r, f>)}(k)
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure} Sp.And{Sp.And{+ej, Sp.And{Sp.And{mk, ho}, +_}}, Sp.Heard.fresh{+eh}}:
      +t6: D.Instance = D.Instance{book, open}
      -t3: V.Part = V.Part{Nil{}, Nm.Trie.empty{}}
      +t2 = Ran(book, open, w, x, asked)
      +i = {t6 : D.Instance}
      +c = V.Names.part(ks, x)
      +j = {V.Job{asked, p, old, step, choices, fit} : V.Job}
      +m = Fd.Made(i, w, x, asked, old, step)
      +e = Equal.trans(V.Job, j, Sp.Job.over(asked, old, step, i, x), m, ej, Fd.job_is(i, w, x, sf, asked, old, step))
      %Equal.sym(V.Job, j, m, e) : Facts<book, open, w, x, ks, r, V.Failed{_, why, sure}>
      +i2 = {t6 : D.Instance}
      +ds = t2
      -t5 = Bool.and(V.Index.fits(Len(ds)), Sl.Choices.fit(V.Choices.of(ds, open), open, Sl.Defs.names(ds)))
      -t1 = V.Core.heard(V.Sizes.of(step, ds), ds)
      +c3 = V.Names.part(ks, x)
      +inside = Y.Names.in(ks, V.Part.s(V.Names.part(asked, x)))
      +any = Bool.or(Bool.not(V.Choices.any(H.Chosen(i2, w, Pt.C(x, asked)))), V.Part.meets(c3, open))
      +cl = made_clean(V.Names.same(asked, ks), book, open, w, x, sf, ks, r, hr, ap, hk, asked, Fd.Fit(i2, ds), {==}, (%e : K.Yes(V.Job.serves(_, ks, c, open)); hs))
      +e2 = Equal.trans(V.Heard, t1, V.Job.heard(Fd.Made(i2, w, x, asked, old, step), x), V.Heard{why, sure}, (%Equal.sym(V.Part, old, t3, old_nil(old, mk, last_empty(V.Failed{j, why, sure}, c, k, ho))) : {t1 == V.Job.heard(Fd.Made(i2, w, x, asked, _, step), x) : V.Heard}; Equal.sym(V.Heard, V.Job.heard(Fd.Made(i2, w, x, asked, t3, step), x), t1, (+ds2 = D.Defs.fill(book, open, w); +p3 = Pt.P(x, asked); -t4 = V.Part.book(p3, x); %Pt.book_is(x, ds2, sf, asked) : {V.Job.heard(Fd.Made(t6, w, x, asked, t3, step), x) == V.Core.heard(V.Sizes.of(step, _), _) : V.Heard}; {\{Nil: e22 => (%e22 : {V.Heard{Nil{}, True{}} == V.Core.heard(V.Sizes.of(step, _), _) : V.Heard}; %Equal.sym(Defs(), D.Defs.keep(ds2, Nil{}), Nil{}, Ssolver3.keep_nil(ds2)) : {V.Heard{Nil{}, True{}} == V.Core.heard(V.Sizes.of(step, _), _) : V.Heard}; {==}); \{Con: +k2 => rest => e22 => (%Equal.sym(Bool, Y.Marks.has(k2, Nm.Trie.empty{}), False{}, Ck.marks_empty(k2)) : {V.Job.heard.if(Bool.and(_, Y.Names.in(rest, Nm.Trie.empty{})), p3, t3, step, x) == V.Core.heard(V.Sizes.of(step, t4), t4) : V.Heard}; {==}); \{}}} : @c2: Names() -> @e22: {D.Defs.keep(ds2, c2) == t4 : Defs()} -> {V.Job.heard.if(Y.Names.in(c2, Nm.Trie.empty{}), p3, t3, step, x) == V.Core.heard(V.Sizes.of(step, t4), t4) : V.Heard}}(V.Part.ks(p3), (%{\{V.Part: _ => _ => {==}; \{}} : @p2: V.Part -> {Sp.Part.ks(p2) == V.Part.ks(p2) : Names()}}(p3) : {D.Defs.keep(ds2, _) == t4 : Defs()}; Equal.sym(Defs(), t4, D.Defs.keep(ds2, Pt.C(x, asked)), Pt.book_is(x, ds2, sf, asked))))))), (%e : {V.Job.heard(_, x) == V.Heard{why, sure} : V.Heard}; eh))
      Facts{asked, step, cl, By.bool.of(V.Names.same(asked, ks), same => @h: K.Yes(Bool.or(same, Bool.and(Fd.Fit(t6, t2), Bool.and(inside, any)))) -> Room<t2, r>, es => h => (%Equal.sym(Names(), asked, ks, Ssolver2.same_eq(asked, ks, es)) : Room<Ran(book, open, w, x, _), r>; Room.own{R.in_trans(Sl.Defs.names(Ran(book, open, w, x, ks)), Pt.C(x, ks), r, Pt.keep_names(D.Defs.fill(book, open, w), Pt.C(x, ks)), hr)}), es => h => Room.fits{fit_len(t2, open, K.and.l(Fd.Fit(t6, t2), Bool.and(inside, any), h))})((%e : K.Yes(V.Job.serves(_, ks, c, open)); hs)), e2, Fd.whys_of(i2, w, x, sf, asked, old, step, why, sure, (%e : {V.Job.heard(_, x) == V.Heard{why, sure} : V.Heard}; eh)), {\{Ls.Ends.large: le => Size.large{le}; \{Ls.Ends.whole: _ => es2 => en => _ => Size.whole{By.bool(sure, sure2 => @eh2: {t1 == V.Heard{why, sure2} : V.Heard} -> @h2: K.Yes(Bool.or(sure2, t5)) -> K.Yes(Nu.fits(32n, Len(ds))), eh2 => h2 => Nu.fits.le(32n, Len(ds), U32.to_nat(V.Defs.count(ds)), (%To.letters_len(V.Sizes.of(step, ds), ds) : Le(Len(ds), _); sure_long(ds, V.Core.letters(V.Sizes.of(step, ds), ds), 0n, Nil{}, True{}, (%eh2 : {Le.Sure(t1) == Le.Sure(_) : Bool}; {==}))), Do.fits.u32(V.Defs.count(ds))), eh2 => h2 => fit_len(ds, open, h2))(e2)(es2), en}; \{}}} : @k3: Ls.Ends<V.Failed{V.Job{asked, Pt.P(x, asked), old, step, H.Chosen(i2, w, Pt.C(x, asked)), t5}, why, sure}, c3> -> Size<step, ds, why, c3>}((%e : Ls.Ends<V.Failed{_, why, sure}, c>; k)), Go.job_holds(Fd.Made(i2, w, x, asked, old, step), x, ks, c3, open, {==}, (%e : K.Yes(V.Job.serves(_, ks, c, open)); hs), hk), clean_none(book, open, w, x, ks, asked, cl)}
