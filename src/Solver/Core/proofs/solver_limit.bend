import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as D
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ../laws.bend as La
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../write.bend as W
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./top_ask.bend as As
import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_shut.bend as Ts
import ./solver_letters.bend as Le
import ./write.bend as Wp
import ./solver_hints.bend as H
import ../../../Shared/proofs/split.bend as By

# The core's letter for a limit
# =============================
#
# A core that got no sizes has room for no book, so its letter for each def is `?`.

# The letter
# ----------

type Dull<-t: C.Tell> is Data:
  Dull{-c: C.Core, e: {t == C.Tell{63, c} : C.Tell}, k: As.Any<False{}, True{}, c>}

# The session
# -----------

def Session(ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  [Con{Sd.Byte.from_u32(66), W.Write.book(ds)}]

def end_one(-t: C.Tell, h: Dull<t>) -> {La.Bytes.at(La.Reply.bytes(C.Reply.end(C.Reply.put(t, Nil{}))), 12n) == Some{Sd.Byte.from_u32(63)} : Maybe<&2, Word(8n)>}:
  match h:
    case Dull{c, e, k}:
      %Equal.sym(C.Tell, t, C.Tell{63, c}, e) : {La.Bytes.at(La.Reply.bytes(C.Reply.end(C.Reply.put(_, Nil{}))), 12n) == Some{Sd.Byte.from_u32(63)} : Maybe<&2, Word(8n)>}
      As.end_bytes([Sd.Byte.from_u32(63)], c, 0n, As.any_shape(False{}, True{}, c, k))

def shut_one(-c: C.Core, h: Ts.Shut<c>) -> {La.Bytes.at(La.Reply.bytes(C.Core.run(La.Command.ask(0, 1), c)), 12n) == Some{Sd.Byte.from_u32(63)} : Maybe<&2, Word(8n)>}:
  %Equal.sym(C.Reply, C.Core.run(La.Command.ask(0, 1), c), Le.Said(0, 1, c), Le.ask_is(0, 1, c)) : {La.Bytes.at(La.Reply.bytes(_), 12n) == Some{Sd.Byte.from_u32(63)} : Maybe<&2, Word(8n)>}
  end_one(C.Core.one(C.Core.era(True{}, C.Core.freeze(c)), 0), {\{As.Any: +m => +n => st => +order => +count => +us => +room => +known => +steps => +most => +reads => e => (+j = U32.sub(U32.sub(count, 1), 0); +mk = St.World.mark(St.M.w(m)); +all = C.Core.limit(room, mk); %Equal.sym(C.Core, C.Core.era(True{}, C.Core.freeze(c)), C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, False{}, steps, most, reads}, e) : Dull<C.Core.one(_, 0)>; %Equal.sym(S.St & U32, C.St.mark(St.st(m)), (St.st(m), mk), Co.mark_eq(m)) : Dull<C.Core.one.mark(_, Da.na(n), Ar.arr(U32, order), count, True{}, Ar.arr(U32, us), room, known, False{}, steps, most, reads, j)>; %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, order), j), (Ar.arr(U32, order), P.At(U32, order, j)), P.get_is(U32, order, j)) : Dull<C.Core.one.at(_, St.st(m), Da.na(n), count, True{}, Ar.arr(U32, us), room, known, False{}, steps, most, reads, j, mk)>; {\{As.MarkOf: +m3 => +us2 => +b => e2 => (%Equal.sym(C.Mark, C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all), C.Mark{St.st(m3), Ar.arr(U32, us2), b}, e2) : Dull<C.Core.marked(_, Da.na(n), Ar.arr(U32, order), count, True{}, room, known, False{}, steps, most, reads, all)>; %Equal.sym(C.Used, C.St.used(St.st(m3)), C.Used{St.st(m3), St.M.n(m3), St.M.left(m3), Co.World.logged(St.M.w(m3))}, Co.used_eq(m3)) : Dull<C.Core.tell(_, b, Da.na(n), Ar.arr(U32, order), count, True{}, Ar.arr(U32, us2), room, known, False{}, steps, most, reads, all)>; +s2 = U32.add(steps, U32.sub(all, St.M.left(m3))); +m2 = U32.max(most, St.M.n(m3)); +r2 = U32.add(reads, Co.World.logged(St.M.w(m3))); %Equal.sym(U32, Bool.pick(U32, Bool.or(U32.is_zero(St.M.left(m3)), True{}), 63, b), 63, By.bool(U32.is_zero(St.M.left(m3)), z => {Bool.pick(U32, Bool.or(z, True{}), 63, b) == 63 : U32}, {==}, {==})) : Dull<C.Tell{_, C.Core{R.Reader{St.st(m3), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us2), room, known, False{}, s2, m2, r2}}>; Dull{C.Core{R.Reader{St.st(m3), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us2), room, known, False{}, s2, m2, r2}, {==}, As.Any{m3, n, Nil{}, order, count, us2, room, known, s2, m2, r2, {==}}}); \{}} : @h2: As.MarkOf<C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all)> -> Dull<C.Core.marked(C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all), Da.na(n), Ar.arr(U32, order), count, True{}, room, known, False{}, steps, most, reads, all)>}(As.mark_of(C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all)))); \{}} : @k2: As.Any<False{}, True{}, C.Core.era(True{}, C.Core.freeze(c))> -> Dull<C.Core.one(C.Core.era(True{}, C.Core.freeze(c)), 0)>}(As.any_era(False{}, True{}, True{}, C.Core.freeze(c), Ts.shut_freeze(c, h))))

# the core says `?` of the first def of each book
def told(+ds: List<&2, Bk.Def>) -> Sl.Told<ds, 0n, Sd.Byte.from_u32(63)>:
  Sl.Told{Session(ds), 0, 1, 0n, Wp.read_write(ds), {==}, shut_one(La.Reply.core(C.Core.text(C.Core.first(), W.Write.book(ds))), Ts.shut_text(C.Core.first(), Ts.shut_first(), W.Write.book(ds)))}

# what it says of a closed part whose choices fit is true
def limit_of(ds: List<&2, Bk.Def>, +i: D.Instance, +w: List<&2, Bk.Term>, +ks: List<&2, List<&2, Word(8n)>>, +ed: {ds == H.Kept(i, w, ks) : List<&2, Bk.Def>}, +c: {H.Closed(i, w, ks) == True{} : Bool}, +fit: {H.Fits(i, w, ks) == True{} : Bool}) ->
  H.Listed(i, V.Limit.hints(ds, Sl.Instance.open(i))):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +all : List<&2, Bk.Def> = ds
      Sp.And{Sp.And{{==}, H.said_part(i, w, H.Outer(i, w, ks), all, k, Sd.Byte.from_u32(63), 0n, Equal.trans(List<&2, Bk.Def>, all, H.Kept(i, w, ks), H.Kept(i, w, H.Outer(i, w, ks)), ed, H.outer_keep(i, w, ks)),
        (%Equal.sym(List<&2, Bk.Def>, all, H.Kept(i, w, ks), ed) : {Sl.Defs.within(_, H.Outer(i, w, ks)) == True{} : Bool}; H.outer_within(i, w, ks, c)),
        (%Equal.sym(List<&2, Bk.Def>, all, H.Kept(i, w, ks), ed) : {Sl.Choices.fit(V.Choices.of(_, Sl.Instance.open(i)), Sl.Instance.open(i), Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}; fit),
        Sp.Def.At{Bk.Def{k, T, v, o}, {==}, {==}}, told(all))}, Unit{}}

def limit_ok(+i: D.Instance, +w: List<&2, Bk.Term>, +ks: List<&2, List<&2, Word(8n)>>, +c: {H.Closed(i, w, ks) == True{} : Bool}, +fit: {H.Fits(i, w, ks) == True{} : Bool}) -> H.Listed(i, V.Limit.hints(H.Kept(i, w, ks), Sl.Instance.open(i))):
  limit_of(H.Kept(i, w, ks), i, w, ks, {==}, c, fit)

# There is a hint
# ---------------

def Some_(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# when the names rest on some def, there is a hint
def hints_some(t: V.Tried, +open: List<&2, List<&2, Word(8n)>>, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +ks: List<&2, List<&2, Word(8n)>>, +c: V.Part, h: {Some_(Bk.Def, V.Part.book(c, V.Tried.x(t))) == True{} : Bool}) ->
  {Some_(Sl.Hint, V.Tried.hints(t, open, names, bad, ks, c)) == True{} : Bool}:
  match t:
    case V.Tried{_, +x, +ps, +ones, +fs, +runs, _}:
      {\{True: \{Con: _ => _ => {==}; \{Nil: {\{Nil: h2 => h2; \{Con: \{Bk.Def: _ => _ => _ => _ => _ => h2 => {==}; \{}}; \{}}} : @ds2: List<&2, Bk.Def> -> @h2: {Some_(Bk.Def, ds2) == True{} : Bool} -> {Some_(Sl.Hint, V.Limit.hints(ds2, open)) == True{} : Bool}}(V.Part.book(c, x), h); \{}}}; \{False: _ => {==}; \{}}} : @told2: Bool -> @hs2: List<&2, Sl.Hint> -> {Some_(Sl.Hint, V.Fuel.if(told2, hs2, u => V.Limit.hints(V.Part.book(c, x), open), u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, open, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, ones, c)))))})) == True{} : Bool}}(V.Fails.told(fs, ks, c, open), V.Names.hints(ks, names, bad, fs, c, open))
