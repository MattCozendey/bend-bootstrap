import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../impl.bend as Si
import ../../laws.bend as Old
import ../../../Compiler/shared/wasm/kit.bend as K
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

# The core's letter for a limit
# =============================
#
# A core that got no sizes has room for no book, so its letter for each def is `?`.

# The letter
# ----------

type Dull<-t: C.Tell> is Data:
  Dull{-c: C.Core, e: {t == C.Tell{63, c} : C.Tell}, k: As.Any<False{}, True{}, c>}

def no_byte(z: Bool, -b: U32) -> {Bool.pick(U32, Bool.or(z, True{}), 63, b) == 63 : U32}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def dull_marked(-r: C.Mark, h: As.MarkOf<r>, +n: Da.NM, +order: Ar.Tree<U32>, +count: U32, +room: U32, +known: Kn.Known, +steps: U32, +most: U32, +reads: U32, +all: U32) ->
  Dull<C.Core.marked(r, Da.na(n), Ar.arr(U32, order), count, True{}, room, known, False{}, steps, most, reads, all)>:
  match h:
    case As.MarkOf{+m, +us, +b, e}:
      %Equal.sym(C.Mark, r, C.Mark{St.st(m), Ar.arr(U32, us), b}, e) : Dull<C.Core.marked(_, Da.na(n), Ar.arr(U32, order), count, True{}, room, known, False{}, steps, most, reads, all)>
      %Equal.sym(C.Used, C.St.used(St.st(m)), C.Used{St.st(m), St.M.n(m), St.M.left(m), Co.World.logged(St.M.w(m))}, Co.used_eq(m)) :
        Dull<C.Core.tell(_, b, Da.na(n), Ar.arr(U32, order), count, True{}, Ar.arr(U32, us), room, known, False{}, steps, most, reads, all)>
      +s2 = U32.add(steps, U32.sub(all, St.M.left(m)))
      +m2 = U32.max(most, St.M.n(m))
      +r2 = U32.add(reads, Co.World.logged(St.M.w(m)))
      %Equal.sym(U32, Bool.pick(U32, Bool.or(U32.is_zero(St.M.left(m)), True{}), 63, b), 63, no_byte(U32.is_zero(St.M.left(m)), b)) :
        Dull<C.Tell{_, C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, False{}, s2, m2, r2}}>
      Dull{C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, False{}, s2, m2, r2}, {==},
        As.Any{m, n, Nil{}, order, count, us, room, known, s2, m2, r2, {==}}}

def dull_one(-c: C.Core, k: As.Any<False{}, True{}, c>, +i: U32) -> Dull<C.Core.one(c, i)>:
  match k:
    case As.Any{+m, +n, st, +order, +count, +us, +room, +known, +steps, +most, +reads, e}:
      +j = U32.sub(U32.sub(count, 1), i)
      +mk = St.World.mark(St.M.w(m))
      +all = C.Core.limit(room, mk)
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, False{}, steps, most, reads}, e) : Dull<C.Core.one(_, i)>
      %Equal.sym(S.St & U32, C.St.mark(St.st(m)), (St.st(m), mk), Co.mark_eq(m)) : Dull<C.Core.one.mark(_, Da.na(n), Ar.arr(U32, order), count, True{}, Ar.arr(U32, us), room, known, False{}, steps, most, reads, j)>
      %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, order), j), (Ar.arr(U32, order), P.At(U32, order, j)), P.get_is(U32, order, j)) :
        Dull<C.Core.one.at(_, St.st(m), Da.na(n), count, True{}, Ar.arr(U32, us), room, known, False{}, steps, most, reads, j, mk)>
      dull_marked(C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all),
        As.mark_of(C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all)), n, order, count, room, known, steps, most, reads, all)

# The session
# -----------

# one command with all of the book, and no command I before it
def Whole(ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  [Con{Sd.Byte.from_u32(66), W.Write.book(ds)}]

def Session(ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  [Con{Sd.Byte.from_u32(66), W.Write.book(ds)}]

def end_one(-t: C.Tell, h: Dull<t>) -> {La.Bytes.at(La.Reply.bytes(C.Reply.end(C.Reply.put(t, Nil{}))), 12n) == Some{Sd.Byte.from_u32(63)} : Maybe<&2, Word(8n)>}:
  match h:
    case Dull{c, e, k}:
      %Equal.sym(C.Tell, t, C.Tell{63, c}, e) : {La.Bytes.at(La.Reply.bytes(C.Reply.end(C.Reply.put(_, Nil{}))), 12n) == Some{Sd.Byte.from_u32(63)} : Maybe<&2, Word(8n)>}
      As.end_bytes([Sd.Byte.from_u32(63)], c, 0n, As.any_shape(False{}, True{}, c, k))

def shut_one(-c: C.Core, h: Ts.Shut<c>) -> {La.Bytes.at(La.Reply.bytes(C.Core.run(La.Command.ask(0, 1), c)), 12n) == Some{Sd.Byte.from_u32(63)} : Maybe<&2, Word(8n)>}:
  %Equal.sym(C.Reply, C.Core.run(La.Command.ask(0, 1), c), Le.Said(0, 1, c), Le.ask_is(0, 1, c)) : {La.Bytes.at(La.Reply.bytes(_), 12n) == Some{Sd.Byte.from_u32(63)} : Maybe<&2, Word(8n)>}
  end_one(C.Core.one(C.Core.freeze(c), 0), dull_one(C.Core.freeze(c), Ts.shut_freeze(c, h), 0))

def book_after(xs: List<&2, Word(8n)>) -> {La.Commands.book([Con{Sd.Byte.from_u32(66), xs}], Nil{}) == xs : List<&2, Word(8n)>}:
  {==}

# the core says `?` of the first def of each book
def told(+ds: List<&2, Bk.Def>) -> Sl.Told<ds, 0n, Sd.Byte.from_u32(63)>:
  Sl.Told{Session(ds), 0, 1, 0n, Wp.read_write(ds), {==}, shut_one(La.Reply.core(C.Core.text(C.Core.first(), W.Write.book(ds))), Ts.shut_text(C.Core.first(), Ts.shut_first(), W.Write.book(ds)))}

# what it says of a closed part whose choices fit is true
def limit_of(ds: List<&2, Bk.Def>, +i: Si.Instance, +w: List<&2, Bk.Term>, +ks: List<&2, List<&2, Word(8n)>>, +ed: {ds == H.Kept(i, w, ks) : List<&2, Bk.Def>}, +c: {H.Closed(i, w, ks) == True{} : Bool}, +fit: {H.Fits(i, w, ks) == True{} : Bool}) ->
  H.Listed(i, V.Limit.hints(ds, Sl.Instance.open(i))):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +all : List<&2, Bk.Def> = Con{Bk.Def{k, T, v, o}, rest}
      Sp.And{Sp.And{{==}, H.said_part(i, w, H.Outer(i, w, ks), all, k, Sd.Byte.from_u32(63), 0n, Equal.trans(List<&2, Bk.Def>, all, H.Kept(i, w, ks), H.Kept(i, w, H.Outer(i, w, ks)), ed, H.outer_keep(i, w, ks)),
        (%Equal.sym(List<&2, Bk.Def>, all, H.Kept(i, w, ks), ed) : {Sl.Defs.within(_, H.Outer(i, w, ks)) == True{} : Bool}; H.outer_within(i, w, ks, c)),
        (%Equal.sym(List<&2, Bk.Def>, all, H.Kept(i, w, ks), ed) : {Sl.Choices.fit(V.Choices.of(_, Sl.Instance.open(i)), Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}; fit),
        Sp.Def.At{Bk.Def{k, T, v, o}, {==}, {==}}, told(all))}, Unit{}}

def limit_ok(+i: Si.Instance, +w: List<&2, Bk.Term>, +ks: List<&2, List<&2, Word(8n)>>, +c: {H.Closed(i, w, ks) == True{} : Bool}, +fit: {H.Fits(i, w, ks) == True{} : Bool}) -> H.Listed(i, V.Limit.hints(H.Kept(i, w, ks), Sl.Instance.open(i))):
  limit_of(H.Kept(i, w, ks), i, w, ks, {==}, c, fit)

# There is a hint
# ---------------

def Some_(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def limit_some(ds: List<&2, Bk.Def>, -open: List<&2, List<&2, Word(8n)>>, h: {Some_(Bk.Def, ds) == True{} : Bool}) -> {Some_(Sl.Hint, V.Limit.hints(ds, open)) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, _, _, _}, _}:
      {==}

def fuel_some(told: Bool, hs: List<&2, Sl.Hint>, -limit: Unit -> List<&2, Sl.Hint>, -fuel: Unit -> Sl.Hint, h: {Some_(Sl.Hint, limit(Unit{})) == True{} : Bool}) -> {Some_(Sl.Hint, V.Fuel.if(told, hs, limit, fuel)) == True{} : Bool}:
  match told hs:
    case True{} Con{_, _}:
      {==}
    case True{} Nil{}:
      h
    case False{} _:
      {==}

# when the names rest on some def, there is a hint
def hints_some(t: V.Tried, +open: List<&2, List<&2, Word(8n)>>, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +ks: List<&2, List<&2, Word(8n)>>, +c: V.Part, h: {Some_(Bk.Def, V.Part.book(c, V.Tried.x(t))) == True{} : Bool}) ->
  {Some_(Sl.Hint, V.Tried.hints(t, open, names, bad, ks, c)) == True{} : Bool}:
  match t:
    case V.Tried{_, +x, +ps, +ones, +fs, +runs, _}:
      fuel_some(V.Fails.told(fs, ks, c, open), V.Names.hints(ks, names, bad, fs, c, open), u => V.Limit.hints(V.Part.book(c, x), open),
        u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, open, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, ones, c)))))}, limit_some(V.Part.book(c, x), open, h))
