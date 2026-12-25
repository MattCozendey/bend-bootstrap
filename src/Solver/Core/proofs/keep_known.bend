import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./run_clear.bend as Cr
import ./solver_hints.bend as H
import ./solver_named.bend as Bo
import ./solver_part.bend as Pt
import ./edit_refs.bend as R
import ./edit_fill.bend as Fl
import ./edit_stay.bend as St
import ./edit_fails.bend as Fa
import ./fails_known.bend as Fk
import ./edit_law.bend as El
import ./keep_parts.bend as Kp
import ./keep_ask.bend as Ka

# An answer that is known stays known over an edit
# ================================================
#
# js: the names that a question asks for. ks: names that name only names of ks, and js are some of them. A world in
# which js are proven is one of the worlds of the compiled instance, and an edit that changes no def of ks keeps it.

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>

# One world, before an edit
# -------------------------

def fails_old(fs: List<&2, V.Failed>, +ds: Defs(), +parts: List<&2, V.Part>, +j: R.Name(), h: {V.Parts.has(parts, j) == True{} : Bool}) -> {V.Parts.has(E.Fails.parts(fs, ds, parts), j) == True{} : Bool}:
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      Fk.known_old(f, ds, rest, parts, j, fails_old(rest, ds, parts, j, h))

def all_old(js: R.Names(), +fs: List<&2, V.Failed>, +ds: Defs(), +parts: List<&2, V.Part>, +h: {V.Parts.all(js, parts) == True{} : Bool}) -> {V.Parts.all(js, E.Fails.parts(fs, ds, parts)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(V.Parts.has(E.Fails.parts(fs, ds, parts), j), V.Parts.all(more, E.Fails.parts(fs, ds, parts)), fails_old(fs, ds, parts, j, K.and.l(V.Parts.has(parts, j), V.Parts.all(more, parts), h)),
        all_old(more, fs, ds, parts, K.and.r(V.Parts.has(parts, j), V.Parts.all(more, parts), h)))

def Clear(+i: S.Instance, +w: World(), fs: List<&2, V.Failed>, +js: R.Names()) -> Data:
  {V.Fails.clear(fs, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js))) == True{} : Bool}

def all_new(xs: R.Names(), +i: S.Instance, +w: World(), +fs: List<&2, V.Failed>, +parts: List<&2, V.Part>, +js: R.Names(), +hx: {Th.Names.within(xs, js) == True{} : Bool}, +hb: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool},
  +ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f)), +h: Clear(i, w, fs, js)) -> {V.Parts.all(xs, E.Fails.parts(fs, D.Instance.fill(i, w), parts)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      +f = D.Instance.fill(i, w)
      +hj = K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), hx)
      K.and.i(V.Parts.has(E.Fails.parts(fs, f, parts), j), V.Parts.all(more, E.Fails.parts(fs, f, parts)),
        Fk.known(fs, i, w, parts, js, j, hj, Cr.within_has(js, Sl.Defs.names(f), j, hb, hj), ok, h),
        all_new(more, i, w, fs, parts, js, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), hx), hb, ok, h))

def has_if(b: Bool, +i: S.Instance, +w: World(), +fs: List<&2, V.Failed>, +parts: List<&2, V.Part>, +js: R.Names(), +hb: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f)),
  eb: {V.Parts.all(js, parts) == b : Bool}, h: {Bool.or(b, V.Fails.clear(fs, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js)))) == True{} : Bool}) -> {V.Parts.all(js, E.Fails.parts(fs, D.Instance.fill(i, w), parts)) == True{} : Bool}:
  match b:
    case True{}:
      all_old(js, fs, D.Instance.fill(i, w), parts, eb)
    case False{}:
      all_new(js, i, w, fs, parts, js, Pb.within_self(js), hb, ok, h)

# the names that are proven in the world are in good parts
def in_parts(+i: S.Instance, +w: World(), +x: Y.Index, +parts: List<&2, V.Part>, +fs: List<&2, V.Failed>, -runs: List<&2, V.Run>, +js: R.Names(), hb: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, ok: Sp.Tried.Of<i, w, x, parts, fs, runs>,
  h: {Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x))) == True{} : Bool}) -> {V.Parts.all(js, E.Fails.parts(fs, D.Instance.fill(i, w), parts)) == True{} : Bool}:
  match ok:
    case Sp.Tried.Of{_, ex, _, ok2, _}:
      +f = D.Instance.fill(i, w)
      has_if(V.Parts.all(js, parts), i, w, fs, parts, js, hb, ok2, {==},
        (%Pt.part_is(f, js) : {Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, _)) == True{} : Bool}
          %ex : {Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, _))) == True{} : Bool}
          h))

# One world, after it
# -------------------

def marks_of(ps: List<&2, V.Part>, +i: S.Instance, +w: World(), ok: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) -> Sp.Every(V.Part, ps, Sp.Part.Marked):
  match ps ok:
    case Nil{} _:
      Unit{}
    case Con{+p, +rest} Sp.And{Sp.And{m, _}, b}:
      Sp.And{m, marks_of(rest, i, w, b)}

# js are proven in the world of t, and ks is closed there
def Holds.at(t: V.Tried, +i: S.Instance, +js: R.Names(), +ks: R.Names()) -> Bool:
  match t:
    case V.Tried{+w, x, +ps, fs, _}:
      Bool.and(Bool.or(V.Parts.all(js, ps), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks))

def names_filled(i: S.Instance, +w: World()) -> {Sl.Defs.names(D.Instance.fill(i, w)) == Sl.Defs.names(Old.Instance.book(i)) : R.Names()}:
  match i:
    case S.Instance{+ds, +open}:
      H.fill_names(ds, open, w)

def after(a: Bool, +j: S.Instance, +w: World(), +ks: R.Names(), +b: Bool, ha: {a == True{} : Bool}, hc: {Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks) == True{} : Bool}) ->
  {Bool.and(Bool.or(a, b), Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}:
  match a:
    case True{}:
      hc
    case False{}:
      K.ff({Bool.and(b, Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}, ha)

def world_step(t: V.Tried, +i: S.Instance, +c: Sl.Change, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, hb: {Th.Names.within(js, Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, ok: Sp.Tried.Ok(i, t), +h: {Holds.at(t, i, js, ks) == True{} : Bool}) ->
  {Holds.at(E.Tried.change(t, i, Sl.Instance.change(i, c), c), Sl.Instance.change(i, c), js, ks) == True{} : Bool}:
  match t ok:
    case V.Tried{+w, +x, +parts, +fs, runs} Sp.Tried.Of{+en, +ex, +ps, +ok2, rs}:
      +f = D.Instance.fill(i, w)
      +n = Sl.Change.name(c)
      +hc = K.and.r(Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(f, ks), ks), h)
      +hp = in_parts(i, w, x, parts, fs, runs, js, (%Equal.sym(R.Names(), Sl.Defs.names(f), Sl.Defs.names(Old.Instance.book(i)), names_filled(i, w)) : {Th.Names.within(js, _) == True{} : Bool}; hb), Sp.Tried.Of{en, ex, ps, ok2, rs},
        K.and.l(Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(f, ks), ks), h))
      +ps2 = E.Fails.parts(fs, f, parts)
      +ed : {Y.Index.ds(x) == f : Defs()} = (%Equal.sym(Y.Index, x, Sp.Book.index(i, w), ex) : {Y.Index.ds(_) == f : Defs()}; Bo.index_ds(f))
      +hs = Kp.all_stay(js, ps2, f, n, ks, hc, hn, hj, marks_of(ps2, i, w, Fa.fails_parts(fs, parts, i, w, ok2, Fk.fails_marked(fs, i, w, ok2), ps)), hp)
      %Equal.sym(Defs(), Y.Index.ds(x), f, ed) :
        {Holds.at(E.Tried.with(Fl.Next(i, w, c), E.Parts.change(E.Fails.parts(fs, _, parts), _, n), Sl.Instance.change(i, c)), Sl.Instance.change(i, c), js, ks) == True{} : Bool}
      after(V.Parts.all(js, E.Parts.change(ps2, f, n)), Sl.Instance.change(i, c), Fl.Next(i, w, c), ks, False{}, hs,
        (%Equal.sym(Defs(), D.Defs.keep(El.BookAt(i, w, c), ks), D.Defs.keep(f, ks), Fl.change_keep(i, w, c, ks, hn, en)) : {Sl.Defs.within(_, ks) == True{} : Bool}; hc))

# All worlds
# ----------

def Holds(ts: List<&2, V.Tried>, +i: S.Instance, +js: R.Names(), +ks: R.Names()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Bool.or(Holds.at(t, i, js, ks), Holds(rest, i, js, ks))

def or_step(a: Bool, -b: Bool, +c: Bool, +d: Bool, ea: {a == a : Bool}, h: {Bool.or(a, b) == True{} : Bool}, one: {a == True{} : Bool} -> {c == True{} : Bool}, two: {b == True{} : Bool} -> {d == True{} : Bool}) -> {Bool.or(c, d) == True{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Bool, c, True{}, one(h)) : {Bool.or(_, d) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, d, True{}, two(h)) : {Bool.or(c, _) == True{} : Bool}
      K.or.t(c)

def worlds_step(ts: List<&2, V.Tried>, +i: S.Instance, +c: Sl.Change, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, +hb: {Th.Names.within(js, Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool},
  ok: Sp.Every(V.Tried, ts, t => Sp.Tried.Ok(i, t)), h: {Holds(ts, i, js, ks) == True{} : Bool}) -> {Holds(E.Worlds.change(ts, i, Sl.Instance.change(i, c), c), Sl.Instance.change(i, c), js, ks) == True{} : Bool}:
  match ts ok:
    case Nil{} _:
      K.ff({False{} == True{} : Bool}, h)
    case Con{+t, +rest} Sp.And{a, b}:
      or_step(Holds.at(t, i, js, ks), Holds(rest, i, js, ks), Holds.at(E.Tried.change(t, i, Sl.Instance.change(i, c), c), Sl.Instance.change(i, c), js, ks), Holds(E.Worlds.change(rest, i, Sl.Instance.change(i, c), c), Sl.Instance.change(i, c), js, ks), {==}, h,
        x => world_step(t, i, c, js, ks, hj, hb, hn, a, x), y => worlds_step(rest, i, c, js, ks, hj, hb, hn, b, y))

# The compiled instance
# ---------------------

def Compiled.tried(c: V.Compiled) -> List<&2, V.Tried>:
  match c:
    case V.Compiled{_, _, _, _, t, more, _}:
      Con{t, more}

type Known<-c: V.Compiled, -i: S.Instance, -js: R.Names(), -ks: R.Names()> is Data:
  Known{r: Sp.Represents(c, i), hb: {Th.Names.within(js, Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}, h: {Holds(Compiled.tried(c), i, js, ks) == True{} : Bool}}

def changed(i: S.Instance, c: Sl.Change) -> Fl.Changed<Old.Instance.book(i), Sl.Change.name(c), Old.Instance.book(Sl.Instance.change(i, c))>:
  match i c:
    case S.Instance{+ds, open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, is_open}:
      Fl.Changed.put{T, v, o, {==}}
    case S.Instance{+ds, open} Sl.Change.drop{+k}:
      Fl.Changed.drop{{==}}

def holds_step(c: V.Compiled, +i: S.Instance, +x: Sl.Change, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, +hb: {Th.Names.within(js, Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(x)) == False{} : Bool}, r: Sp.Represents(c, i),
  h: {Holds(Compiled.tried(c), i, js, ks) == True{} : Bool}) -> {Holds(Compiled.tried(E.Edit.solver(c, x)), Sl.Instance.change(i, x), js, ks) == True{} : Bool}:
  match c r:
    case V.Compiled{+j, +names, _, _, +t, +more, _} Sp.Compiled.Of{+ei, _, _, _, _, +tt, +ts, _}:
      %Equal.sym(S.Instance, j, i, ei) : {Holds(Compiled.tried(E.Edit.with(_, Sl.Instance.change(_, x), E.Names.change(x, names, Sl.Instance.change(_, x)), t, more, x)), Sl.Instance.change(i, x), js, ks) == True{} : Bool}
      worlds_step(Con{t, more}, i, x, js, ks, hj, hb, hn, Sp.And{tt, ts}, h)

# one edit that is apart from ks
def known_step(+c: V.Compiled, +i: S.Instance, +x: Sl.Change, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(x)) == False{} : Bool}, k: Known<c, i, js, ks>) -> Known<E.Edit.solver(c, x), Sl.Instance.change(i, x), js, ks>:
  match k:
    case Known{+r, +hb, h}:
      Known{El.edited(c, i, x, r), Kp.all_named(js, Old.Instance.book(i), Sl.Change.name(x), Old.Instance.book(Sl.Instance.change(i, x)), changed(i, x), ks, hn, hj, hb), holds_step(c, i, x, js, ks, hj, hb, hn, r, h)}

# What is known is found
# ----------------------

def Found(y: V.Say) -> Data:
  {Sp.Say.verdict(y) == Contract.Verdict.Found{} : Contract.Verdict}

def say_if(b: Bool, +room: Bool, +w: World(), -rest: Unit -> V.Say, -G: Bool, h: {Bool.or(b, G) == True{} : Bool}, go: {G == True{} : Bool} -> Found(rest(Unit{}))) -> Found(V.Say.if(b, room, w, rest)):
  match b:
    case True{}:
      {==}
    case False{}:
      go(h)

def tried_has(t: V.Tried, +i: S.Instance, +js: R.Names(), +ks: R.Names(), h: {Holds.at(t, i, js, ks) == True{} : Bool}) -> {V.Tried.has(t, js) == True{} : Bool}:
  match t:
    case V.Tried{+w, +x, +ps, +fs, _}:
      K.and.l(Bool.or(V.Parts.all(js, ps), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks), h)

def more_found(ts: List<&2, V.Tried>, +i: S.Instance, +js: R.Names(), +ks: R.Names(), +room: Bool, -rest: Unit -> V.Say, h: {Holds(ts, i, js, ks) == True{} : Bool}) -> Found(V.Tried.say(ts, js, room, rest)):
  match ts:
    case Nil{}:
      K.ff(Found(rest(Unit{})), h)
    case Con{+t, +more}:
      say_if(V.Tried.has(t, js), room, V.Tried.world(t), u => V.Tried.say(more, js, room, rest), Holds(more, i, js, ks),
        or_step(Holds.at(t, i, js, ks), Holds(more, i, js, ks), V.Tried.has(t, js), Holds(more, i, js, ks), {==}, h, x => tried_has(t, i, js, ks, x), y => y), z => more_found(more, i, js, ks, room, rest, z))

def goals_found(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, -bad: List<&2, Sl.Hint>, -whole: Bool, +more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, +room: Bool, +js: R.Names(), +ks: R.Names(), +h: {Bool.or(Holds.at(t, i, js, ks), Holds(more, i, js, ks)) == True{} : Bool},
  hn: {V.Parts.all(js, V.Tried.parts(t)) == False{} : Bool}) -> Found(V.Goals.say(i, names, bad, whole, t, more, turns, room, js, V.Names.part(js, V.Tried.x(t)))):
  match t:
    case V.Tried{+w, +x, +ps, +fs, +runs}:
      say_if(V.Fails.clear(fs, js, V.Names.part(js, x)), room, w, u => V.Tried.say(more, js, room, v => V.Say.unknown{
        V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(js, names), V.Names.within(js, Sl.Instance.open(i)))), i,
          V.Turns.hints(turns, js, i, w, V.Tried.hints(V.Tried{w, x, ps, fs, runs}, Sl.Instance.open(i), names, bad, js, V.Names.part(js, x))))}), Holds(more, i, js, ks),
        or_step(Holds.at(V.Tried{w, x, ps, fs, runs}, i, js, ks), Holds(more, i, js, ks), V.Fails.clear(fs, js, V.Names.part(js, x)), Holds(more, i, js, ks), {==}, h,
          z => (%hn : {Bool.or(_, V.Fails.clear(fs, js, V.Names.part(js, x))) == True{} : Bool}; tried_has(V.Tried{w, x, ps, fs, runs}, i, js, ks, z)), y => y),
        z => more_found(more, i, js, ks, room, v => V.Say.unknown{
          V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(js, names), V.Names.within(js, Sl.Instance.open(i)))), i,
            V.Turns.hints(turns, js, i, w, V.Tried.hints(V.Tried{w, x, ps, fs, runs}, Sl.Instance.open(i), names, bad, js, V.Names.part(js, x))))}, z))

def ask_if(b: Bool, +i: S.Instance, +names: Nm.Trie<Bool>, -bad: List<&2, Sl.Hint>, -whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, +room: Bool, +js: R.Names(), +ks: R.Names(), h: {Bool.or(Holds.at(t, i, js, ks), Holds(more, i, js, ks)) == True{} : Bool},
  eb: {V.Parts.all(js, V.Tried.parts(t)) == b : Bool}) -> Found(V.Say.if(b, room, V.Tried.world(t), u => V.Goals.say(i, names, bad, whole, t, more, turns, room, js, V.Names.part(js, V.Tried.x(t))))):
  match b:
    case True{}:
      {==}
    case False{}:
      goals_found(t, i, names, bad, whole, more, turns, room, js, ks, h, eb)

# what is known is found, at each limit
def known_found(c: V.Compiled, +i: S.Instance, +q: S.Question, +ks: R.Names(), +room: Bool, hq: {Sl.Question.within(q, ks) == True{} : Bool}, k: Known<c, i, Ka.Question.names(q), ks>) -> Found(V.Say.of(c, q, room)):
  match c k:
    case V.Compiled{+j, +names, +bad, +whole, +t, +more, +turns} Known{Sp.Compiled.Of{ei, en, _, _, _, _, _, _}, hb, h}:
      +ns = Sl.Defs.names(Old.Instance.book(i))
      %Equal.sym(S.Instance, j, i, ei) : Found(V.Ask.say(V.Question.ask(q, names), _, names, bad, whole, t, more, turns, room))
      %Equal.sym(Nm.Trie<Bool>, names, V.Names.of(ns), en) : Found(V.Ask.say(V.Question.ask(q, _), i, _, bad, whole, t, more, turns, room))
      %Equal.sym(V.Ask, V.Question.ask(q, V.Names.of(ns)), V.Ask.goals{Ka.Question.names(q)}, Ka.question_asks(q, ks, ns, hq, hb)) : Found(V.Ask.say(_, i, V.Names.of(ns), bad, whole, t, more, turns, room))
      ask_if(V.Parts.all(Ka.Question.names(q), V.Tried.parts(t)), i, V.Names.of(ns), bad, whole, t, more, turns, room, Ka.Question.names(q), ks, h, {==})
