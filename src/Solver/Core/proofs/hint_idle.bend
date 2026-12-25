import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/valid.bend as Va
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_bare.bend as Ba
import ./checks_end.bend as En
import ./checks_go.bend as Go
import ./checks_run.bend as Ru
import ./checks_state.bend as St
import ./costs_marks.bend as Ma
import ./costs_want.bend as Wa
import ./hint_ask.bend as Ak
import ./hint_same.bend as Sm
import ./solver_adds.bend as Ad
import ./solver_core.bend as Co
import ./solver_rows.bend as Rw
import ./solver_out.bend as O
import ./solver_page.bend as P

# The work ends when nothing is wanted, or with no fuel
# =====================================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Wants() -> Data:
  List<&2, V.Want>

# nothing is wanted for a question of which nothing is told
def Idle(t: V.Tried, +open: Names(), +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: Sm.Qs()) -> Data:
  match t:
    case V.Tried{_, +x, +ps, _, +fs, _, _}:
      {V.Wants.of(qs, names, False{}, x, ps, fs, open, over) == Nil{} : Wants()}

def Ends(w: V.Work, +open: Names(), +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: Sm.Qs()) -> Data:
  match w:
    case V.Work.idle{t}:
      Idle(t, open, names, over, qs)
    case V.Work.run{_, _}:
      Unit

def taken_ends(x: V.Taken, -world: List<&2, Bk.Term>, -at: Sh.Shelf, -ps: List<&2, V.Part>, -ones: Nm.Trie<On.One>, -fs: List<&2, V.Failed>, -g: Nm.Trie<V.Glance>, -open: Names(), -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: Sm.Qs()) -> Ends(V.Work.taken(x, world, at, ps, ones, fs, g), open, names, over, qs):
  match x:
    case V.Taken{_, _}:
      Unit{}

def want_ends(ws: Wants(), +i: S.Instance, +over: Nm.Trie<Bool>, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, -names: Nm.Trie<Bool>, -qs: Sm.Qs(),
  h: {ws == Nil{} : Wants()} -> {V.Wants.of(qs, names, False{}, x, ps, fs, Sl.Instance.open(i), over) == Nil{} : Wants()}) -> Ends(V.Work.want(ws, i, over, world, x, ps, ones, fs, rs, g), Sl.Instance.open(i), names, over, qs):
  match ws:
    case Nil{}:
      h({==})
    case Con{V.Want{+ks, +step}, +rest}:
      +st = Nat.max(step, V.Wants.step(rest))
      taken_ends(V.Runs.best(rs, st, V.Job.pick(V.Job.of(V.Wants.names(Con{V.Want{ks, step}, rest}), st, i, x, ps, ones), u => V.Wants.plain(Con{V.Want{ks, step}, rest}, over), ks, st, i, x, ps, ones), Sl.Instance.open(i)), world, x, ps, ones, fs, g, Sl.Instance.open(i), names, over, qs)

def none_of(ws: Wants(), h: {V.Wants.any(ws) == False{} : Bool}) -> {ws == Nil{} : Wants()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      K.ft({Con{w, rest} == Nil{} : Wants()}, h)

def then_ends(first: Bool, +ws: Wants(), +more: Wants(), +i: S.Instance, +over: Nm.Trie<Bool>, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, -names: Nm.Trie<Bool>, -qs: Sm.Qs(),
  +ew: {V.Wants.of(qs, names, False{}, x, ps, fs, Sl.Instance.open(i), over) == ws : Wants()}, h: {first == False{} : Bool} -> {V.Wants.any(ws) == False{} : Bool}) -> Ends(V.Work.then(first, ws, u => more, i, over, world, x, ps, ones, fs, rs, g), Sl.Instance.open(i), names, over, qs):
  match first:
    case True{}:
      want_ends(ws, i, over, world, x, ps, ones, fs, rs, g, names, qs, e => Equal.trans(Wants(), V.Wants.of(qs, names, False{}, x, ps, fs, Sl.Instance.open(i), over), ws, Nil{}, ew, e))
    case False{}:
      want_ends(more, i, over, world, x, ps, ones, fs, rs, g, names, qs, _ => Equal.trans(Wants(), V.Wants.of(qs, names, False{}, x, ps, fs, Sl.Instance.open(i), over), ws, Nil{}, ew, none_of(ws, h({==}))))

def of_ends(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: Sm.Qs(), +again: Bool) -> Ends(V.Work.of(t, i, names, over, qs, again), Sl.Instance.open(i), names, over, qs):
  match t:
    case V.Tried{+world, +x, +ps, +ones, +fs, +rs, +g}:
      +open = Sl.Instance.open(i)
      +ws = V.Wants.of(qs, names, False{}, x, ps, fs, open, over)
      then_ends(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, V.Wants.of(qs, names, True{}, x, ps, fs, open, over), i, over, world, x, ps, ones, fs, rs, g, names, qs, {==}, e => Wa.none_l(V.Wants.any(ws), Bool.not(again), e))

def pay_ends(r: V.Run, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: Sm.Qs(), +again: Bool) -> Ends(V.Work.pay(r, t, i, names, over, qs, again), Sl.Instance.open(i), names, over, qs):
  match r:
    case V.Run{_, 1n+(1n+_)}:
      Unit{}
    case V.Run{+j, 1n}:
      of_ends(V.Tried.run(j, t), i, names, over, qs, again)
    case V.Run{+j, 0n}:
      of_ends(V.Tried.run(j, t), i, names, over, qs, again)

type Rested<-n: Nat, -t: V.Tried, -open: Names(), -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: Sm.Qs()> is Data:
  Rested.paid{e: {n == 0n : Nat}}
  Rested.idle{h: Idle(t, open, names, over, qs)}

def Rests(w: V.Worked, open: Names(), names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: Sm.Qs()) -> Data:
  match w:
    case V.Worked{n, t}:
      Rested<n, t, open, names, over, qs>

def go_ends(n: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: Sm.Qs(), +again: Bool, h: Ends(w, Sl.Instance.open(i), names, over, qs)) -> Rests(V.Work.go(n, w, i, names, over, qs, again), Sl.Instance.open(i), names, over, qs):
  match n w h:
    case 0n V.Work.idle{t} h:
      Rested.idle{h}
    case 1n+n V.Work.idle{t} h:
      Rested.idle{h}
    case 0n V.Work.run{t, r} _:
      Rested.paid{{==}}
    case 1n+m V.Work.run{+t, +r} _:
      go_ends(m, V.Work.pay(r, t, i, names, over, qs, again), i, names, over, qs, again, pay_ends(r, t, i, names, over, qs, again))

def all_ends(n: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: Sm.Qs(), +again: Bool) -> Rests(V.Work.all(n, t, i, names, over, qs, again), Sl.Instance.open(i), names, over, qs):
  match n:
    case 0n:
      Rested.paid{{==}}
    case 1n+m:
      go_ends(1n+m, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, of_ends(t, i, names, over, qs, again))

# Then something is known of each question
# ----------------------------------------

type Two<-one: Wants(), -rest: Wants()> is Data:
  Two{one: {one == Nil{} : Wants()}, rest: {rest == Nil{} : Wants()}}

def cons_no(-A: Type, -w: V.Want, -ws: Wants(), h: {Con{w, ws} == Nil{} : Wants()}) -> A:
  K.ft(A, Equal.cong(Wants(), Bool, x => V.Wants.any(x), Con{w, ws}, Nil{}, h))

def if_two(done: Bool, -ks: Names(), -step: Nat, -rest: Wants(), h: {V.Want.if(done, ks, step, rest) == Nil{} : Wants()}) -> Two<V.Want.if(done, ks, step, Nil{}), rest>:
  match done:
    case True{}:
      Two{{==}, h}
    case False{}:
      cons_no(Two<[V.Want{ks, step}], rest>, V.Want{ks, step}, rest, h)

def read_two(enough: Bool, near: Bool, +more: Bool, +x: Sh.Shelf, +fs: List<&2, V.Failed>, +ks: Names(), +open: Names(), -rest: Wants(), h: {V.Want.read(enough, near, more, x, fs, ks, open, rest) == Nil{} : Wants()}) -> Two<V.Want.read(enough, near, more, x, fs, ks, open, Nil{}), rest>:
  match enough near:
    case True{} _:
      Two{{==}, h}
    case False{} False{}:
      cons_no(Two<[V.Want{ks, 0n}], rest>, V.Want{ks, 0n}, rest, h)
    case False{} True{}:
      +c = V.Names.part(ks, x)
      if_two(Bool.or(V.Fails.clear(fs, ks, c), V.Fails.are_done(more, fs, ks, c, open)), ks, V.Fails.step(fs, ks, c, open), rest, h)

def look_two(proven: Bool, +more: Bool, +x: Sh.Shelf, +fs: List<&2, V.Failed>, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, -rest: Wants(), h: {V.Want.look(proven, more, x, fs, ks, open, over, rest) == Nil{} : Wants()}) -> Two<V.Want.look(proven, more, x, fs, ks, open, over, Nil{}), rest>:
  match proven:
    case True{}:
      Two{{==}, h}
    case False{}:
      read_two(V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)), V.Fails.near(fs, ks), more, x, fs, ks, open, rest, h)

# where the marks are right
def Right(a: V.Ask, x: Sh.Shelf, open: Names(), over: Nm.Trie<Bool>) -> Data:
  match a:
    case V.Ask.goals{ks}:
      Wa.Marked(ks, x, open, over)
    case _:
      Unit

def goals_two(-world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, -ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, +open: Names(), +over: Nm.Trie<Bool>, -rest: Wants(), +ks: Names(), hm: Wa.Marked(ks, x, open, over),
  h: Two<Go.Wanted(False{}, x, ps, fs, ks, open, over), rest>) -> Sp.And<Wa.Known<x, ps, fs, ks, open>, {rest == Nil{} : Wants()}>:
  match h:
    case Two{a, b}:
      Sp.And{Wa.settled(x, ps, fs, ks, open, over, hm, Wa.which(x, ps, fs, ks, open), a), b}

def ask_two(a: V.Ask, -world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, -ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, +open: Names(), +over: Nm.Trie<Bool>, -rest: Wants(), hm: Right(a, x, open, over),
  h: {V.Want.ask(a, False{}, x, ps, fs, open, over, rest) == Nil{} : Wants()}) -> Sp.And<Sm.Settled(a, open, V.Tried{world, x, ps, ones, fs, rs, g}), {rest == Nil{} : Wants()}>:
  match a:
    case V.Ask.bad{_}:
      Sp.And{Unit{}, h}
    case V.Ask.open{_, _}:
      Sp.And{Unit{}, h}
    case V.Ask.goals{+ks}:
      goals_two(world, x, ps, ones, fs, rs, g, open, over, rest, ks, hm, look_two(V.Parts.all(ks, ps), False{}, x, fs, ks, open, over, rest, h))

def right_if(a: V.Ask, +q: S.Question, +book: List<&2, Bk.Def>, +open: Names(), +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, ea: {V.Question.ask(q, Sp.Names.marked(S.Instance{book, open})) == a : V.Ask}) -> Right(a, x, open, V.Open.over(open, x)):
  match a:
    case V.Ask.bad{_}:
      Unit{}
    case V.Ask.open{_, _}:
      Unit{}
    case V.Ask.goals{+ks}:
      Ma.marked(book, open, w, x, sf, ks, Ru.held_in(D.Defs.fill(book, open, w), x, sf, ks, ks, En.held(book, open, w, x, sf, ks, Ak.book_in(q, S.Instance{book, open}, ks, ea))))

def quiet_next(-world: List<&2, Bk.Term>, -x: Sh.Shelf, -ps: List<&2, V.Part>, -ones: Nm.Trie<On.One>, -fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, -q: S.Question, -rest: Sm.Qs(), -book: List<&2, Bk.Def>, -open: Names(),
  a: Sp.And<Sm.Settled(V.Question.ask(q, Sp.Names.marked(S.Instance{book, open})), open, V.Tried{world, x, ps, ones, fs, rs, g}), {V.Wants.of(rest, Sp.Names.marked(S.Instance{book, open}), False{}, x, ps, fs, open, V.Open.over(open, x)) == Nil{} : Wants()}>,
  go: {V.Wants.of(rest, Sp.Names.marked(S.Instance{book, open}), False{}, x, ps, fs, open, V.Open.over(open, x)) == Nil{} : Wants()} -> Sm.Quiet(rest, S.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g})) -> Sm.Quiet(Con{q, rest}, S.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g}):
  match a:
    case Sp.And{h, e}:
      Sp.And{h, go(e)}

def quiet(-world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, -ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, qs: Sm.Qs(), +book: List<&2, Bk.Def>, +open: Names(), +w: List<&2, Bk.Term>, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>,
  h: {V.Wants.of(qs, Sp.Names.marked(S.Instance{book, open}), False{}, x, ps, fs, open, V.Open.over(open, x)) == Nil{} : Wants()}) -> Sm.Quiet(qs, S.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+q, +rest}:
      +a = V.Question.ask(q, Sp.Names.marked(S.Instance{book, open}))
      quiet_next(world, x, ps, ones, fs, rs, g, q, rest, book, open, ask_two(a, world, x, ps, ones, fs, rs, g, open, V.Open.over(open, x), V.Wants.of(rest, Sp.Names.marked(S.Instance{book, open}), False{}, x, ps, fs, open, V.Open.over(open, x)), right_if(a, q, book, open, w, x, sf, {==}), h),
        e => quiet(world, x, ps, ones, fs, rs, g, rest, book, open, w, sf, e))

def zero_le(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def no_fuel(+n: Nat, +fuel: U32, e: {n == 0n : Nat}) -> {U32.is_zero(U32.min(U32.from_nat(n), fuel)) == True{} : Bool}:
  %Equal.sym(Nat, n, 0n, e) : {U32.is_zero(U32.min(U32.from_nat(_), fuel)) == True{} : Bool}
  +u = U32.min(U32.from_nat(0n), fuel)
  %Va.back(u) : {U32.is_zero(_) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(u), 0n, Ad.paid_n(0n, fuel, zero_le(U32.to_nat(fuel)))) : {U32.is_zero(U32.from_nat(_)) == True{} : Bool}
  {==}

def rest_ends(+n: Nat, t: V.Tried, +i: S.Instance, +fuel: U32, +qs: Sm.Qs(), +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, en: {names == Sp.Names.marked(i) : Nm.Trie<Bool>}, eo: {over == V.Open.over(Sl.Instance.open(i), V.Tried.x(t)) : Nm.Trie<Bool>}, tt: Sp.Tried.Ok(i, t),
  h: Rested<n, t, Sl.Instance.open(i), names, over, qs>) -> Sm.Ended<i, qs, Ba.bare(t), U32.min(U32.from_nat(n), fuel)>:
  match t i tt h:
    case t i _ Rested.paid{e}:
      Sm.Ended.paid{no_fuel(n, fuel, e)}
    case V.Tried{+world, +x, +ps, +ones, +fs, +rs, +g} S.Instance{+book, +open} Sp.Tried.Of{_, +sf, _, _, _, _, _} Rested.idle{h}:
      Sm.Ended.quiet{quiet(world, x, ps, ones, fs, rs, Nm.Trie.empty{}, qs, book, open, world, sf,
        (%eo : {V.Wants.of(qs, Sp.Names.marked(S.Instance{book, open}), False{}, x, ps, fs, open, _) == Nil{} : Wants()}; %en : {V.Wants.of(qs, _, False{}, x, ps, fs, open, over) == Nil{} : Wants()}; h))}

def paid_ends(w: V.Worked, +i: S.Instance, -j: S.Instance, +names: Nm.Trie<Bool>, -bad: List<&2, Sl.Hint>, -whole: Bool, +over: Nm.Trie<Bool>, -more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, +fuel: U32, +qs: Sm.Qs(), r: Sp.Represents(P.Paid.c(V.Paid.of(w, j, names, bad, whole, over, more, turns, fuel)), i),
  h: Rests(w, Sl.Instance.open(i), names, over, qs)) -> Sm.Ended<i, qs, Sm.Core(P.Paid.c(V.Paid.of(w, j, names, bad, whole, over, more, turns, fuel))), P.Paid.fuel(V.Paid.of(w, j, names, bad, whole, over, more, turns, fuel))>:
  match w r:
    case V.Worked{+n, +t} Sp.Compiled.Of{_, en, _, _, _, eo, tt, _, _}:
      rest_ends(n, t, i, fuel, qs, names, over, en, eo, tt, h)

def work_at(+j: S.Instance, +i: S.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +whole: Bool, +over: Nm.Trie<Bool>, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, +qs: Sm.Qs(), +again: Bool, r: Sp.Represents(V.Compiled{j, names, bad, whole, over, t, more, turns}, i),
  r2: Sp.Represents(P.Paid.c(V.Compiled.work(V.Compiled{j, names, bad, whole, over, t, more, turns}, fuel, qs, again)), i)) ->
  Sm.Ended<i, qs, Sm.Core(P.Paid.c(V.Compiled.work(V.Compiled{j, names, bad, whole, over, t, more, turns}, fuel, qs, again))), P.Paid.fuel(V.Compiled.work(V.Compiled{j, names, bad, whole, over, t, more, turns}, fuel, qs, again))>:
  match r:
    case Sp.Compiled.Of{+ei, _, _, _, _, _, _, _, _}:
      +w = V.Work.all(U32.to_nat(fuel), t, j, names, over, qs, again)
      paid_ends(w, i, j, names, bad, whole, over, more, turns, fuel, qs, r2,
        (%ei : Rests(w, Sl.Instance.open(_), names, over, qs); all_ends(U32.to_nat(fuel), t, j, names, over, qs, again)))

def went_r(-i: S.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Sp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

# after the work of the core something is known of each question, or no fuel is left
def work_ends(c: V.Compiled, +i: S.Instance, +fuel: U32, +qs: Sm.Qs(), +again: Bool, +r: Sp.Represents(c, i)) -> Sm.Ended<i, qs, Sm.Core(P.Paid.c(V.Compiled.work(c, fuel, qs, again))), P.Paid.fuel(V.Compiled.work(c, fuel, qs, again))>:
  match c:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns}:
      +c = {V.Compiled{j, names, bad, whole, over, t, more, turns} : V.Compiled}
      work_at(j, i, names, bad, whole, over, t, more, turns, fuel, qs, again, r, went_r(i, c, fuel, P.Paid.c(V.Compiled.work(c, fuel, qs, again)), P.Paid.fuel(V.Compiled.work(c, fuel, qs, again)), Co.core_ok(i, c, r, fuel, qs, again)))
