import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/valid.bend as Va
import ../../spec.bend as D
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
import ../../../Compiler/shared/wasm/num.bend as N
import ./solver_fuel.bend as Fu
import ./conv_parts.bend as Cp
import ./top_nums.bend as Tn
import ./solver_core.bend as Co
import ./solver_work.bend as W
import ./solver_inv.bend as Inv
import ./solver_grow.bend as G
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
    case V.Tried{_, +x, +ps, +ones, +fs, _, _}:
      {V.Wants.of(qs, names, False{}, x, ps, ones, fs, open, over) == Nil{} : Wants()}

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

def want_ends(ws: Wants(), +i: D.Instance, +over: Nm.Trie<Bool>, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, -names: Nm.Trie<Bool>, -qs: Sm.Qs(),
  h: {ws == Nil{} : Wants()} -> {V.Wants.of(qs, names, False{}, x, ps, ones, fs, Sl.Instance.open(i), over) == Nil{} : Wants()}) -> Ends(V.Work.want(ws, i, over, world, x, ps, ones, fs, rs, g), Sl.Instance.open(i), names, over, qs):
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

def then_ends(first: Bool, +ws: Wants(), +more: Wants(), +i: D.Instance, +over: Nm.Trie<Bool>, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, -names: Nm.Trie<Bool>, -qs: Sm.Qs(),
  +ew: {V.Wants.of(qs, names, False{}, x, ps, ones, fs, Sl.Instance.open(i), over) == ws : Wants()}, h: {first == False{} : Bool} -> {V.Wants.any(ws) == False{} : Bool}) -> Ends(V.Work.then(first, ws, u => more, i, over, world, x, ps, ones, fs, rs, g), Sl.Instance.open(i), names, over, qs):
  match first:
    case True{}:
      want_ends(ws, i, over, world, x, ps, ones, fs, rs, g, names, qs, e => Equal.trans(Wants(), V.Wants.of(qs, names, False{}, x, ps, ones, fs, Sl.Instance.open(i), over), ws, Nil{}, ew, e))
    case False{}:
      want_ends(more, i, over, world, x, ps, ones, fs, rs, g, names, qs, _ => Equal.trans(Wants(), V.Wants.of(qs, names, False{}, x, ps, ones, fs, Sl.Instance.open(i), over), ws, Nil{}, ew, none_of(ws, h({==}))))

def of_ends(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: Sm.Qs(), +again: Bool) -> Ends(V.Work.of(t, i, names, over, qs, again), Sl.Instance.open(i), names, over, qs):
  match t:
    case V.Tried{+world, +x, +ps, +ones, +fs, +rs, +g}:
      +open = Sl.Instance.open(i)
      +ws = V.Wants.of(qs, names, False{}, x, ps, ones, fs, open, over)
      then_ends(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, V.Wants.of(qs, names, True{}, x, ps, ones, fs, open, over), i, over, world, x, ps, ones, fs, rs, g, names, qs, {==}, e => Wa.none_l(V.Wants.any(ws), Bool.not(again), e))

type Rested<-n: Nat, -t: V.Tried, -open: Names(), -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: Sm.Qs()> is Data:
  Rested.paid{e: {n == 0n : Nat}}
  Rested.idle{h: Idle(t, open, names, over, qs)}

def Rests(w: V.Worked, open: Names(), names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: Sm.Qs()) -> Data:
  match w:
    case V.Worked{n, t}:
      Rested<n, t, open, names, over, qs>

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

def goals_two(-world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, +open: Names(), +over: Nm.Trie<Bool>, -rest: Wants(), +ks: Names(), hm: Wa.Marked(ks, x, open, over),
  h: Two<Go.Wanted(False{}, x, ps, ones, fs, ks, open, over), rest>) -> Sp.And<Wa.Known<x, ps, ones, fs, ks, open>, {rest == Nil{} : Wants()}>:
  match h:
    case Two{a, b}:
      Sp.And{Wa.settled(x, ps, ones, fs, ks, open, over, hm, Wa.which(x, ps, ones, fs, ks, open), a), b}

def ask_two(a: V.Ask, -world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, +open: Names(), +over: Nm.Trie<Bool>, -rest: Wants(), hm: Right(a, x, open, over),
  h: {V.Want.ask(a, False{}, x, ps, ones, fs, open, over, rest) == Nil{} : Wants()}) -> Sp.And<Sm.Settled(a, open, V.Tried{world, x, ps, ones, fs, rs, g}), {rest == Nil{} : Wants()}>:
  match a:
    case V.Ask.bad{_}:
      Sp.And{Unit{}, h}
    case V.Ask.open{_, _}:
      Sp.And{Unit{}, h}
    case V.Ask.goals{+ks}:
      goals_two(world, x, ps, ones, fs, rs, g, open, over, rest, ks, hm, look_two(V.Known.all(ks, ps, ones), False{}, x, fs, ks, open, over, rest, h))

def right_if(a: V.Ask, +q: D.Question, +book: List<&2, Bk.Def>, +open: Names(), +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, ea: {V.Question.ask(q, Sp.Names.marked(D.Instance{book, open})) == a : V.Ask}) -> Right(a, x, open, V.Open.over(open, x)):
  match a:
    case V.Ask.bad{_}:
      Unit{}
    case V.Ask.open{_, _}:
      Unit{}
    case V.Ask.goals{+ks}:
      Ma.marked(book, open, w, x, sf, ks, Ru.held_in(D.Defs.fill(book, open, w), x, sf, ks, ks, En.held(book, open, w, x, sf, ks, Ak.book_in(q, D.Instance{book, open}, ks, ea))))

def quiet_next(-world: List<&2, Bk.Term>, -x: Sh.Shelf, -ps: List<&2, V.Part>, -ones: Nm.Trie<On.One>, -fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, -q: D.Question, -rest: Sm.Qs(), -book: List<&2, Bk.Def>, -open: Names(),
  a: Sp.And<Sm.Settled(V.Question.ask(q, Sp.Names.marked(D.Instance{book, open})), open, V.Tried{world, x, ps, ones, fs, rs, g}), {V.Wants.of(rest, Sp.Names.marked(D.Instance{book, open}), False{}, x, ps, ones, fs, open, V.Open.over(open, x)) == Nil{} : Wants()}>,
  go: {V.Wants.of(rest, Sp.Names.marked(D.Instance{book, open}), False{}, x, ps, ones, fs, open, V.Open.over(open, x)) == Nil{} : Wants()} -> Sm.Quiet(rest, D.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g})) -> Sm.Quiet(Con{q, rest}, D.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g}):
  match a:
    case Sp.And{h, e}:
      Sp.And{h, go(e)}

def quiet(-world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, qs: Sm.Qs(), +book: List<&2, Bk.Def>, +open: Names(), +w: List<&2, Bk.Term>, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>,
  h: {V.Wants.of(qs, Sp.Names.marked(D.Instance{book, open}), False{}, x, ps, ones, fs, open, V.Open.over(open, x)) == Nil{} : Wants()}) -> Sm.Quiet(qs, D.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+q, +rest}:
      +a = V.Question.ask(q, Sp.Names.marked(D.Instance{book, open}))
      quiet_next(world, x, ps, ones, fs, rs, g, q, rest, book, open, ask_two(a, world, x, ps, ones, fs, rs, g, open, V.Open.over(open, x), V.Wants.of(rest, Sp.Names.marked(D.Instance{book, open}), False{}, x, ps, ones, fs, open, V.Open.over(open, x)), right_if(a, q, book, open, w, x, sf, {==}), h),
        e => quiet(world, x, ps, ones, fs, rs, g, rest, book, open, w, sf, e))

def zero_le(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# n units of fuel a are paid in full
def paid_n(+n: Nat, +a: U32, +h: {Nat.is_le(n, U32.to_nat(a)) == True{} : Bool}) -> {U32.to_nat(U32.min(U32.from_nat(n), a)) == n : Nat}:
  +e : {U32.to_nat(U32.from_nat(n)) == n : Nat} = Tn.nat_u(n, N.fits.le(32n, n, U32.to_nat(a), h, Fu.lit.fits(a)))
  Equal.trans(Nat, U32.to_nat(U32.min(U32.from_nat(n), a)), Nat.min(U32.to_nat(U32.from_nat(n)), U32.to_nat(a)), n, Cp.min_to(U32.from_nat(n), a),
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, e) : {Nat.min(_, U32.to_nat(a)) == n : Nat}; Cp.nmin_lt(n, U32.to_nat(a), h)))

def no_fuel(+n: Nat, +fuel: U32, e: {n == 0n : Nat}) -> {U32.is_zero(U32.min(U32.from_nat(n), fuel)) == True{} : Bool}:
  %Equal.sym(Nat, n, 0n, e) : {U32.is_zero(U32.min(U32.from_nat(_), fuel)) == True{} : Bool}
  +u = U32.min(U32.from_nat(0n), fuel)
  %Va.back(u) : {U32.is_zero(_) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(u), 0n, paid_n(0n, fuel, zero_le(U32.to_nat(fuel)))) : {U32.is_zero(U32.from_nat(_)) == True{} : Bool}
  {==}

def rest_ends(+n: Nat, t: V.Tried, +i: D.Instance, +fuel: U32, +qs: Sm.Qs(), +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, en: {names == Sp.Names.marked(i) : Nm.Trie<Bool>}, eo: {over == V.Open.over(Sl.Instance.open(i), V.Tried.x(t)) : Nm.Trie<Bool>}, tt: Sp.Tried.Ok(i, t),
  h: Rested<n, t, Sl.Instance.open(i), names, over, qs>) -> Sm.Ended<i, qs, Ba.bare(t), U32.min(U32.from_nat(n), fuel)>:
  match t i tt h:
    case t i _ Rested.paid{e}:
      Sm.Ended.paid{no_fuel(n, fuel, e)}
    case V.Tried{+world, +x, +ps, +ones, +fs, +rs, +g} D.Instance{+book, +open} Sp.Tried.Of{_, +sf, _, _, _, _, _} Rested.idle{h}:
      Sm.Ended.quiet{quiet(world, x, ps, ones, fs, rs, Nm.Trie.empty{}, qs, book, open, world, sf,
        (%eo : {V.Wants.of(qs, Sp.Names.marked(D.Instance{book, open}), False{}, x, ps, ones, fs, open, _) == Nil{} : Wants()}; %en : {V.Wants.of(qs, _, False{}, x, ps, ones, fs, open, over) == Nil{} : Wants()}; h))}

# the page after the work y: what Co.paid says of it, and something is known of each question, or no fuel is left
def paid(y: V.Worked & V.Stay, +i: D.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, +qs: Sm.Qs(), +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), +ok: W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)), g: G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))>,
  hs: Sp.Stay.Ok(Pair.snd(V.Worked, V.Stay, y), Sp.Stay.book(i)), hr: Rests(Pair.fst(V.Worked, V.Stay, y), Sl.Instance.open(i), Sp.Names.marked(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), qs), -R: V.Paid & V.Stay -> Type,
  k: Sm.Goes(i, qs, Co.At(i, t, more, turns), fuel, R)) ->
  R(V.Paid.of(y, i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), more, turns, fuel)):
  match y ok g hr:
    case (V.Worked{+n, +u}, st) +ok G.Grows{+ew, +ex, ps, cl, gh, kn} hr:
      +open = Sl.Instance.open(i)
      +over = V.Open.over(open, V.Tried.x(t))
      +eo = Equal.cong(Sh.Shelf, Nm.Trie<Bool>, x => V.Open.over(open, x), V.Tried.x(t), V.Tried.x(u), Equal.sym(Sh.Shelf, V.Tried.x(u), V.Tried.x(t), ex))
      (Co.paid((V.Worked{n, u}, st), i, t, more, turns, fuel, eg, tt, ts, us, ok, G.Grows{ew, ex, ps, cl, gh, kn}, hs,
        y2 => Sm.Ended<i, qs, Sm.Core(P.Paid.c(Pair.fst(V.Paid, V.Stay, y2))), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, y2))> -> R(y2),
        y2 => w => s2 => e => k(y2, w, s2, e)))(rest_ends(n, u, i, fuel, qs, Sp.Names.marked(i), over, {==}, eo, ok, hr))

# the work of the core from Co.At, with the core that stays; it ends when nothing is wanted, or with no fuel
def work_at(+i: D.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, +qs: Sm.Qs(), +again: Bool, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), st: V.Stay, hs: Sp.Stay.Ok(st, Sp.Stay.book(i)), -R: V.Paid & V.Stay -> Type, k: Sm.Goes(i, qs, Co.At(i, t, more, turns), fuel, R)) ->
  R(V.Compiled.work(Co.At(i, t, more, turns), fuel, qs, again, st)):
  +names = Sp.Names.marked(i)
  +over = V.Open.over(Sl.Instance.open(i), V.Tried.x(t))
  Inv.all_with(~j => ns => ov => q => w => Ends(w, Sl.Instance.open(j), ns, ov, q), ~j => ns => ov => q => w => Rests(w, Sl.Instance.open(j), ns, ov, q),
    ~j => ns => ov => q => ag => u => of_ends(u, j, ns, ov, q, ag), ~j => ns => ov => q => u => r => Unit{}, ~j => ns => ov => q => u => Rested.paid{{==}}, ~j => ns => ov => q => n => u => h => Rested.idle{h},
    U32.to_nat(fuel), t, i, names, over, qs, again, Co.Fits(i), st, tt, hs, {==}, eg,
    y => R(V.Paid.of(y, i, names, Co.Bad(i), Co.Whole(i), over, more, turns, fuel)),
    y => ok => g => hs2 => hr => paid(y, i, t, more, turns, fuel, qs, eg, tt, ts, us, ok, g, hs2, hr, R, k))

def Goal(+i: D.Instance, +fuel: U32, +qs: Sm.Qs(), +again: Bool, st: V.Stay, -R: V.Paid & V.Stay -> Type, +c: V.Compiled) -> Type:
  Sm.Goes(i, qs, c, fuel, R) -> R(V.Compiled.work(c, fuel, qs, again, st))

# after the work of the core something is known of each question, or no fuel is left: k gets the work with that, what
# the compiled instance after it says, and the core that stays after it
def work_ends(c: V.Compiled, +i: D.Instance, +fuel: U32, +qs: Sm.Qs(), +again: Bool, st: V.Stay, r: Sp.Represents(c, i), hs: Sp.Stay.Ok(st, Sp.Stay.book(i)), -R: V.Paid & V.Stay -> Type, k: Sm.Goes(i, qs, c, fuel, R)) ->
  R(V.Compiled.work(c, fuel, qs, again, st)):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, +eg, ew, eo, +tt, ts, us}:
      +m = Sp.Names.marked(i)
      go : Goal(i, fuel, qs, again, st, R, V.Compiled{j, names, bad, whole, over, t, more, turns}) = (%Equal.sym(D.Instance, j, i, ei) : Goal(i, fuel, qs, again, st, R, V.Compiled{_, names, bad, whole, over, t, more, turns})
        %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Sl.Instance.book(i), names), eb) : Goal(i, fuel, qs, again, st, R, V.Compiled{i, names, _, whole, over, t, more, turns})
        %Equal.sym(Bool, whole, V.Names.marked(Sl.Instance.open(i), names), ew) : Goal(i, fuel, qs, again, st, R, V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), _, over, t, more, turns})
        %Equal.sym(Nm.Trie<Bool>, over, V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), eo) : Goal(i, fuel, qs, again, st, R, V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), V.Names.marked(Sl.Instance.open(i), names), _, t, more, turns})
        %Equal.sym(Nm.Trie<Bool>, names, m, en) : Goal(i, fuel, qs, again, st, R, V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t, more, turns})
        k2 => work_at(i, t, more, turns, fuel, qs, again, eg, tt, ts, us, st, hs, R, k2))
      go(k)
