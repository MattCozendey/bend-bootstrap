import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/access.bend as A
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_grow.bend as G
import ./part_piece.bend as Pc
import ./solver_check.bend as Ck
import ./solver_run.bend as R
import ./solver_whole.bend as Wh

# All work keeps what the compiled instance holds
# ===============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def World() -> Data:
  List<&2, Bk.Term>

# the names of the instance, each with whether it is there twice
def Marked(i: S.Instance) -> Nm.Trie<Bool>:
  V.Names.of(Sl.Defs.names(Old.Instance.book(i)))

# the defs that the names rest on
def Book(asked: Names(), +i: S.Instance, +world: World()) -> List<&2, Bk.Def>:
  V.Part.book(V.Names.part(asked, i, world), i, world)

# What the core said of a part
# ----------------------------

def core_said(+big: Bool, +ds: List<&2, Bk.Def>) -> R.Heard.Ok(ds, V.Core.heard(V.Sizes.of(big, ds), ds)):
  R.core_heard(V.Sizes.of(big, ds), ds, Wh.whole_read(V.Sizes.of(big, ds), ds))

def accepted_of(-ds: List<&2, Bk.Def>, -why: List<&2, V.Why>, h: R.Heard.Of<ds, why, True{}>) -> Sp.Accepted(ds):
  match h:
    case R.Heard.Of{_, ec}:
      ec

def accepted(+asked: Names(), +big: Bool, +i: S.Instance, +world: World(), -why: List<&2, V.Why>, -gave_up: Bool,
  eh: {V.Part.heard(V.Names.part(asked, i, world), big, i, world) == V.Heard{why, True{}, gave_up} : V.Heard}) -> Sp.Accepted(Book(asked, i, world)):
  accepted_of(Book(asked, i, world), why,
    (%eh : R.Heard.Ok(Book(asked, i, world), _)
    core_said(big, Book(asked, i, world))))

def own(+asked: Names(), +i: S.Instance, +world: World(), acc: Sp.Accepted(Book(asked, i, world))) -> Sp.Piece<Sp.Part.ks(V.Names.part(asked, i, world)), Book(asked, i, world)>:
  +ks = Sp.Part.ks(V.Names.part(asked, i, world))
  +e : {Book(asked, i, world) == D.Defs.keep(D.Instance.fill(i, world), ks) : List<&2, Bk.Def>} = Ck.part_keep(D.Instance.fill(i, world), ks)
  %Equal.sym(List<&2, Bk.Def>, Book(asked, i, world), D.Defs.keep(D.Instance.fill(i, world), ks), e) : Sp.Piece<ks, _>
  Pc.own(D.Instance.fill(i, world), ks, (%e : Sp.Accepted(_); acc))

def fails_add(fs: List<&2, V.Failed>, -f: V.Failed, -P: V.Failed -> Data, e: Sp.Every(V.Failed, fs, P), p: P(f)) -> Sp.Every(V.Failed, V.Fails.add(fs, f), P):
  match fs e:
    case Nil{} _:
      Sp.And{p, Unit{}}
    case Con{x, rest} Sp.And{px, e}:
      Sp.And{px, fails_add(rest, f, P, e, p)}

def heard_ok(x: V.Heard, +big: Bool, +asked: Names(), +i: S.Instance, t: V.Tried,
  eh: {V.Part.heard(V.Names.part(asked, i, V.Tried.world(t)), big, i, V.Tried.world(t)) == x : V.Heard}, h: Sp.Tried.Ok(i, t)) ->
  Sp.Tried.Ok(i, V.Tried.heard(x, big, asked, V.Names.part(asked, i, V.Tried.world(t)), Book(asked, i, V.Tried.world(t)), i, Marked(i), t)):
  match x t h:
    case V.Heard{why, True{}, gave_up} V.Tried{+world, parts, fails, runs} Sp.Tried.Of{en, ps, fs, rs}:
      Sp.Tried.Of{en, Sp.And{Sp.And{{==}, own(asked, i, world, accepted(asked, big, i, world, why, gave_up, eh))}, ps}, fs, rs}
    case V.Heard{+why, False{}, +gave_up} V.Tried{+world, parts, fails, runs} Sp.Tried.Of{en, ps, fs, rs}:
      Sp.Tried.Of{
        en, ps,
        fails_add(fails, V.Failed.of(asked, Bool.or(big, Bool.not(gave_up)), V.Names.part(asked, i, world), Book(asked, i, world), i, Marked(i), why), f => Sp.Failed.Ok(i, world, f), fs,
          Sp.Failed.Of{big, why, gave_up, eh, {==}}),
        rs}

def run_ok(+asked: Names(), +p: V.Part, +big: Bool, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, en: {names == Marked(i) : Nm.Trie<Bool>},
  ep: {p == V.Names.part(asked, i, V.Tried.world(t)) : V.Part}, h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.run(asked, p, big, t, i, names)):
  %Equal.sym(V.Part, p, V.Names.part(asked, i, V.Tried.world(t)), ep) : Sp.Tried.Ok(i, V.Tried.run(asked, _, big, t, i, names))
  %Equal.sym(Nm.Trie<Bool>, names, Marked(i), en) : Sp.Tried.Ok(i, V.Tried.run(asked, V.Names.part(asked, i, V.Tried.world(t)), big, t, i, _))
  heard_ok(V.Part.heard(V.Names.part(asked, i, V.Tried.world(t)), big, i, V.Tried.world(t)), big, asked, i, t, {==}, h)

# One unit after the other
# ------------------------

def Work.Ok(+i: S.Instance, w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Sp.Tried.Ok(i, t)
    case V.Work.run{+t, r}:
      Sp.And<Sp.Tried.Ok(i, t), Sp.Run.Ok(i, V.Tried.world(t), r)>

def Runs.Ok(+i: S.Instance, +world: World(), runs: List<&2, V.Run>) -> Data:
  Sp.Every(V.Run, runs, r => Sp.Run.Ok(i, world, r))

def Taken.Ok(+i: S.Instance, +world: World(), x: V.Taken) -> Data:
  match x:
    case V.Taken{r, runs}:
      Sp.And<Sp.Run.Ok(i, world, r), Runs.Ok(i, world, runs)>

def taken_if(is_it: Bool, -i: S.Instance, -world: World(), -r: V.Run, -runs: List<&2, V.Run>, rest: V.Taken, pr: Sp.Run.Ok(i, world, r), ps: Runs.Ok(i, world, runs), h: Taken.Ok(i, world, rest)) ->
  Taken.Ok(i, world, V.Taken.if(is_it, r, runs, rest)):
  match is_it rest h:
    case True{} _ _:
      Sp.And{pr, ps}
    case False{} V.Taken{s, more} Sp.And{a, b}:
      Sp.And{a, Sp.And{pr, b}}

def take(runs: List<&2, V.Run>, +ks: Names(), +new: V.Run, -i: S.Instance, -world: World(), h: Runs.Ok(i, world, runs), n: Sp.Run.Ok(i, world, new)) -> Taken.Ok(i, world, V.Runs.take(runs, ks, new)):
  match runs h:
    case Nil{} _:
      Sp.And{n, Unit{}}
    case Con{+r, +rest} Sp.And{pr, +ps}:
      taken_if(V.Run.is_for(r, ks), i, world, r, rest, V.Runs.take(rest, ks, new), pr, ps, take(rest, ks, new, i, world, ps, n))

def taken(x: V.Taken, -i: S.Instance, -world: World(), -parts: List<&2, V.Part>, -fails: List<&2, V.Failed>, en: {List.length(&2, Bk.Term, world) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat},
  ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p)), fs: Sp.Every(V.Failed, fails, f => Sp.Failed.Ok(i, world, f)), h: Taken.Ok(i, world, x)) -> Work.Ok(i, V.Work.taken(x, world, parts, fails)):
  match x h:
    case V.Taken{r, runs} Sp.And{a, b}:
      Sp.And{Sp.Tried.Of{en, ps, fs, b}, a}

def run_new(+ks: Names(), +fails: List<&2, V.Failed>, +i: S.Instance, +world: World()) -> Sp.Run.Ok(i, world, V.Run.new(ks, fails, i, world)):
  Sp.And{{==}, A.fits.u32(U32.from_nat(V.Part.size(V.Names.part(ks, i, world))))}

def want(ks: Names(), +i: S.Instance, +world: World(), -parts: List<&2, V.Part>, +fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, h: Sp.Tried.Of<i, world, parts, fails, runs>) ->
  Work.Ok(i, V.Work.want(ks, i, world, parts, fails, runs)):
  match ks h:
    case Nil{} h:
      h
    case Con{+k, +rest} Sp.Tried.Of{en, ps, fs, rs}:
      taken(V.Runs.take(runs, Con{k, rest}, V.Run.new(Con{k, rest}, fails, i, world)), i, world, parts, fails, en, ps, fs,
        take(runs, Con{k, rest}, V.Run.new(Con{k, rest}, fails, i, world), i, world, rs, run_new(Con{k, rest}, fails, i, world)))

def work_of(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, h: Sp.Tried.Ok(i, t)) -> Work.Ok(i, V.Work.of(t, i, names, qs, again)):
  match t h:
    case V.Tried{+world, +parts, +fails, +runs} h:
      want(V.Want.of(again, qs, names, parts, fails), i, world, parts, fails, runs, h)

def pay(r: V.Run, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, en: {names == Marked(i) : Nm.Trie<Bool>}, h: Sp.Tried.Ok(i, t), hr: Sp.Run.Ok(i, V.Tried.world(t), r)) ->
  Work.Ok(i, V.Work.pay(r, t, i, names, qs, again)):
  match r hr:
    case V.Run{+asked, p, big, 1n+(1n+left)} Sp.And{ep, fits}:
      Sp.And{h, Sp.And{ep, N.fits.pred(32n, 1n+left, fits)}}
    case V.Run{+asked, +p, +big, 1n} Sp.And{ep, _}:
      work_of(V.Tried.run(asked, p, big, t, i, names), i, names, qs, again, run_ok(asked, p, big, t, i, names, en, ep, h))
    case V.Run{+asked, +p, +big, 0n} Sp.And{ep, _}:
      work_of(V.Tried.run(asked, p, big, t, i, names), i, names, qs, again, run_ok(asked, p, big, t, i, names, en, ep, h))

def wait(t: V.Tried, -r: V.Run, -i: S.Instance, h: Sp.Tried.Ok(i, t), hr: Sp.Run.Ok(i, V.Tried.world(t), r)) -> Sp.Tried.Ok(i, V.Tried.wait(t, r)):
  match t h:
    case V.Tried{world, parts, fails, runs} Sp.Tried.Of{en, ps, fs, rs}:
      Sp.Tried.Of{en, ps, fs, Sp.And{hr, rs}}

def Worked.Ok(-i: S.Instance, x: V.Worked) -> Data:
  match x:
    case V.Worked{_, t}:
      Sp.Tried.Ok(i, t)

def go(n: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +en: {names == Marked(i) : Nm.Trie<Bool>}, h: Work.Ok(i, w)) ->
  Worked.Ok(i, V.Work.go(n, w, i, names, qs, again)):
  match n w h:
    case n V.Work.idle{t} h:
      h
    case 0n V.Work.run{+t, r} Sp.And{h, hr}:
      wait(t, r, i, h, hr)
    case 1n+m V.Work.run{+t, +r} Sp.And{h, hr}:
      go(m, V.Work.pay(r, t, i, names, qs, again), i, names, qs, again, en, pay(r, t, i, names, qs, again, en, h, hr))

def all(n: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +en: {names == Marked(i) : Nm.Trie<Bool>}, h: Sp.Tried.Ok(i, t)) ->
  Worked.Ok(i, V.Work.all(n, t, i, names, qs, again)):
  match n:
    case 0n:
      h
    case 1n+m:
      go(1n+m, V.Work.of(t, i, names, qs, again), i, names, qs, again, en, work_of(t, i, names, qs, again, h))

# The compiled instance
# ---------------------

def Paid.Ok(+i: S.Instance, x: V.Paid) -> Data:
  match x:
    case V.Paid{c, _}:
      Sp.Represents(c, i)

def paid_of(x: V.Worked, -i: S.Instance, -names: Nm.Trie<Bool>, -whole: Bool, -more: List<&2, V.Tried>, -fuel: U32, en: {names == Marked(i) : Nm.Trie<Bool>}, ew: {whole == V.Names.marked(Sl.Instance.open(i), names) : Bool},
  eg: {V.Tried.world(G.Worked.t(x)) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : World()}, ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), h: Worked.Ok(i, x)) -> Paid.Ok(i, V.Paid.of(x, i, names, whole, more, fuel)):
  match x:
    case V.Worked{n, t}:
      Sp.Compiled.Of{{==}, en, eg, ew, h, ts}

# all work keeps what the compiled instance holds
def keeps(c: V.Compiled, +fuel: U32, +qs: List<&2, S.Question>, +again: Bool, +i: S.Instance, h: Sp.Represents(c, i)) -> Paid.Ok(i, V.Compiled.work(c, fuel, qs, again)):
  match c h:
    case V.Compiled{+j, +names, whole, +t, more} Sp.Compiled.Of{ei, +en, eg, ew, tt, ts}:
      %Equal.sym(S.Instance, j, i, ei) : Paid.Ok(i, V.Paid.of(V.Work.all(U32.to_nat(fuel), t, _, names, qs, again), _, names, whole, more, fuel))
      paid_of(V.Work.all(U32.to_nat(fuel), t, i, names, qs, again), i, names, whole, more, fuel, en, ew,
        Equal.trans(World(), V.Tried.world(G.Worked.t(V.Work.all(U32.to_nat(fuel), t, i, names, qs, again))), V.Tried.world(t), V.World.given(Sl.Instance.open(i), Old.Instance.book(i)),
          G.Grows.world(t, G.Worked.t(V.Work.all(U32.to_nat(fuel), t, i, names, qs, again)), G.all(U32.to_nat(fuel), t, i, names, qs, again)), eg),
        ts, all(U32.to_nat(fuel), t, i, names, qs, again, en, tt))

def given_length(open: Names(), +ds: List<&2, Bk.Def>) -> {List.length(&2, Bk.Term, V.World.given(open, ds)) == List.length(&2, List<&2, Word(8n)>, open) : Nat}:
  match open:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bk.Term, V.World.given(rest, ds)), List.length(&2, List<&2, Word(8n)>, rest), given_length(rest, ds))

def tried_new(i: S.Instance) -> Sp.Tried.Ok(i, V.Instance.tried(i)):
  match i:
    case S.Instance{+ds, open}:
      Sp.Tried.Of{given_length(open, ds), Unit{}, Unit{}, Unit{}}

def given_world(i: S.Instance) -> {V.Tried.world(V.Instance.tried(i)) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : World()}:
  match i:
    case S.Instance{_, _}:
      {==}

# a new compiled instance
def compiled(+i: S.Instance) -> Sp.Represents(V.Compiled.of(i), i):
  Sp.Compiled.Of{{==}, {==}, given_world(i), {==}, tried_new(i), Unit{}}
