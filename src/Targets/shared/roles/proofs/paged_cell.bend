# Right with new answers in each step is right with those of the start
# ====================================================================
#
# LEMMA goes.cell: a role that is right on Paged (paged.bend) is right on Cell of state.bend, with any answers of the host from the start on.
# So a proof on Paged is enough for the targets that know their answers at the start, and for those that do not.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../target.bend as T
import ../../outcome.bend as Oc
import ../../reach.bend as R
import ../../../Pair/Model/host.bend as H
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ./state.bend as St
import ./goes_map.bend as G
import ./goes_slot.bend as Gs
import ./paged.bend as Pg

# x and y are the same but for the answers
def Same(+x: St.Cell, +y: St.Cell) -> Data:
  Sigma<&2, &2, Nt.Program, p => Sigma<&2, &2, List<&2, Nt.Wd>, m => Sigma<&2, &2, List<&2, Nt.Wd>, gs => Sigma<&2, &2, Nat, pages => Sigma<&2, &2, Nat, max => Sigma<&2, &2, List<&2, Bool>, oks => Sigma<&2, &2, List<&2, Bool>, as =>
    K.P2({x == St.Cell{p, Nt.State{m, gs, pages, max, oks}} : St.Cell}, {y == St.Cell{p, Nt.State{m, gs, pages, max, as}} : St.Cell})>>>>>>>

def Rel(on: Bool, due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: St.Cell, +y: St.Cell) -> Data:
  K.P2({fx == fy : Nat}, Same(x, y))

def next.same(+fx: Nat, +fy: Nat, +e: {fx == fy : Nat}, +long: Nat, +due: Bool, +p: Nt.Program, s: Nt.State) -> Rel(True{}, due, fx, fy, long, St.Cell{p, s}, St.Cell{p, s}):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      (e, (p, (m, (gs, (pages, (max, (oks, (oks, ({==}, {==})))))))))

def pulse.same(+fx: Nat, +fy: Nat, +e: {fx == fy : Nat}, +long: Nat, +due: Bool, t: Nt.Turn, +p: Nt.Program, +s: Nt.State) ->
  G.Pulse.same(St.Cell, St.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, St.Turn.pulse(t, St.Cell{p, s}), St.Turn.pulse(t, St.Cell{p, s})):
  match t:
    case Nt.Turn.ask{+bs, +z}:
      ({==}, next.same(fx, fy, e, long, due, p, z))
    case Nt.Turn.halt{_}:
      Inr{Inl{{==}}}
    case Nt.Turn.memory{}:
      Inr{Inl{{==}}}
    case Nt.Turn.none{}:
      Inr{Inl{{==}}}
    case Nt.Turn.trap{}:
      Inr{Inl{{==}}}
    case Nt.Turn.more{}:
      Inr{Inl{{==}}}
    case Nt.Turn.wrong{}:
      Unit{}

def Owes(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +bs: T.Bytes(), +y: St.Cell, +live: H.Live, +mapped: Bool, +f: Nat, +x: St.Cell) -> Type:
  Gs.Step(St.Cell, St.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, fy, long, most, Ro.size(bs), k => g => Pg.drive(Gs.Slot(k), False{}, g, y, bs), St.Cell.drive(live, mapped, f, x, bs))

def step(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: St.Cell, +y: St.Cell, w: Rel(True{}, due, fx, fy, long, x, y), +live: H.Live, +mapped: Bool, +f: Nat, +bs: T.Bytes(), +most: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(bs))) -> Owes(due, fx, fy, long, most, bs, y, live, mapped, f, x):
  (+e, (+p, (+m, (+gs, (+pages, (+max, (+oks, (+as, (+ex, +ey))))))))) = w
  %Equal.sym(St.Cell, x, St.Cell{p, Nt.State{m, gs, pages, max, oks}}, ex) : Owes(due, fx, fy, long, most, bs, y, live, mapped, f, _)
  %Equal.sym(St.Cell, y, St.Cell{p, Nt.State{m, gs, pages, max, as}}, ey) : Owes(due, fx, fy, long, most, bs, _, live, mapped, f, St.Cell{p, Nt.State{m, gs, pages, max, oks}})
  (Pg.slot(oks), (f, ((%e : Ro.Due.is_met(Ro.Due{due, _, long, most}, f, Ro.size(bs)); met),
    %Equal.sym(List<&2, Bool>, Pg.Answers(Pg.slot(oks)), oks, Pg.named(oks)) : G.Pulse.same(St.Cell, St.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due,
      St.Turn.pulse(Nt.Program.turn(f, p, bs, Nt.State{m, gs, pages, max, _}), St.Cell{p, Nt.State{m, gs, pages, max, _}}), St.Turn.pulse(Nt.Program.turn(f, p, bs, Nt.State{m, gs, pages, max, oks}), St.Cell{p, Nt.State{m, gs, pages, max, oks}}));
    pulse.same(fx, fy, e, long, due, Nt.Program.turn(f, p, bs, Nt.State{m, gs, pages, max, oks}), p, Nt.State{m, gs, pages, max, oks}))))

def reads(+x: St.Cell, +y: St.Cell, h: Same(x, y), +a: Nat, +n: Nat, +bs: T.Bytes(), e: {Pg.look(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Pg.look(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  (+p, (+m, (+gs, (+pages, (+max, (+oks, (+as, (+ex, +ey)))))))) = h
  %Equal.sym(St.Cell, x, St.Cell{p, Nt.State{m, gs, pages, max, oks}}, ex) : {Pg.look(_, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}
  (%ey : {Pg.look(_, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}; e)

def reads.of(~look: St.Cell -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~same: @+x: St.Cell -> @+a: Nat -> @+n: Nat -> {look(x)(a)(n) == Pg.look(x, a, n) : Maybe<&2, T.Bytes()>}, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: St.Cell, +y: St.Cell, w: Rel(True{}, due, fx, fy, long, x, y), +a: Nat, +n: Nat, +bs: T.Bytes(), e: {Pg.look(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {look(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  (_, h) = w
  Equal.trans(Maybe<&2, T.Bytes()>, look(x)(a)(n), Pg.look(x, a, n), Some{bs}, same(x)(a)(n), reads(x, y, h, a, n, bs, e))

# LEMMA: what Cell of state.bend reads is what Paged reads
def read.look(x: St.Cell, +a: Nat, +n: Nat) -> {St.Cell.read(x, a, n) == Pg.look(x, a, n) : Maybe<&2, T.Bytes()>}:
  match x:
    case St.Cell{_, Nt.State{_, _, _, _, _}}:
      {==}

# LEMMA. look: any def that reads as Paged does
def goes.cell(~look: St.Cell -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~same: @+x: St.Cell -> @+a: Nat -> @+n: Nat -> {look(x)(a)(n) == Pg.look(x, a, n) : Maybe<&2, T.Bytes()>},
  +n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +p: Nt.Program, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +t: Ro.Talk,
  h: Ro.Role.goes(~St.Cell, ~Pg.look, ~Pg.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fuel, long, most}, ns, St.Cell{p, Nt.State{m, gs, pages, max, Nil{}}}, t)) ->
  Ro.Role.goes(~St.Cell, ~look, ~St.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fuel, long, most}, ns, St.Cell{p, Nt.State{m, gs, pages, max, oks}}, t):
  Gs.goes.slot(~St.Cell, ~St.Cell, ~Rel, ~look, ~Pg.look, ~St.Cell.drive, ~Pg.drive,
    ~(+d => +a => +b => +l => +x => +y => +z => +i => +k => +bs => e => reads.of(~look, ~same, d, a, b, l, x, y, z, i, k, bs, e)),
    ~(+on => +d => +a => +b => +l => +x => +y => +z => +live => +mapped => fair => far => +f => +bs => +mo => met => step(d, a, b, l, x, y, z, live, mapped, f, bs, mo, met)),
    n, r, main, False{}, due, fuel, fuel, long, most, ns, St.Cell{p, Nt.State{m, gs, pages, max, oks}}, St.Cell{p, Nt.State{m, gs, pages, max, Nil{}}}, ({==}, (p, (m, (gs, (pages, (max, (oks, (Nil{}, ({==}, {==}))))))))), t, h)

# with the read of state.bend
def goes.state(+n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +p: Nt.Program, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +t: Ro.Talk,
  h: Ro.Role.goes(~St.Cell, ~Pg.look, ~Pg.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fuel, long, most}, ns, St.Cell{p, Nt.State{m, gs, pages, max, Nil{}}}, t)) ->
  Ro.Role.goes(~St.Cell, ~St.Cell.read, ~St.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fuel, long, most}, ns, St.Cell{p, Nt.State{m, gs, pages, max, oks}}, t):
  goes.cell(~St.Cell.read, ~(+x => +a => +k => read.look(x, a, k)), n, r, main, due, fuel, long, most, ns, p, m, gs, pages, max, oks, t, h)
