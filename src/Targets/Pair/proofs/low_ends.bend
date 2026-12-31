# The loop, and the end of a run
# ==============================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/tree_nat_got.bend as Tg
import ../../../Shared/proofs/tree_nat_map.bend as Tm
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/bind.bend as Bi
import ../Model/raw_loop.bend as Rl
import ../control.bend as Ct
import ../storage.bend as M
import ../low.bend as Lo
import ./low_ops.bend as Op
import ./low_core.bend as Co
import ./low_waits.bend as Wa
import ./low_spot.bend as Sp
import ./low_dead.bend as De
import ./low_turn.bend as Tu


def seen(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, r: H.Response<H.Host<Bi.E(~X), X>>) -> Oc.Outcome:
  Bi.observe(~X, ~read, r)

def loops(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, F: Nat, h: H.Host<Bi.E(~X), X>, act: H.Action<C>) -> H.Response<H.Host<Bi.E(~X), X>>:
  H.Loop(~C, ~next, ~Bi.E(~X), ~X, ~M.registry(~X, ~T.Bytes()), ~(s => c => M.change(~X, ~T.Bytes(), s, c)),
    ~M.route(~X, ~T.Bytes()), ~read, ~(s => x => size => Bi.local(~X, s, x, size)), ~M.start(~X, ~T.Bytes()), ~(e => k => l => m => y => bs => drive(l)(m)(y)(bs)),
    ~(s => k => ps => pulse => Bi.publish(~X, ~read, s, k, ps, pulse)), ~Bi.ask(~X), ~(s => q => Bi.external(~X, ~restore, s, q)), F, h, act)

# the loop with fuel F
def loopy(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, F: Nat, h: H.Host<Bi.E(~X), X>, act: H.Action<C>) -> Oc.Outcome:
  seen(~X, ~read, loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, h, act))

# after a request, with the answer r
def after(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, F: Nat, +c: C, r: H.Response<H.Host<Bi.E(~X), X>>) -> Oc.Outcome:
  seen(~X, ~read, H.Response.next(~H.Host<Bi.E(~X), X>, r, host => reply => loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, host, next(c)(reply))))

def send.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +F: Nat, +h: H.Host<Bi.E(~X), X>, +c: C, +q: H.Request) -> {loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+F, h, H.Action.send{c, q}) == after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, Co.Perform(~X, ~read, ~drive, ~restore, h, q)) : Oc.Outcome}:
  {==}

def after.wrong(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +F: Nat, +c: C, r: H.Response<H.Host<Bi.E(~X), X>>, w: Co.Wrong(~X, r)) -> {after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  match r:
    case H.Response{H.Host{M.Env{+p, +l, +m, +rs, +qs}, +ps, +xs}, +a}:
      %Equal.sym(H.Answer, a, H.Answer.unsupported{}, w) : {after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, H.Response{H.Host{M.Env{p, l, m, rs, qs}, ps, xs}, _}) == Oc.Outcome.unsupported{} : Oc.Outcome}
      {==}

def after.stop(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +F: Nat, +c: C, f: Co.Fix<X>, k: Co.Core<X>) -> {after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, H.Response{Co.loop.of(~X, f, k), H.Answer.not_done{}}) == Oc.Outcome.not_done{} : Oc.Outcome}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: {==}

def after.plain(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +F: Nat, +c: C, +h: H.Host<Bi.E(~X), X>, +a: H.Answer, e: {De.plain(a) == True{} : Bool}) -> {after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, H.Response{h, a}) == loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, h, next(c)(a)) : Oc.Outcome}:
  Equal.cong(H.Response<H.Host<Bi.E(~X), X>>, Oc.Outcome, z => seen(~X, ~read, z), H.Answer.next(~H.Host<Bi.E(~X), X>, h, a, host => reply => loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, host, next(c)(reply))), loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, h, next(c)(a)),
    Tu.next.plain(~H.Host<Bi.E(~X), X>, a, h, host => reply => loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, host, next(c)(reply)), e))

def done.loop(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, F: Nat, +h: H.Host<Bi.E(~X), X>, +a: H.Answer) -> {loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, h, H.Action.done{a}) == seen(~X, ~read, H.Response{h, a}) : Oc.Outcome}:
  match F:
    case 0n: {==}
    case 1n+_: {==}

# The end
# -------

def out.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, b: Maybe<&2, H.Backing>) ->
  {Bi.observe.out(Co.ports.of(~X, cs), b, asked, o => b => n => H.Host.read(~X, as, read, z => size => Bi.local(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z, size), o, b, n)) == Bi.finish(asked, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)) : Oc.Outcome}:
  match b:
    case None{}: {==}
    case Some{H.Backing{_, _, _, _}}: {==}

def finish.is(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, m: Maybe<&2, T.Bytes()>) ->
  {Maybe.default(&2, Oc.Outcome, Maybe.map(&2, T.Bytes(), Oc.Outcome, bs => Oc.Outcome.halt{Raw.Raw.sent(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})), bs}, m), Oc.Outcome.unsupported{}) == Bi.finish(asked, m) : Oc.Outcome}:
  match m:
    case None{}: {==}
    case Some{_}: {==}

def result.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +b: Maybe<&2, H.Backing>, h: Sp.At(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b)) ->
  {Raw.Raw.end(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{Lo.Low.result(Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b))}) == Bi.finish(asked, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)) : Oc.Outcome}:
  match h:
    case Sp.Found.lost{Tuple{+es, +el}}:
      %Equal.sym(Maybe<&2, Lo.Spot>, Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b), None{}, es) : {Raw.Raw.end(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{Lo.Low.result(_)}) == Bi.finish(asked, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)) : Oc.Outcome}
      %Equal.sym(Maybe<&2, T.Bytes()>, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b), None{}, el) : {Oc.Outcome.unsupported{} == Bi.finish(asked, _) : Oc.Outcome}
      {==}
    case Sp.Found.here{+k, +n, +m, Co.Three{+es, +el, +et}}:
      %Equal.sym(Maybe<&2, Lo.Spot>, Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b), Some{Lo.Spot{k, n}}, es) : {Raw.Raw.end(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{Lo.Low.result(_)}) == Bi.finish(asked, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)) : Oc.Outcome}
      %Equal.sym(Maybe<&2, T.Bytes()>, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b), m, el) : {Raw.Raw.end(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{[1n, k, 0n, n]}) == Bi.finish(asked, _) : Oc.Outcome}
      %Equal.sym(Maybe<&2, T.Bytes()>, Raw.Raw.take(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, 0n, n), m, et) : {Maybe.default(&2, Oc.Outcome, Maybe.map(&2, T.Bytes(), Oc.Outcome, bs => Oc.Outcome.halt{Raw.Raw.sent(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})), bs}, _), Oc.Outcome.unsupported{}) == Bi.finish(asked, m) : Oc.Outcome}
      finish.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, m)

# LAW: the host gives the answer of the coordinator
def end.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, a: H.Answer, ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) ->
  {Raw.Raw.end(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{Lo.Low.end(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), a)}) == seen(~X, ~read, H.Response{Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), a}) : Oc.Outcome}:
  match a:
    case H.Answer.halt{+r}:
      +b = H.Range.lookup(r, Ct.Table.live(table))
      %Equal.sym(Oc.Outcome, Bi.observe.out(Co.ports.of(~X, cs), b, asked, o => b => n => H.Host.read(~X, as, read, z => size => Bi.local(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z, size), o, b, n)), Bi.finish(asked, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)), out.is(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b)) :
        {Raw.Raw.end(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{Lo.Low.result(Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b))}) == _ : Oc.Outcome}
      result.is(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b, Sp.found.is(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, r, ok))
    case H.Answer.yield{}: {==}
    case H.Answer.not_done{}: {==}
    case H.Answer.out_of_memory{}: {==}
    case H.Answer.out_of_stack{}: {==}
    case H.Answer.refused{}: {==}
    case H.Answer.no_result{}: {==}
    case H.Answer.trap{}: {==}
    case H.Answer.unsupported{}: {==}
    case H.Answer.ok{}: {==}
    case H.Answer.links{_}: {==}
    case H.Answer.bit{_}: {==}
    case H.Answer.output{_, _}: {==}
    case H.Answer.region{_}: {==}
    case H.Answer.lost{}: {==}

# the tables with nothing that waits
def done.now(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, f: Co.Fix<X>, k: Co.Core<X>, +a: H.Answer, ok: Co.Ok(~X, f, k)) ->
  {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, Co.raw.of(X, k), Lo.Low.done(~C, Co.tabs.of(~X, f, k, Nil{}), a)) == seen(~X, ~read, H.Response{Co.loop.of(~X, f, k), a}) : Oc.Outcome}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}:
      +ns = Lo.Low.end(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), a)
      Equal.trans(Oc.Outcome, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Lo.Low.ends(~C, ns)), Raw.Raw.end(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{ns}), seen(~X, ~read, H.Response{Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), a}), Tu.ends.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), ns), end.at(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, a, ok))

# A message that asks nothing
# ---------------------------

def flush(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, k: Co.Core<X>, +g: Raw.Raw.Host<X>, +s: Lo.Low<C>, +ops: List<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})) ->
  {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, g, H.Pulse.reply{s, Lo.Numbers.write(ops, Nil{})}) == Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, Co.raw.of(X, k), Lo.Low.step(~C, ~next, s, Nil{})) : Oc.Outcome}:
  match k:
    case Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: Wa.waits.round(~X, ~read, ~drive, ~restore, ~Lo.Low<C>, ~Lo.Low.step(~C, ~next), G, f, g, s, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})}, w)

# the action goes on after it
def acts.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, f: Co.Fix<X>, k: Co.Core<X>, +g: Raw.Raw.Host<X>, +act: H.Action<C>, +ops: List<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})) ->
  {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, g, Lo.Low.sends(~C, Co.tabs.of(~X, f, k, ops), u => Lo.Low.acts{u, act})) == Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, Co.raw.of(X, k), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, f, k, Nil{}), act)) : Oc.Outcome}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: flush(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, g, Lo.Low.acts{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), act}, ops, w)

def acts.late(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, f: Co.Fix<X>, k: Co.Core<X>, +g: Raw.Raw.Host<X>, +act: H.Action<C>, +ops: List<&2, Nat>) -> {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, g, Lo.Low.sends(~C, Co.tabs.of(~X, f, k, ops), u => Lo.Low.acts{u, act})) == Oc.Outcome.not_done{} : Oc.Outcome}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: {==}

type Done<-A: Data, -B: Data> is Data:
  Done.at{e: A}
  Done.late{e: B}

# LAW: the end of a run, or the raw host has no fuel for the last message
def Dones(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +a: H.Answer, +ops: List<&2, Nat>) -> Data:
  Done<{Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, ops), a)) == seen(~X, ~read, H.Response{Co.loop.of(~X, f, k), a}) : Oc.Outcome},
    K.P2({G == 0n : Nat}, {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, ops), a)) == Oc.Outcome.not_done{} : Oc.Outcome})>

def done.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, f: Co.Fix<X>, k: Co.Core<X>, +g: Raw.Raw.Host<X>, +a: H.Answer, ops: List<&2, Nat>, ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})) -> Dones(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, a, ops):
  match G f k ops:
    case +G +f +k Nil{}:
      %K.some.inj(Raw.Raw.Host<X>, Co.raw.of(X, k), g, Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Some{g}, Some{Co.raw.of(X, k)}, Wa.waits.empty(~X, ~read, ~drive, ~restore, f, g, Some{Co.raw.of(X, k)}, w))) : Dones(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, _, a, Nil{})
      Done.at{done.now(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, a, ok)}
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} Con{+o, +rest}: Done.late{({==}, {==})}
    case 1n+(+G) Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} Con{+o, +rest}:
      Done.at{Equal.trans(Oc.Outcome, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.done(~C, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Con{o, rest}), a)), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Lo.Low.done(~C, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), a)), seen(~X, ~read, H.Response{Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), a}),
        acts.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, g, H.Action.done{a}, Con{o, rest}, w), done.now(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, a, ok))}
