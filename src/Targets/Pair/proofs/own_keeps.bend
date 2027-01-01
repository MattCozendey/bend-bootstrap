# low never frees the handle 0
# ============================
#
# From the code of low.bend, whatever its tables hold: Tabs.freed writes a free only for 1n+k.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../control.bend as Ct
import ../low.bend as Lo
import ../packet.bend as Q
import ./low_core.bend as Co
import ./low_ops.bend as Op
import ./own_held.bend as Hd

# the numbers ops, the last one first, are operations that keep the handle 0
def Good(+ops: List<&2, Nat>) -> Data:
  Co.Ex(List<&2, Raw.Raw>, os => K.P2({K.rev(Nat, ops, Nil{}) == Op.codes(os) : List<&2, Nat>}, Hd.Safes(os)))

# the bytes of a request are such operations
def Asks(+q: T.Bytes()) -> Data:
  Co.Ex(List<&2, Raw.Raw>, os => K.P2({Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(q), ns => Raw.Raw.ops(ns)) == Some{os} : Maybe<&2, List<&2, Raw.Raw>>}, Hd.Safes(os)))

def KeepT(t: Lo.Tabs) -> Data:
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: Good(ops)

def KeepM(m: Maybe<&2, Lo.Tabs>) -> Data:
  match m:
    case None{}: Unit
    case Some{t}: KeepT(t)

def KeepN(x: Lo.Named) -> Data:
  match x:
    case Lo.Named{t, _}: KeepT(t)

def KeepD(d: Lo.Did) -> Data:
  match d:
    case Lo.Did.say{t, _}: KeepT(t)
    case Lo.Did.send{t, _}: KeepT(t)
    case Lo.Did.bad{}: Unit

def KeepS(-C: Data, s: Lo.Low<C>) -> Data:
  match s:
    case Lo.Low.begins{_, _}: Unit
    case Lo.Low.acts{t, _}: KeepT(t)
    case Lo.Low.waits{t, _, _}: KeepT(t)
    case Lo.Low.over{}: Unit

def KeepP(-C: Data, p: H.Pulse<Lo.Low<C>>) -> Data:
  match p:
    case H.Pulse.reply{s, +q}: K.P2(KeepS(C, s), Asks(q))
    case H.Pulse.end{_, _}: Unit

# The list
# --------

def safes.snoc(os: List<&2, Raw.Raw>, +o: Raw.Raw, +s: Hd.Safes(os), +e: Hd.Safe(o)) -> Hd.Safes(K.app(Raw.Raw, os, [o])):
  match os:
    case Nil{}: (e, Unit{})
    case Con{+p, +rest}: (K.p2.fst(Hd.Safe(p), Hd.Safes(rest), s), safes.snoc(rest, o, K.p2.snd(Hd.Safe(p), Hd.Safes(rest), s), e))

def good.none() -> Good(Nil{}):
  (Nil{}, ({==}, Unit{}))

def good.one(+ops: List<&2, Nat>, +o: Raw.Raw, e: Hd.Safe(o), h: Good(ops)) -> Good(K.rev(Nat, Op.code(o), ops)):
  match h:
    case Tuple{+os, Tuple{+er, +es}}:
      +cs = Op.code(o)
      +one = K.app(Nat, cs, Nil{})
      (K.app(Raw.Raw, os, [o]), (
        K.trans4(List<&2, Nat>, K.rev(Nat, K.rev(Nat, cs, ops), Nil{}), K.rev(Nat, ops, one), K.app(Nat, K.rev(Nat, ops, Nil{}), one), K.app(Nat, Op.codes(os), one), Op.codes(K.app(Raw.Raw, os, [o])),
          K.rev.rev(Nat, cs, ops, Nil{}), Equal.sym(List<&2, Nat>, K.app(Nat, K.rev(Nat, ops, Nil{}), one), K.rev(Nat, ops, one), K.rev.app(Nat, ops, Nil{}, one)),
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => K.app(Nat, z, one), K.rev(Nat, ops, Nil{}), Op.codes(os), er),
          Equal.sym(List<&2, Nat>, Op.codes(K.app(Raw.Raw, os, [o])), K.app(Nat, Op.codes(os), one), Op.codes.app(os, [o]))),
        safes.snoc(os, o, es, e)))

def push.open(+t: Lo.Tabs, +k: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [k, 0n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.open{k}, Unit{}, h)

def push.byte(+t: Lo.Tabs, +k: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [k, 1n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.byte{k}, Unit{}, h)

def push.part(+t: Lo.Tabs, +k: Nat, +n: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [n, 0n, k, 2n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.part{k, 0n, n}, Unit{}, h)

def push.run(+t: Lo.Tabs, +k: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [k, 3n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.run{k}, Unit{}, h)

def push.wait(+t: Lo.Tabs, +k: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [k, 4n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.wait{k}, Unit{}, h)

def push.copy(+t: Lo.Tabs, +k: Nat, +a: Nat, +n: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [n, a, k, 5n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.copy{k, a, n}, Unit{}, h)

def push.close(+t: Lo.Tabs, +k: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [k, 7n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.close{k}, Unit{}, h)

def push.ask(+t: Lo.Tabs, +k: Nat, +n: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [n, 0n, k, 8n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.ask{k, 0n, n}, Unit{}, h)

def push.replay(+t: Lo.Tabs, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [9n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.replay{}, Unit{}, h)

def push.offer(+t: Lo.Tabs, +k: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [k, 10n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.offer{k}, Unit{}, h)

def push.ended(+t: Lo.Tabs, +k: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [k, 11n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.ended{k}, Unit{}, h)

def push.until(+t: Lo.Tabs, +k: Nat, +m: Nat, +w: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.push(t, [w, m, k, 12n])):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}: good.one(ops, Raw.Raw.until{k, m, w}, Unit{}, h)

# LEMMA: the only place of low that writes a free
def freed.good(x: Maybe<&2, Nat>, +ops: List<&2, Nat>, h: Good(ops)) -> Good(Lo.Tabs.freed(x, ops)):
  match x:
    case None{}: h
    case Some{0n}: h
    case Some{1n+(+k)}: good.one(ops, Raw.Raw.free{1n+k}, Unit{}, h)

# The tables
# ----------

def set.keeps(+t: Lo.Tabs, -k: Nat, -s: Lo.Slot, h: KeepT(t)) -> KeepT(Lo.Tabs.set(t, k, s)):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, _}: h

def marked.keeps(+t: Lo.Tabs, -k: Nat, -m: Nat, h: KeepT(t)) -> KeepT(Lo.Tabs.marked(t, k, m)):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, _}: h

def of.keeps(i: Ct.Issued, -held: Tr.Tree<Maybe<&2, Nat>>, -slots: Tr.Tree<Maybe<&2, Lo.Slot>>, -marks: Tr.Tree<Maybe<&2, Nat>>, -top: Nat, -size: Nat, -links: Ct.Links(), -routes: Ct.Routes(), +ops: List<&2, Nat>, h: Good(ops)) ->
  KeepN(Lo.Named.of(i, held, slots, marks, top, size, links, routes, ops)):
  match i:
    case Ct.Issued{_, _}: h

def name.keeps(+t: Lo.Tabs, +k: Nat, -top: Nat, +n: Nat, h: KeepT(t)) -> KeepN(Lo.Tabs.name(t, k, top, n)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, _, +size, +links, +routes, +ops}:
      of.keeps(Ct.Table.issue(table, None{}, 0n, n), Tn.Tree.nat.add(~Nat, held, Ct.Table.dest(table), k), slots, marks, top, size, links, routes, ops, h)

def fresh.keeps(+t: Lo.Tabs, +n: Nat, h: KeepT(t)) -> KeepN(Lo.Tabs.fresh(t, n)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +routes, +ops}: name.keeps(Lo.Tabs{table, held, slots, marks, top, size, links, routes, ops}, top, 1n+top, n, h)

def first.keeps(+t: Lo.Tabs, h: KeepT(t)) -> KeepN(Lo.Low.first(t)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +routes, +ops}: name.keeps(Lo.Tabs{table, held, slots, marks, top, size, links, routes, ops}, 0n, top, size, h)

def release.keeps(ls: List<&2, Nat>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +routes: Ct.Routes(), +ops: List<&2, Nat>, h: Good(ops)) -> KeepT(Lo.Tabs.release(ls, held, table, slots, marks, top, size, links, routes, ops)):
  match ls:
    case Nil{}: h
    case Con{+a, +rest}:
      release.keeps(rest, table, Ct.Tree.erase(~Nat, held, a), slots, marks, top, size, links, routes, Lo.Tabs.freed(Tn.Tree.nat.get(~Nat, held, a), ops), freed.good(Tn.Tree.nat.get(~Nat, held, a), ops, h))

def changed.keeps(+t: Lo.Tabs, c: Maybe<&2, Ct.Changed>, h: KeepT(t)) -> KeepM(Lo.Tabs.changed(t, c)):
  match t c:
    case Lo.Tabs{_, +held, +slots, +marks, +top, +size, +links, +routes, +ops} Some{Ct.Changed{+table, +ls}}: release.keeps(ls, table, held, slots, marks, top, size, links, routes, ops, h)
    case Lo.Tabs{_, _, _, _, _, _, _, _, _} None{}: Unit{}

def change.keeps(+t: Lo.Tabs, +c: H.Change, h: KeepT(t)) -> KeepM(Lo.Tabs.change(t, c)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +routes, +ops}: changed.keeps(Lo.Tabs{table, held, slots, marks, top, size, links, routes, ops}, Ct.Table.change(table, c), h)

# The requests
# ------------

def did.of(m: Maybe<&2, Lo.Tabs>, -a: H.Answer, h: KeepM(m)) -> KeepD(Lo.Did.of(m, a)):
  match m:
    case None{}: Unit{}
    case Some{_}: h

def did.named(x: Lo.Named, -say: H.Range -> H.Answer, h: KeepN(x)) -> KeepD(Lo.Did.named(x, say)):
  match x:
    case Lo.Named{_, _}: h

def spot.part(m: Maybe<&2, Lo.Spot>, +t: Lo.Tabs, -more: Lo.Tabs -> Maybe<&2, Lo.Tabs>, +h: KeepT(t), r: @+u: Lo.Tabs -> KeepT(u) -> KeepM(more(u))) ->
  KeepM(Maybe.bind(&2, Lo.Spot, Lo.Tabs, m, s => Lo.Tabs.part(s, t, more))):
  match m:
    case None{}: Unit{}
    case Some{Lo.Spot{+k, +n}}: r(Lo.Tabs.push(t, [n, 0n, k, 2n]))(push.part(t, k, n, h))

def input.keeps(i: H.Input, +t: Lo.Tabs, +h: KeepT(t)) -> KeepM(Lo.Tabs.input(i, t)):
  match i:
    case H.Input.end{}: h
    case H.Input.byte{+b, +tail}: input.keeps(tail, Lo.Tabs.push(t, [Word.to_nat(8n, b), 1n]), push.byte(t, Word.to_nat(8n, b), h))
    case H.Input.copy{+r, +tail}: spot.part(Lo.Tabs.spot(t, r), t, u => Lo.Tabs.input(tail, u), h, +u => +e => input.keeps(tail, u, e))
    case H.Input.bind{_, _}: Unit{}

def ran.keeps(+k: Nat, +drops: List<&2, H.Range>, m: Maybe<&2, Lo.Tabs>, h: KeepM(m)) -> KeepD(Lo.Low.ran(k, drops, m)):
  match m:
    case None{}: Unit{}
    case Some{+u}:
      did.of(Lo.Tabs.change(Lo.Tabs.set(Lo.Tabs.push(u, [k, 3n]), k, Lo.Slot.runs{}), H.Change{Nil{}, drops}), H.Answer.ok{},
        change.keeps(Lo.Tabs.set(Lo.Tabs.push(u, [k, 3n]), k, Lo.Slot.runs{}), H.Change{Nil{}, drops}, set.keeps(Lo.Tabs.push(u, [k, 3n]), k, Lo.Slot.runs{}, push.run(u, k, h))))

def pick.keeps(b: Bool, m: Maybe<&2, Lo.Tabs>, h: KeepM(m)) -> KeepM(Bool.pick(Maybe<&2, Lo.Tabs>, b, m, None{})):
  match b:
    case True{}: h
    case False{}: Unit{}

def runs.keeps(+k: Nat, s: Maybe<&2, Lo.Slot>, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.runs(k, s, keep, drops, i, t)):
  match s:
    case Some{Lo.Slot.idle{}}: ran.keeps(k, drops, Bool.pick(Maybe<&2, Lo.Tabs>, Lo.Low.keeps(keep, t), Lo.Tabs.input(i, t), None{}), pick.keeps(Lo.Low.keeps(keep, t), Lo.Tabs.input(i, t), input.keeps(i, t, h)))
    case Some{Lo.Slot.runs{}}: Unit{}
    case Some{Lo.Slot.ended{}}: Unit{}
    case Some{Lo.Slot.gone{}}: Unit{}
    case None{}: Unit{}

def starts.keeps(+k: Nat, s: Maybe<&2, Lo.Slot>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.starts(k, s, t)):
  match s:
    case None{}: push.open(t, k, h)
    case Some{_}: Unit{}

def collects.keeps(+k: Nat, s: Maybe<&2, Lo.Slot>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.collects(k, s, t)):
  match s:
    case Some{Lo.Slot.runs{}}: push.wait(t, k, h)
    case Some{Lo.Slot.idle{}}: Unit{}
    case Some{Lo.Slot.ended{}}: Unit{}
    case Some{Lo.Slot.gone{}}: Unit{}
    case None{}: Unit{}

def stops.keeps(+k: Nat, s: Maybe<&2, Lo.Slot>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.stops(k, s, t)):
  match s:
    case Some{Lo.Slot.idle{}}: set.keeps(Lo.Tabs.push(t, [k, 7n]), k, Lo.Slot.gone{}, push.close(t, k, h))
    case Some{Lo.Slot.ended{}}: set.keeps(Lo.Tabs.push(t, [k, 7n]), k, Lo.Slot.gone{}, push.close(t, k, h))
    case Some{Lo.Slot.gone{}}: h
    case Some{Lo.Slot.runs{}}: Unit{}
    case None{}: Unit{}

def asks.keeps(s: Maybe<&2, Lo.Spot>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.asks(s, t)):
  match s:
    case Some{Lo.Spot{+k, +n}}: push.ask(t, k, n, h)
    case None{}: Unit{}

def decides.keeps(+k: Nat, l: Maybe<&2, Ct.Link>, w: H.Decision, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.decides(k, l, w, t)):
  match l w:
    case Some{Ct.Link{_, +b, _}} H.Decision.choice{}: push.offer(t, b, h)
    case Some{Ct.Link{_, +b, _}} H.Decision.order{}: push.ended(t, b, h)
    case Some{Ct.Link{+a, +b, _}} H.Decision.wait{}: push.until(t, b, a, Lo.Tabs.mark(t, k), h)
    case None{} H.Decision.choice{}: Unit{}
    case None{} H.Decision.order{}: Unit{}
    case None{} H.Decision.wait{}: Unit{}

def reach.keeps(l: Maybe<&2, Ct.Link>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.reach(l, t)):
  match l:
    case Some{Ct.Link{_, _, _}}: h
    case None{}: Unit{}

# LEMMA
def does.keeps(+t: Lo.Tabs, q: H.Request, h: KeepT(t)) -> KeepD(Lo.Low.does(t, q)):
  match q:
    case H.Request.initial{}: did.named(Lo.Low.first(t), r => H.Answer.region{r}, first.keeps(t, h))
    case H.Request.links{+k}: reach.keeps(Lo.Tabs.link(t, k), t, h)
    case H.Request.decision{+k, +w}: decides.keeps(k, Lo.Tabs.link(t, k), w, t, h)
    case H.Request.start{+k}: starts.keeps(k, Lo.Tabs.slot(t, k), t, h)
    case H.Request.step{+k, H.Change{+keep, +drops}, +i}: runs.keeps(k, Lo.Tabs.slot(t, k), keep, drops, i, t, h)
    case H.Request.collect{+k}: collects.keeps(k, Lo.Tabs.slot(t, k), t, h)
    case H.Request.change{+c}: did.of(Lo.Tabs.change(t, c), H.Answer.ok{}, change.keeps(t, c, h))
    case H.Request.stop{+k}: stops.keeps(k, Lo.Tabs.slot(t, k), t, h)
    case H.Request.ask{+r}: asks.keeps(Lo.Tabs.spot(t, r), t, h)
    case H.Request.restore{0n}: push.replay(t, h)
    case H.Request.restore{1n+_}: Unit{}

# The answers
# -----------

def part.keeps(x: Lo.Named, +head: T.Bytes(), -more: Lo.Tabs -> H.Part -> Lo.Did, h: KeepN(x), r: @+t: Lo.Tabs -> @+p: H.Part -> KeepT(t) -> KeepD(more(t)(p))) -> KeepD(Lo.Low.part(x, head, more)):
  match x:
    case Lo.Named{+t, +g}: r(t)(H.Part{g, head})(h)

def apart.keeps(b: Bool, +a: Nat, +n: Nat, +k: Nat, +t: Lo.Tabs, h: KeepT(t)) -> KeepN(Lo.Low.apart(b, a, n, k, t)):
  match b:
    case True{}: h
    case False{}: fresh.keeps(Lo.Tabs.push(t, [n, a, k, 5n]), n, push.copy(t, k, a, n, h))

def parts.keeps(es: List<&2, Q.Entry>, +k: Nat, +head: T.Bytes(), +t: Lo.Tabs, +rev: List<&2, H.Part>, h: KeepT(t)) -> KeepD(Lo.Low.parts(es, k, head, t, rev)):
  match es:
    case Nil{}: h
    case Con{Q.Entry{+a, +n, +e}, +tail}:
      part.keeps(Lo.Low.apart(Lo.Low.is_bare(a, n, e), a, n, k, t), e, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev}), apart.keeps(Lo.Low.is_bare(a, n, e), a, n, k, t, h),
        +u => +p => +g => parts.keeps(tail, k, head, u, Con{p, rev}, g))

def packet.keeps(+k: Nat, p: Maybe<&2, Q.Packet>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.packet(k, p, t)):
  match p:
    case Some{Q.Packet{+head, +parts}}: parts.keeps(parts, k, head, Lo.Tabs.set(t, k, Lo.Slot.idle{}), Nil{}, set.keeps(t, k, Lo.Slot.idle{}, h))
    case None{}: Unit{}

def stopped.keeps(ns: List<&2, Nat>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.stopped(ns, t)):
  match ns:
    case Nil{}: Unit{}
    case Con{0n, _}: Unit{}
    case Con{1n, Nil{}}: Unit{}
    case Con{1n, Con{+n, Nil{}}}: did.named(Lo.Tabs.fresh(t, n), r => H.Answer.halt{r}, fresh.keeps(t, n, h))
    case Con{1n, Con{_, Con{_, _}}}: Unit{}
    case Con{2n, Nil{}}: h
    case Con{2n, Con{_, _}}: Unit{}
    case Con{3n, Nil{}}: h
    case Con{3n, Con{_, _}}: Unit{}
    case Con{4n, Nil{}}: h
    case Con{4n, Con{_, _}}: Unit{}
    case Con{5n, Nil{}}: h
    case Con{5n, Con{_, _}}: Unit{}
    case Con{6n, Nil{}}: h
    case Con{6n, Con{_, _}}: Unit{}
    case Con{7n, Nil{}}: h
    case Con{7n, Con{_, _}}: Unit{}
    case Con{8n+_, _}: Unit{}

def collected.keeps(+k: Nat, ns: List<&2, Nat>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.collected(k, ns, t)):
  match ns:
    case Nil{}: stopped.keeps(Nil{}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{0n, Nil{}}: stopped.keeps([0n], Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{0n, Con{_, +bs}}: packet.keeps(k, Q.Packet.read(Lo.Numbers.bytes(bs)), t, h)
    case Con{1n, +r}: stopped.keeps(Con{1n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{2n, +r}: stopped.keeps(Con{2n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{3n, +r}: stopped.keeps(Con{3n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{4n, +r}: stopped.keeps(Con{4n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{5n, +r}: stopped.keeps(Con{5n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{6n, +r}: stopped.keeps(Con{6n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{7n, +r}: stopped.keeps(Con{7n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{8n, +r}: stopped.keeps(Con{8n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{9n, Nil{}}: set.keeps(t, k, Lo.Slot.ended{}, h)
    case Con{9n, Con{+a, +r}}: stopped.keeps(Con{9n, Con{a, r}}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))
    case Con{10n+(+j), +r}: stopped.keeps(Con{10n+j, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.keeps(t, k, Lo.Slot.ended{}, h))

# LAW: what low makes of an answer
def hears.keeps(q: Lo.Wait, ns: Maybe<&2, List<&2, Nat>>, +t: Lo.Tabs, h: KeepT(t)) -> KeepD(Lo.Low.hears(q, ns, t)):
  match q ns:
    case Lo.Wait.start{_} None{}: Unit{}
    case Lo.Wait.choice{_} None{}: Unit{}
    case Lo.Wait.ended{} None{}: Unit{}
    case Lo.Wait.collect{_} None{}: Unit{}
    case Lo.Wait.ask{} None{}: Unit{}
    case Lo.Wait.restore{} None{}: Unit{}
    case Lo.Wait.start{+k} Some{Nil{}}: Unit{}
    case Lo.Wait.start{+k} Some{Con{0n, Nil{}}}: set.keeps(t, k, Lo.Slot.gone{}, h)
    case Lo.Wait.start{+k} Some{Con{0n, Con{_, _}}}: Unit{}
    case Lo.Wait.start{+k} Some{Con{1n, Nil{}}}: set.keeps(t, k, Lo.Slot.idle{}, h)
    case Lo.Wait.start{+k} Some{Con{1n, Con{_, _}}}: Unit{}
    case Lo.Wait.start{+k} Some{Con{2n+_, _}}: Unit{}
    case Lo.Wait.choice{+k} Some{Nil{}}: Unit{}
    case Lo.Wait.choice{+k} Some{Con{_, Nil{}}}: Unit{}
    case Lo.Wait.choice{+k} Some{Con{_, Con{+m, Nil{}}}}: marked.keeps(t, k, m, h)
    case Lo.Wait.choice{+k} Some{Con{_, Con{_, Con{_, _}}}}: Unit{}
    case Lo.Wait.ended{} Some{Nil{}}: Unit{}
    case Lo.Wait.ended{} Some{Con{_, Nil{}}}: h
    case Lo.Wait.ended{} Some{Con{_, Con{_, _}}}: Unit{}
    case Lo.Wait.collect{+k} Some{+ns}: collected.keeps(k, ns, t, h)
    case Lo.Wait.ask{} Some{Nil{}}: Unit{}
    case Lo.Wait.ask{} Some{Con{0n, Nil{}}}: h
    case Lo.Wait.ask{} Some{Con{0n, Con{_, _}}}: Unit{}
    case Lo.Wait.ask{} Some{Con{1n, Nil{}}}: Unit{}
    case Lo.Wait.ask{} Some{Con{1n, Con{+n, Nil{}}}}: did.named(Lo.Tabs.fresh(t, n), r => H.Answer.region{r}, fresh.keeps(t, n, h))
    case Lo.Wait.ask{} Some{Con{1n, Con{_, Con{_, _}}}}: Unit{}
    case Lo.Wait.ask{} Some{Con{2n+_, _}}: Unit{}
    case Lo.Wait.restore{} Some{Nil{}}: stopped.keeps(Nil{}, t, h)
    case Lo.Wait.restore{} Some{Con{0n, +r}}: stopped.keeps(Con{0n, r}, t, h)
    case Lo.Wait.restore{} Some{Con{1n, +r}}: stopped.keeps(Con{1n, r}, t, h)
    case Lo.Wait.restore{} Some{Con{2n, +r}}: stopped.keeps(Con{2n, r}, t, h)
    case Lo.Wait.restore{} Some{Con{3n, +r}}: stopped.keeps(Con{3n, r}, t, h)
    case Lo.Wait.restore{} Some{Con{4n, +r}}: stopped.keeps(Con{4n, r}, t, h)
    case Lo.Wait.restore{} Some{Con{5n, +r}}: stopped.keeps(Con{5n, r}, t, h)
    case Lo.Wait.restore{} Some{Con{6n, +r}}: stopped.keeps(Con{6n, r}, t, h)
    case Lo.Wait.restore{} Some{Con{7n, +r}}: stopped.keeps(Con{7n, r}, t, h)
    case Lo.Wait.restore{} Some{Con{8n, Nil{}}}: h
    case Lo.Wait.restore{} Some{Con{8n, Con{+a, +r}}}: stopped.keeps(Con{8n, Con{a, r}}, t, h)
    case Lo.Wait.restore{} Some{Con{9n+(+j), +r}}: stopped.keeps(Con{9n+j, r}, t, h)

# The run
# -------

def asks.of(+ops: List<&2, Nat>, h: Good(ops)) -> Asks(Lo.Numbers.write(ops, Nil{})):
  match h:
    case Tuple{+os, Tuple{+er, +es}}: (os, (Op.message.ops(ops, os, er), es))

def sends.keeps(~C: Data, +t: Lo.Tabs, -more: Lo.Tabs -> Lo.Low<C>, h: KeepT(t), r: @+u: Lo.Tabs -> KeepT(u) -> KeepS(C, more(u))) -> KeepP(C, Lo.Low.sends(~C, t, more)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +routes, +ops}: (r(Lo.Tabs{table, held, slots, marks, top, size, links, routes, Nil{}})(good.none()), asks.of(ops, h))

def done.keeps(~C: Data, +t: Lo.Tabs, +a: H.Answer, h: KeepT(t)) -> KeepP(C, Lo.Low.done(~C, t, a)):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, Nil{}}: Unit{}
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +routes, Con{+x, +xs}}:
      sends.keeps(~C, Lo.Tabs{table, held, slots, marks, top, size, links, routes, Con{x, xs}}, u => Lo.Low.acts{u, H.Action.done{a}}, h, +u => e => e)

def heard.keeps(~C: Data, a: H.Answer, +t: Lo.Tabs, -more: Lo.Tabs -> H.Answer -> H.Pulse<Lo.Low<C>>, h: KeepT(t), r: @+u: Lo.Tabs -> @+b: H.Answer -> KeepT(u) -> KeepP(C, more(u)(b))) -> KeepP(C, Lo.Low.heard(~C, t, a, more)):
  match a:
    case H.Answer.unsupported{}: Unit{}
    case H.Answer.not_done{}: Unit{}
    case H.Answer.ok{}: r(t)(H.Answer.ok{})(h)
    case H.Answer.links{+x}: r(t)(H.Answer.links{x})(h)
    case H.Answer.bit{+x}: r(t)(H.Answer.bit{x})(h)
    case H.Answer.output{+x, +y}: r(t)(H.Answer.output{x, y})(h)
    case H.Answer.region{+x}: r(t)(H.Answer.region{x})(h)
    case H.Answer.lost{}: r(t)(H.Answer.lost{})(h)
    case H.Answer.halt{+x}: r(t)(H.Answer.halt{x})(h)
    case H.Answer.yield{}: r(t)(H.Answer.yield{})(h)
    case H.Answer.out_of_memory{}: r(t)(H.Answer.out_of_memory{})(h)
    case H.Answer.out_of_stack{}: r(t)(H.Answer.out_of_stack{})(h)
    case H.Answer.refused{}: r(t)(H.Answer.refused{})(h)
    case H.Answer.no_result{}: r(t)(H.Answer.no_result{})(h)
    case H.Answer.trap{}: r(t)(H.Answer.trap{})(h)

def did.keeps(~C: Data, d: Lo.Did, +c: C, -more: C -> Lo.Tabs -> H.Answer -> H.Pulse<Lo.Low<C>>, h: KeepD(d), r: @+u: Lo.Tabs -> @+b: H.Answer -> KeepT(u) -> KeepP(C, more(c)(u)(b))) -> KeepP(C, Lo.Low.did(~C, d, c, more)):
  match d:
    case Lo.Did.bad{}: Unit{}
    case Lo.Did.say{+t, +a}: heard.keeps(~C, a, t, u => b => more(c)(u)(b), h, r)
    case Lo.Did.send{+t, +q}: sends.keeps(~C, t, u => Lo.Low.waits{u, q, c}, h, +u => e => e)

def go.keeps(~C: Data, ~next: C -> H.Answer -> H.Action<C>, left: Nat, act: H.Action<C>, +t: Lo.Tabs, h: KeepT(t)) -> KeepP(C, Lo.Low.go(~C, ~next, left, t, act)):
  match left act:
    case 0n H.Action.done{+a}: done.keeps(~C, t, a, h)
    case 1n+_ H.Action.done{+a}: done.keeps(~C, t, a, h)
    case 0n H.Action.send{+c, +q}: sends.keeps(~C, t, u => Lo.Low.acts{u, H.Action.send{c, q}}, h, +u => e => e)
    case 1n+(+n) H.Action.send{+c, +q}:
      did.keeps(~C, Lo.Low.does(t, q), c, e => u => a => Lo.Low.go(~C, ~next, n, u, next(e)(a)), does.keeps(t, q, h), +u => +a => g => go.keeps(~C, ~next, n, next(c)(a), u, g))

def size.keeps(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ns: Maybe<&2, List<&2, Nat>>, +links: Ct.Links(), +act: H.Action<C>) -> KeepP(C, Lo.Low.size(~C, ~next, ns, links, act)):
  match ns:
    case None{}: Unit{}
    case Some{Nil{}}: Unit{}
    case Some{Con{+n, Nil{}}}: go.keeps(~C, ~next, Lo.Low.most(), act, Lo.Tabs.new(n, links), good.none())
    case Some{Con{_, Con{_, _}}}: Unit{}

# LEMMA: each step of low, for each coordinator, whatever it hears
def step.keeps(~C: Data, ~next: C -> H.Answer -> H.Action<C>, s: Lo.Low<C>, +bs: T.Bytes(), h: KeepS(C, s)) -> KeepP(C, Lo.Low.step(~C, ~next, s, bs)):
  match s:
    case Lo.Low.begins{+links, +act}: size.keeps(~C, ~next, Raw.Raw.read(bs), links, act)
    case Lo.Low.acts{+t, +act}: go.keeps(~C, ~next, Lo.Low.most(), act, t, h)
    case Lo.Low.waits{+t, +q, +c}: did.keeps(~C, Lo.Low.hears(q, Raw.Raw.read(bs), t), c, e => u => a => Lo.Low.go(~C, ~next, Lo.Low.most(), u, next(e)(a)), hears.keeps(q, Raw.Raw.read(bs), t, h),
        +u => +a => g => go.keeps(~C, ~next, Lo.Low.most(), next(c)(a), u, g))
    case Lo.Low.over{}: Unit{}

# LEMMA: and its start
def start.keeps(~C: Data, act: H.Action<C>, links: Ct.Links()) -> KeepS(C, Lo.Low.start(~C, act, links)):
  Unit{}

# with a coordinator that ends at once
def small.keeps(+s: Lo.Low<Unit>, +bs: T.Bytes(), h: KeepS(Unit, s)) -> KeepP(Unit, Lo.Low.step(~Unit, ~(_ => a => H.Action.done{a}), s, bs)):
  step.keeps(~Unit, ~(_ => a => H.Action.done{a}), s, bs, h)

def small.start(+a: H.Action<Unit>, +links: Ct.Links()) -> KeepS(Unit, Lo.Low.start(~Unit, a, links)):
  start.keeps(~Unit, a, links)
