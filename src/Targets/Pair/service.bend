import Base
import ../shared/reach.bend as R
import ./Model/host.bend as H
import ./impl.bend as P
import ./commands.bend as D
import ./cache.bend as K
import ./jobs.bend as J

type Worker is Data:
  Worker{slot: Nat, published: P.Graph(), jobs: J.Jobs, pending: J.Mail}

type Service is Data:
  Service.off{}
  Service.closed{slot: Nat, jobs: J.Jobs}
  Service.live{worker: Worker}
  Service.flight{worker: Worker}
  Service.short{}
  Service.wrong{}

type After is Data:
  After{service: Service, change: H.Change}

type Dispatch is Data:
  Dispatch{service: Service, cmd: D.Cmd, change: H.Change, between: Bool}

def Service.start(slot: Nat, started: H.Answer) -> Service:
  match started:
    case H.Answer.ok{}:
      Service.live{Worker{slot, P.Graph.new(), J.Jobs.new(), J.Mail.new(D.Cmd.idle{})}}
    case H.Answer.lost{}:
      Service.off{}
    case H.Answer.refused{}:
      Service.off{}
    case H.Answer.out_of_memory{}:
      Service.off{}
    case H.Answer.out_of_stack{}:
      Service.off{}
    case H.Answer.not_done{}:
      Service.short{}
    case _:
      Service.wrong{}

# A terminal role can still own ranges until the last pin is released.
def Service.slot(s: Service) -> Maybe<&2, Nat>:
  match s:
    case Service.live{Worker{slot, _, _, _}}:
      Some{slot}
    case Service.flight{Worker{slot, _, _, _}}:
      Some{slot}
    case Service.closed{slot, _}:
      Some{slot}
    case _:
      None{}

def Service.present(s: Service) -> Bool:
  match s:
    case Service.live{_}:
      True{}
    case Service.flight{_}:
      True{}
    case _:
      False{}

def Service.active(s: Service) -> Bool:
  match s:
    case Service.live{Worker{_, _, +js, mail}}:
      Bool.not(J.Jobs.idle(js)) || J.Mail.active(mail) || J.Jobs.pending(js)
    case _:
      False{}

def Service.job(s: Service, k: P.Key()) -> Maybe<&2, J.Job>:
  match s:
    case Service.live{Worker{_, _, js, _}}:
      J.Jobs.get(js, k)
    case Service.flight{Worker{_, _, js, _}}:
      J.Jobs.get(js, k)
    case Service.closed{_, js}:
      J.Jobs.get(js, k)
    case _:
      None{}

def Worker.forget(w: Worker, us: P.Updates()) -> Worker:
  match w:
    case Worker{slot, g, js, c}:
      Worker{slot, g, J.Jobs.forget(js, us), c}

def Service.forget(s: Service, us: P.Updates()) -> Service:
  match s:
    case Service.live{w}:
      Service.live{Worker.forget(w, us)}
    case Service.flight{w}:
      Service.flight{Worker.forget(w, us)}
    case other:
      other

def Worker.queue(w: Worker, +k: P.Key(), +h: P.Root) -> Worker:
  match w:
    case Worker{slot, g, js, c}:
      +more = J.Jobs.offer(js, k, h)
      Worker{slot, g, more, J.Mail.push(c, k, D.Handle.of(h, 0n, J.Jobs.tag(more, k)))}

def Service.queue(s: Service, k: P.Key(), h: P.Root) -> Service:
  match s:
    case Service.live{w}:
      Service.live{Worker.queue(w, k, h)}
    case Service.flight{w}:
      Service.flight{Worker.queue(w, k, h)}
    case _:
      Service.wrong{}

def Service.cancel(k: P.Key(), cancel: Bool, m: Maybe<&2, J.Job>) -> D.Cmd:
  match m:
    case Some{J.Job.open{_}}:
      Bool.pick(D.Cmd, cancel, D.Cmd.cancel{k}, D.Cmd.idle{})
    case Some{J.Job.ready{_, _, _}}:
      D.Cmd.taken{k}
    case None{}:
      D.Cmd.idle{}

def Worker.close(w: Worker, +k: P.Key(), +cancel: Bool) -> Worker:
  match w:
    case Worker{slot, g, +js, c}:
      Worker{slot, g, J.Jobs.remove(js, k, cancel), J.Mail.close(c, k, Service.cancel(k, cancel, J.Jobs.get(js, k)))}

def Service.close(s: Service, k: P.Key(), cancel: Bool) -> Service:
  match s:
    case Service.flight{w}:
      Service.flight{Worker.close(w, k, cancel)}
    case Service.live{w}:
      Service.live{Worker.close(w, k, cancel)}
    case Service.closed{slot, js}:
      Service.closed{slot, J.Jobs.remove(js, k, cancel)}
    case other:
      other

def Service.returned(s: Service, release: P.Pool -> P.Pool) -> Service:
  match s:
    case Service.live{Worker{slot, g, js, mail}}:
      Service.live{Worker{slot, g, J.Jobs.returned(js, release), mail}}
    case Service.flight{Worker{slot, g, js, mail}}:
      Service.flight{Worker{slot, g, J.Jobs.returned(js, release), mail}}
    case Service.closed{slot, js}:
      Service.closed{slot, J.Jobs.returned(js, release)}
    case other:
      other

def Dispatch.idle(s: Service, change: H.Change) -> Dispatch:
  Dispatch{s, D.Cmd.idle{}, change, False{}}

def Service.closed.drop(slot: Nat, sent: J.Sent) -> After:
  match sent:
    case J.Sent{js, _, change}:
      After{Service.closed{slot, js}, change}

def Worker.loss(w: Worker, change: H.Change) -> After:
  match w:
    case Worker{slot, g, js, _}:
      Service.closed.drop(slot, J.Jobs.flush(J.Jobs.shutdown(js), P.Graph.end(g, change)))

# The machine has stopped. Pinned results may still be consumed.
def Service.loss(s: Service, change: H.Change) -> After:
  match s:
    case Service.live{w}:
      Worker.loss(w, change)
    case Service.flight{w}:
      Worker.loss(w, change)
    case other:
      After{other, change}

def Worker.fail(w: Worker, a: H.Answer, change: H.Change) -> After:
  match a:
    case H.Answer.refused{}:
      Worker.loss(w, change)
    case H.Answer.lost{}:
      Worker.loss(w, change)
    case H.Answer.out_of_memory{}:
      Worker.loss(w, change)
    case H.Answer.out_of_stack{}:
      Worker.loss(w, change)
    case H.Answer.not_done{}:
      After{Service.short{}, change}
    case _:
      After{Service.wrong{}, change}

def Worker.sent(slot: Nat, g: P.Graph(), sent: J.Sent) -> Dispatch:
  match sent:
    case J.Sent{js, +cmd, change}:
      Dispatch{Service.flight{Worker{slot, g, js, J.Mail.new(D.Cmd.idle{})}}, cmd, change, K.Cmd.between(cmd)}

def Service.send(s: Service, change: H.Change, active: Bool) -> Dispatch:
  match s active:
    case Service.live{Worker{slot, g, js, c}} True{}:
      Worker.sent(slot, g, J.Jobs.send(js, J.Mail.command(c), change))
    case other _:
      Dispatch.idle(other, change)

def Service.dispatch(+s: Service, change: H.Change) -> Dispatch:
  Service.send(s, change, Service.active(s))

# A cancellation in the outgoing mail has not reached the helper yet.
# If that call finishes, acknowledge the result instead. A newly queued
# call may already have reused the same ticket.
def Taken.pair(left: Maybe<&2, D.Cmd>, right: Maybe<&2, D.Cmd>, a: D.Cmd, b: D.Cmd) -> Maybe<&2, D.Cmd>:
  match left right:
    case Some{x} None{}:
      Some{D.Cmd.both{x, b}}
    case None{} Some{y}:
      Some{D.Cmd.both{a, y}}
    case _ _:
      None{}

def Taken.of(c: D.Cmd, +k: P.Key()) -> Maybe<&2, D.Cmd>:
  match c:
    case D.Cmd.cancel{t}:
      Bool.pick(Maybe<&2, D.Cmd>, Nat.is_eq(P.Key.n(t), P.Key.n(k)), Some{D.Cmd.taken{k}}, None{})
    case D.Cmd.both{+a, +b}:
      Taken.pair(Taken.of(a, k), Taken.of(b, k), a, b)
    case _:
      None{}

def Mail.has(c: J.Mail, k: P.Key()) -> Bool:
  match c:
    case J.Mail{_, _, _, q, _}:
      Maybe.is_some(&2, J.Queued, P.Index.get(~J.Queued, q, k))

def Worker.late(slot: Nat, g: P.Graph(), js: J.Jobs, mail: J.Mail, reply: Maybe<&2, D.Cmd>) -> Service:
  match mail reply:
    case J.Mail{a, b, n, q, _} Some{c}:
      Service.live{Worker{slot, g, js, J.Mail{a, b, n, q, c}}}
    case _ None{}:
      Service.wrong{}

def Worker.save(slot: Nat, js: J.Jobs, mail: J.Mail, t: P.Key(), arg: D.Seal, +out: P.Root) -> Service:
  Service.live{Worker{slot, P.Root.graph(out), J.Jobs.save(js, t, arg, out), mail}}

def Worker.ready(l: R.Links, slot: Nat, g: P.Graph(), js: J.Jobs, +mail: J.Mail, t: P.Key(), a: P.Key(), job: Maybe<&2, J.Job>, queued: Bool) -> Service:
  match job queued:
    case Some{J.Job.open{arg}} False{}:
      Worker.save(slot, js, mail, t, arg, P.Root.give(H.Side.helper{}, l, a, g))
    case _ _:
      Worker.late(slot, g, js, mail, Taken.of(J.Mail.control(mail), t))

def Worker.publish(l: R.Links, slot: Nat, +js: J.Jobs, +mail: J.Mail, +t: P.Key(), a: P.Key(), applied: P.Applied) -> After:
  match applied:
    case P.Applied{g, change}:
      After{Worker.ready(l, slot, g, js, mail, t, a, J.Jobs.get(js, t), Mail.has(mail, t)), change}

def Worker.released(slot: Nat, js: J.Jobs, mail: J.Mail, applied: P.Applied) -> After:
  match applied:
    case P.Applied{g, change}:
      After{Service.live{Worker{slot, g, js, mail}}, change}

def Worker.retire(w: Worker, +us: P.Updates(), change: H.Change) -> After:
  match w:
    case Worker{slot, g, js, mail}:
      Worker.released(slot, J.Jobs.retire(js, us), mail, P.Updates.batch(us, g, change))

def Worker.local(w: Worker, t: P.Key()) -> Service:
  match w:
    case Worker{slot, g, js, mail}:
      Service.live{Worker{slot, g, js, J.Mail.plus(mail, D.Cmd.local{t})}}

def Worker.after(l: R.Links, h: D.Hook, w: Worker, change: H.Change) -> After:
  match h w:
    case D.Hook.pass{} same:
      After{Service.live{same}, change}
    case D.Hook.more{} same:
      After{Service.live{same}, change}
    case D.Hook.fork{False{}, Some{_}, t, _, _} same:
      After{Worker.local(same, t), change}
    case D.Hook.fork{True{}, Some{_}, _, _, _} same:
      After{Service.live{same}, change}
    case D.Hook.retire{True{}, us} same:
      Worker.retire(same, us, change)
    case D.Hook.retire{False{}, _} same:
      After{Service.live{same}, change}
    case D.Hook.ready{t, a, +us} Worker{slot, g, js, mail}:
      Worker.publish(l, slot, J.Jobs.retire(js, us), mail, t, a, P.Updates.batch(us, g, change))
    case D.Hook.low{} same:
      After{Service.live{same}, change}
    case D.Hook.end{o} same:
      Worker.fail(same, o, change)
    case _ _:
      After{Service.wrong{}, change}

def Service.after(l: R.Links, s: Service, h: D.Hook, change: H.Change) -> After:
  match s:
    case Service.flight{w}:
      Worker.after(l, h, w, change)
    case _:
      After{Service.wrong{}, change}

def Service.finish(l: R.Links, s: Service, reply: H.Answer, change: H.Change) -> After:
  Service.after(l, s, D.Hook.of(reply), change)

def Service.closed.drain(slot: Nat, sent: J.Sent) -> Dispatch:
  match sent:
    case J.Sent{js, _, change}:
      Dispatch.idle(Service.closed{slot, js}, change)

def Service.drain(s: Service, extra: D.Cmd, change: H.Change) -> Dispatch:
  match s:
    case Service.live{Worker{slot, g, +js, mail}}:
      notes = D.Cmd.plus(extra, J.Jobs.taken(js, J.Mail.control(mail)))
      Worker.sent(slot, g, J.Jobs.send(J.Jobs.drain(js), D.Cmd.drain{notes}, change))
    case Service.closed{slot, js}:
      Service.closed.drain(slot, J.Jobs.flush(J.Jobs.drain(js), change))
    case Service.flight{_}:
      Dispatch.idle(Service.wrong{}, change)
    case other:
      Dispatch.idle(other, change)

def Service.drained(s: Service, h: D.Hook, change: H.Change) -> After:
  match s h:
    case Service.flight{w} D.Hook.drained{us}:
      Worker.retire(w, us, change)
    case Service.flight{w} D.Hook.disposed{why}:
      Worker.fail(w, why, change)
    case Service.flight{w} D.Hook.end{why}:
      Worker.fail(w, why, change)
    case _ _:
      After{Service.wrong{}, change}

def Service.ack(s: Service, reply: H.Answer, change: H.Change) -> After:
  Service.drained(s, D.Hook.of(reply), change)

def Service.released(wrap: J.Jobs -> Service, sent: J.Sent) -> Dispatch:
  match sent:
    case J.Sent{js, notes, change}:
      Dispatch{wrap(js), notes, change, False{}}

def Service.notice(s: Service, change: H.Change) -> Dispatch:
  match s:
    case Service.live{Worker{slot, g, js, mail}}:
      Service.released(tasks => Service.live{Worker{slot, g, tasks, mail}}, J.Jobs.notice(js, change))
    case Service.flight{Worker{slot, g, js, mail}}:
      Service.released(tasks => Service.flight{Worker{slot, g, tasks, mail}}, J.Jobs.notice(js, change))
    case Service.closed{slot, js}:
      Service.released(tasks => Service.closed{slot, tasks}, J.Jobs.notice(js, change))
    case other:
      Dispatch.idle(other, change)
