# roles: what the messages of a role make of its state
# ====================================================
#
# Three places of the code end a step with a message: an offer of main, main when it waits for the answer of an offer, and the end of
# the step of a helper. Here is what each one says in the words of state.bend: from the state while the program runs to the state
# between two steps, for the new talk. The memory has all that the entries of the message name, so the law reads them.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../names.bend as Nm
import ../slots.bend as Sl
import ../block.bend as Bl
import ../main.bend as Ma
import ../worker.bend as Wo
import ./names_spec.bend as Ns
import ./block_spec.bend as S
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./main_row_spec.bend as Mr
import ./said_base.bend as Sb
import ./said_wait.bend as Sw
import ./offer_open.bend as Op
import ./offer_off.bend as Oo
import ./offer_item.bend as Oi
import ./offer_say.bend as Os
import ./pack_spec.bend as Ps
import ./pack_write.bend as Pw
import ./pack_inv.bend as Pi

# What they have in common
# ------------------------

# the run e ended with no memory, which only a run can come to whose memory is not known
def Memory(l: Gc.Lim, +e: Nt.Res) -> Data:
  Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, Hp.Ex(Nt.State, s => {e == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}))

def Fix.lim(x: Ss.Fix) -> Gc.Lim:
  match x:
    case Ss.Fix{_, l, _, _, _}:
      l

# the functions gs have the code that makes the memory grow
def Fix.ensures(x: Ss.Fix, +gs: List<&2, Nt.Fun>) -> Data:
  match x:
    case Ss.Fix{y, _, _, _, _}:
      Sb.Has.ensure(y, gs)

# the memory may have k words past the last cell of h
def Here.space(x: Ss.Fix, +k: Nat, h: Ss.Here) -> Data:
  match x h:
    case Ss.Fix{+y, +l, +max, _, _} Ss.Here{_, +r, _, _, _}:
      Sb.Space(y, l, max, Nat.add(k, Hp.Regs.free(y, r)))

# the step ends with the message w in the heap k
def Here.says(+w: Ro.Tell, +e: Nt.Res, +k: Ss.Here) -> Data:
  Gc.And({e == Nt.Res.ret{Nt.Status.more(), Ss.Here.state(k)} : Nt.Res}, Sb.Says(w, Ss.Here.state(k)))

# the law reads the entries es, whatever the program p is
def Here.sent(+bn: B.Names, +es: List<&2, Ro.Entry>, +t: Ro.Talk, +k: Ss.Here, +s: Ro.Sent) -> Type:
  @+p: Nt.Program -> {Ro.Entries.read(~Sa.Cell, ~x => a => n => Sa.Cell.read(x, a, n), es, bn, Sa.Cell{p, Ss.Here.state(k)}, Some{Ro.Talk.sent(t)}) == Some{s} : Maybe<&2, Ro.Sent>}

# An offer of main
# ----------------

# the talk after the offer o with the ticket n, whose block is at sp
def Talk.offered(t: Ro.Talk, +n: Nat, +sp: Ro.Spot, +o: Pa.Offer) -> Ro.Talk:
  match t:
    case Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, Ro.Table.put(~B.Item, sent, 0, B.Item.call{o}), Con{sp, lent}, wait, Ro.Table.put(~Ro.Open, open, U32.from_nat(n), Ro.Open{None{}, o}), work, rest, asked}

def Offer.sent(t: Ro.Talk, +sp: Ro.Spot, +o: Pa.Offer) -> Ro.Sent:
  match t:
    case Ro.Talk{_, sent, lent, _, _, _, _, _}:
      Ro.Sent{Ro.Table.put(~B.Item, sent, 0, B.Item.call{o}), Con{sp, lent}}

# the ticket of the next offer
def Rows.ticket(rs: List<&2, Sa.Row>) -> Nat:
  1n+List.length(&2, Th.Mine, Sa.Rows.mines(rs))

# the offer of the frame f of the values vs, of which mask says those that the block leaves out
def Offer.of(+f: Nt.Fn, +vs: Fl.Val, +mask: U32) -> Pa.Offer:
  Pa.Offer{f, Oi.Values(vs, mask, 1n, Fl.Val.nil{}), Con{0n, Oi.Holes(vs, mask, 1n, Nil{})}}

# what main has at the site of the call c, whose function is g: the frame u on top, which can wait, with the function cut that takes the value of its
# call. The call of u is at the place path of the program, k values before its last one
type Site is Data:
  Site{c: Ss.Call, u: Nt.Fn, vs: Fl.Val, name: U32, mask: U32, cut: Nt.Fn, path: Pa.Path, k: Nat, real: Pa.Offer}

def Site.held(s: Site) -> Sa.Held:
  match s:
    case Site{_, +u, +vs, _, +mask, cut, path, k, real}:
      Sa.Held{cut, path, k, real, Th.Mine{Offer.of(u, vs, mask), Th.Now.open{}}}

def Site.call(s: Site) -> Ss.Call:
  match s:
    case Site{c, _, _, _, _, _, _, _, _}:
      c

# the rows with the frame on top, before the offer and after it
def Site.rows(s: Site, offered: Bool, rs: List<&2, Sa.Row>) -> List<&2, Sa.Row>:
  match s:
    case Site{c, +u, +vs, name, +mask, cut, path, k, real}:
      Con{Sa.Row{Fl.Frame{u, vs}, Bool.pick(Maybe<&2, Sa.Held>, offered, Some{Site.held(Site{c, u, vs, name, mask, cut, path, k, real})}, None{})}, rs}

def Site.offer(s: Site) -> Pa.Offer:
  match s:
    case Site{_, u, vs, _, mask, _, _, _, _}:
      Offer.of(u, vs, mask)

# how the code gets there (Ma.Site.jump). n: how many words the call has
def Site.fine(+bn: B.Names, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +s: Site, +n: Nat) -> Data:
  match s:
    case Site{+c, +u, +vs, +name, +mask, +cut, +path, +k, +real}:
      Gc.And(Gc.And({B.Names.fn(bn, name) == Some{u} : Maybe<&2, Nt.Fn>}, Gc.Le(Fl.Val.length(vs), 31n)), Gc.And(Gc.And(Ss.T(Sa.Call.ends_with_frames(c)), Gc.Lt(n, Ma.Args.most())),
        Sa.Held.fine(cs, run, Fl.Frame{u, vs}, Site.held(Site{c, u, vs, name, mask, cut, path, k, real}))))

# the words of the call, and those that the site adds
def Site.words(s: Site, +n: Nat, +ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match s:
    case Site{c, _, _, name, mask, cut, _, _, _}:
      List.append(&2, Nt.Wd, ws, [Nt.Wd.hdr{2n+n, Ss.Call.fn(c)}, S.Wd.u32(name), S.Wd.u32(mask), Nt.Wd.fun{cut}])

# the function that a goto of the call c uses
def Site.go(s: Site, +n: Nat) -> Ss.Go:
  Ss.Go.goto{Nt.Wd.hdr{2n+n, Ss.Call.fn(Site.call(s))}}

# the number of the functions of the codec of blocks
def Blocks.count(+b: Nat, +ns: Nm.Names) -> Nat:
  List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()))

def Built.names(w: Mr.Built) -> Nm.Names:
  match w:
    case Mr.Built{_, ns, _}:
      ns

def Built.pays(w: Mr.Built) -> Data:
  match w:
    case Mr.Built{_, _, +pays}:
      Oo.Fine(pays)

def Fix.max(x: Ss.Fix) -> Nat:
  match x:
    case Ss.Fix{_, _, max, _, _}:
      max

# steps for an offer: its loops go over the values, the words of the block, the slots and the memory
def Offer.steps(+ns: Nm.Names, +max: Nat) -> Nat:
  Nat.add(S.Steps(Nat.add(33n, Ma.Offer.words()), ns), Nat.add(64n+max, U32.to_nat(Sl.Slots.count())))

# the program goes on with its call, with q steps
def Offer.off(r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Site, +rs: List<&2, Sa.Row>, +n: Nat, +ws: List<&2, Nt.Wd>, +q: Nat, +e: Nt.Res) -> Type:
  match r:
    case Sa.Role{+x, +gs, +b, +sl, +cs, +qr}:
      Sigma<Ss.Here, k => {e == Ss.Go.run(q, Site.go(s, n), ws, Ss.Here.state(k), gs) : Nt.Res} &
        Sa.Main.runs(Sa.Role{x, gs, b, sl, cs, qr}, run, p, Sa.Now.call{Site.call(s)}, Site.rows(s, False{}, rs), t, Site.go(s, n), ws, k)>

# the step ends with the offer, whose block has j bytes at the word z
def Offer.made(+bn: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Site, +rs: List<&2, Sa.Row>, +e: Nt.Res) -> Type:
  +o = Site.offer(s)
  +i = Rows.ticket(rs)
  Sigma<Nat, z => Sigma<Nat, j => Sigma<Ss.Here, k => Here.says(Os.Tell(i, z, j), e, k) &
    Here.sent(bn, [Ro.Entry.block{Ro.Spot{Nat.mul(8n, z), j}, 0, Nil{}}], t, k, Offer.sent(t, Ro.Spot{Nat.mul(8n, z), j}, o)) &
    Sa.Main.rests(r, run, Talk.offered(t, i, Ro.Spot{Nat.mul(8n, z), j}, o), p, Sa.Rest.offered{Site.call(s)}, Site.rows(s, True{}, rs), k)>>>

# 14. AN OFFER: main has a call c, and room for its words in the nursery. It goes on with c, or the step ends with the offer of the frame on top
def Offer.is_right() -> Type:
  @+w: Mr.Built -> @+bn: B.Names -> @+x: Ss.Fix -> @+gs: List<&2, Nt.Fun> -> @+b: Nat -> @+sl: Sl.Slots -> @+cs: List<&2, Cu.Cut> -> @+qr: Fs.Prog ->
  Mr.Main.built(w, bn, Sa.Role{x, gs, b, sl, cs, qr}) -> Built.pays(w) -> Fix.ensures(x, gs) ->
  @+run: Ro.Run -> @+t: Ro.Talk -> @+p: Sa.Place -> @+s: Site -> @+rs: List<&2, Sa.Row> -> @+n: Nat -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here ->
  {List.length(&2, Nt.Wd, ws) == n : Nat} -> Site.fine(bn, cs, run, s, n) ->
  Sa.Main.runs(Sa.Role{x, gs, b, sl, cs, qr}, run, p, Sa.Now.call{Site.call(s)}, Site.rows(s, False{}, rs), t, Ss.Go.jump{Ss.Call.fn(Site.call(s))}, ws, h) ->
  Ss.Here.room(h, 2n+n) -> Here.space(x, Nat.add(64n, Op.Want()), h) ->
  @+q: Nat -> Gc.Le(Offer.steps(Built.names(w), Fix.max(x)), q) -> @+e: Nt.Res ->
  {e == Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.offer(b, n, Blocks.count(b, Built.names(w)))}, Site.words(s, n, ws), Ss.Here.state(h), gs) : Nt.Res} ->
  Either<Memory(Fix.lim(x), e), Either<Offer.off(Sa.Role{x, gs, b, sl, cs, qr}, run, t, p, s, rs, n, ws, q, e), Offer.made(bn, Sa.Role{x, gs, b, sl, cs, qr}, run, t, p, s, rs, e)>>

# Main waits
# ----------

# the talk while main waits for the offer with the ticket n
def Talk.waits(t: Ro.Talk, +n: Nat) -> Ro.Talk:
  match t:
    case Ro.Talk{got, sent, lent, _, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, Ro.Wait.any{[U32.from_nat(n)]}, open, work, rest, asked}

def Talk.open(t: Ro.Talk) -> Ro.Table(Ro.Open):
  match t:
    case Ro.Talk{_, _, _, _, open, _, _, _}:
      open

def Rows.are_open(rs: List<&2, Sa.Row>) -> Data:
  match rs:
    case Con{Sa.Row{_, Some{Sa.Held{_, _, _, _, Th.Mine{_, Th.Now.open{}}}}}, _}:
      Unit
    case _:
      Empty

# the ticket of the last offer
def Rows.last(rs: List<&2, Sa.Row>) -> Nat:
  List.length(&2, Th.Mine, Sa.Rows.mines(rs))

def Wait.made(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +rs: List<&2, Sa.Row>, +e: Nt.Res) -> Type:
  +i = Rows.last(rs)
  Sigma<Ss.Here, k => Here.says(Sw.Tell(i), e, k) & {Ro.Opens.have_all([U32.from_nat(i)], Talk.open(t)) == True{} : Bool} &
    Sa.Main.rests(r, run, Talk.waits(t, i), p, Sa.Rest.waits{v}, rs, k)>

# MAIN WAITS: a value comes to the frame on top, whose offer has no answer. The step ends, and main waits for this offer
def Wait.is_right() -> Type:
  @+w: Mr.Built -> @+bn: B.Names -> @+x: Ss.Fix -> @+gs: List<&2, Nt.Fun> -> @+b: Nat -> @+sl: Sl.Slots -> @+cs: List<&2, Cu.Cut> -> @+qr: Fs.Prog ->
  Mr.Main.built(w, bn, Sa.Role{x, gs, b, sl, cs, qr}) -> Fix.ensures(x, gs) ->
  @+run: Ro.Run -> @+t: Ro.Talk -> @+p: Sa.Place -> @+v: Fl.Val -> @+rs: List<&2, Sa.Row> -> @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here ->
  Rows.are_open(rs) -> Sa.Main.runs(Sa.Role{x, gs, b, sl, cs, qr}, run, p, Sa.Now.give{v}, rs, t, o, ws, h) ->
  Ss.Here.room(h, 3n) -> Here.space(x, 16n, h) ->
  @+q: Nat -> Gc.Le(5n+Fix.max(x), q) -> @+e: Nt.Res ->
  {e == Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.join(b)}, ws, Ss.Here.state(h), gs) : Nt.Res} ->
  Either<Memory(Fix.lim(x), e), Wait.made(Sa.Role{x, gs, b, sl, cs, qr}, run, t, p, v, rs, e)>

# The end of the step of a helper
# -------------------------------

# r is a helper with these functions. ns: the names of the program
def Work.built(+ns: Nm.Names, +bn: B.Names, r: Sa.Role) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Gc.And(Ns.Names.fine(ns), Hp.Ex(List<&2, B.Func>, us => {bn == Ns.Names.of(ns, us) : B.Names})), Gc.And(Ss.Fix.fine(x),
        Hp.Ex(Rt.Layout, +y => Gc.And(Gc.And({Mr.Role.y(Sa.Role{x, gs, b, s, cs, q}) == Sl.Layout.role(y) : Rt.Layout}, Gc.And({s == Sl.Slots.of(y) : Sl.Slots}, Mr.Slots.fit(y))),
          Hp.Ex(List<&2, Wo.Part>, ps => Gc.Funs.in(Wo.Role.funs(b, y, ns, ps), gs))))))

# the third word of each cell of a call that is done says how many words its value may have
def Dones.few(ds: List<&2, Th.Call>, +m: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{_, +rest}:
      Hp.Ex(Nat, a => Hp.Ex(Bool, u => Hp.Ex(Nat, n => Gc.And({w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}, Gc.And({Nt.Mem.get(m, 4n+a) == S.Wd.u32(U32.from_nat(n)) : Nt.Wd},
        Gc.And(Gc.Le(n, Wo.Value.words()), Dones.few(rest, m, Nt.Mem.get(m, 1n+a))))))))

def Here.few(+ds: List<&2, Th.Call>, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, _, _, _}:
      Dones.few(ds, m, Gc.Regs.next(r))

# WHEN THE STEP OF A HELPER ENDS, for the calls us. ds: the calls that are done, with the values vs; c: the call that did not come to its end, in the word w
def Work.ends(r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Maybe<&2, Ss.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +w: Nt.Wd, +h: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      +n = List.length(&2, Th.Call, ds)
      Gc.And(Sa.Work.keeps(Sa.Role{x, gs, b, s, cs, q}, t, run, ds, qs, h), Gc.And(Gc.And(Sa.Stop.fine(run, c, cs, Ss.Fix.bs(x), us), Sa.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us)),
        Gc.And(Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(ds, vs, z), Sa.Next.holds(h, z))), Here.few(ds, h)), Gc.And(Gc.And(Ss.Here.live(x, h), Ss.Here.holds(h, Sa.Stop.tree(b, c), w)),
          Gc.And(Gc.And(Sa.Low.at(h, Wo.Done.at(), n), Gc.Le(n, Wo.Done.most())), Sa.Work.talk(t))))))

# the talk after a note of a helper
def Note.next(n: Ro.Note, t: Ro.Talk) -> Ro.Talk:
  match n t:
    case Ro.Note.ready{+k, _} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked}
    case Ro.Note.none{+k} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked}
    case Ro.Note.fork{_, _, _} u:
      u
    case Ro.Note.drop{_} u:
      u

def Notes.next(ns: List<&2, Ro.Note>, t: Ro.Talk) -> Ro.Talk:
  match ns:
    case Nil{}:
      t
    case Con{n, rest}:
      Notes.next(rest, Note.next(n, t))

# the calls that are left after the notes
def Notes.works(ns: List<&2, Ro.Note>, us: Ro.Table(Pa.Offer)) -> Ro.Table(Pa.Offer):
  match ns:
    case Con{Ro.Note.ready{k, _}, rest}:
      Notes.works(rest, Ro.Table.del(~Pa.Offer, us, k))
    case Con{Ro.Note.none{k}, rest}:
      Notes.works(rest, Ro.Table.del(~Pa.Offer, us, k))
    case Con{Ro.Note.fork{_, _, _}, rest}:
      Notes.works(rest, us)
    case Con{Ro.Note.drop{_}, rest}:
      Notes.works(rest, us)
    case Nil{}:
      us

def Talk.with(t: Ro.Talk, s: Ro.Sent) -> Ro.Talk:
  match t s:
    case Ro.Talk{got, _, _, wait, open, work, rest, asked} Ro.Sent{sent, lent}:
      Ro.Talk{got, sent, lent, wait, open, work, rest, asked}

# the call with the ticket k is done, and has the value v
def Dones.have(ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +k: U32, +v: Fl.Val) -> Data:
  match ds vs:
    case Con{Th.Call{+t, _}, rest} Con{+u, more}:
      Gc.Alt(Gc.And({t == k : U32}, {u == Some{v} : Maybe<&2, Fl.Val>}), Dones.have(rest, more, k, v))
    case _ _:
      Empty

def Talk.has_work(t: Ro.Talk, +k: U32) -> Data:
  {Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, Sa.Talk.work(t), k)) == True{} : Bool}

def Talk.has_value(t: Ro.Talk, +at: U32, +v: Fl.Val) -> Data:
  match t:
    case Ro.Talk{_, sent, _, _, _, _, _, _}:
      {Ro.Item.value(Ro.Table.get(~B.Item, sent, at)) == Some{v} : Maybe<&2, Fl.Val>}

# each note is for a call that the talk has then. The block of a value has what the program of a pair sends for this value
def Notes.fine(ns: List<&2, Ro.Note>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +t: Ro.Talk) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{Ro.Note.ready{+k, +at}, rest}:
      Gc.And(Gc.And(Talk.has_work(t, k), Hp.Ex(Fl.Val, v => Gc.And(Dones.have(ds, vs, k, v), Talk.has_value(t, at, S.Val.sent(v))))), Notes.fine(rest, ds, vs, Note.next(Ro.Note.ready{k, at}, t)))
    case Con{Ro.Note.none{+k}, rest}:
      Gc.And(Talk.has_work(t, k), Notes.fine(rest, ds, vs, Note.next(Ro.Note.none{k}, t)))
    case Con{Ro.Note.fork{_, _, _}, _}:
      Empty
    case Con{Ro.Note.drop{_}, _}:
      Empty

# the message says all calls of ds, and the state between two steps is that of the talk after it
def Finish.made(+bn: B.Names, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Maybe<&2, Ss.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +e: Nt.Res) -> Type:
  Sigma<List<&2, Ro.Entry>, es => Sigma<List<&2, Ro.Note>, ns => Sigma<Ro.Sent, s => Sigma<Ss.Here, k =>
    Here.says(Ro.Tell{es, ns, Ro.Last.go{}}, e, k) & Here.sent(bn, es, t, k, s) & Notes.fine(ns, ds, vs, Talk.with(t, s)) &
      Sa.Work.rests(r, Notes.next(ns, Talk.with(t, s)), Notes.works(ns, us), run, c, qs, k)>>>>

# the words for the blocks of n calls, and for the message
def Finish.words(+n: Nat) -> Nat:
  Nat.add(Nat.mul(n, Pw.V()), Nat.add(Pw.Want(), Nat.add(1n, Nat.mul(8n, n))))

# steps for each call that is done, and for the longest loop
def Finish.steps(+ns: Nm.Names, +max: Nat) -> Nat:
  Nat.add(S.Steps(Pw.V(), ns), Nat.add(1024n, max))

# 18. THE END OF THE STEP OF A HELPER
def Finish.is_right() -> Type:
  @+nm: Nm.Names -> @+bn: B.Names -> @+x: Ss.Fix -> @+gs: List<&2, Nt.Fun> -> @+b: Nat -> @+sl: Sl.Slots -> @+cs: List<&2, Cu.Cut> -> @+qr: Fs.Prog ->
  Work.built(nm, bn, Sa.Role{x, gs, b, sl, cs, qr}) -> Fix.ensures(x, gs) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+run: List<&2, Th.Call> -> @+c: Maybe<&2, Ss.Call> -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() -> @+w: Nt.Wd -> @+h: Ss.Here ->
  Work.ends(Sa.Role{x, gs, b, sl, cs, qr}, t, us, run, c, ds, vs, qs, w, h) -> Here.space(x, Finish.words(List.length(&2, Th.Call, ds)), h) ->
  @+q: Nat -> Gc.Le(Finish.steps(nm, Fix.max(x)), q) -> @+e: Nt.Res ->
  {e == Gc.Fn.run(2n+Nat.add(List.length(&2, Th.Call, ds), q), Nt.Fn.rt{Wo.Code.finish(b)}, [w], Ss.Here.state(h), gs) : Nt.Res} ->
  Either<Memory(Fix.lim(x), e), Finish.made(bn, Sa.Role{x, gs, b, sl, cs, qr}, t, us, run, c, ds, vs, qs, e)>
