# A slice of the resident SPIR-V machine
# ======================================
#
# What the pair needs of its SPIR-V side: a machine that a run comes to has whole pages, and a slice that gives a reply changes no byte that is not safe to write.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../Pair/Model/host.bend as H
import ../../../Pair/Model/proofs/facts.bend as F
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../host.bend as Sh
import ../impl.bend as S
import ../shared/dispatch.bend as Ds
import ../shared/lane.bend as Ln
import ../shared/memory.bend as Mm
import ./guard.bend as Gu
import ./keep.bend as Kp
import ./pages.bend as Pg
import ./room.bend as Rm
import ./serve.bend as Se
import ./slice.bend as Sl
import ./up.bend as Up
import ./writes.bend as Wr

# Machines
# --------

def Paged(m: Se.MB()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{b}:
      Up.Paged(Mm.Buffer.size(b))

# a machine that a run comes to
def Sized(x: Sh.Spirv.Resident) -> Data:
  match x:
    case Sh.Spirv.Resident.live{S.Spirv.Host{_, _, most}, S.Spirv.State{Ds.Run.on{_, bs}, _, _, _, _, _, _}}:
      K.P2(Pg.Low(most), Paged(Mm.Buffers.at(bs, 1)))
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.unsupported{}, _, _, _, _, _, _}}:
      Unit
    case Sh.Spirv.Resident.new{_, _}:
      Unit
    case Sh.Spirv.Resident.closed{_}:
      Unit

# A step
# ------

def joined(+live: H.Live, +lo: Nat, +hi: Nat, +m0: Se.MB(), +m: Se.MB(), r: Ds.Run, g: Up.Ups(live, m0, m), h: Wr.On(live, lo, hi, m, r)) -> Se.Held(live, m0, r):
  match r:
    case Ds.Run.unsupported{}:
      Unit{}
    case Ds.Run.on{_, +bs}:
      Up.ups.trans(live, m0, m, Mm.Buffers.at(bs, 1), g, Up.stays.ups(live, lo, hi, m, Mm.Buffers.at(bs, 1), h))

def left(+live: H.Live, +lo: Nat, +hi: Nat, +m0: Se.MB(), +m: Se.MB(), +w: Sh.Spirv.Window, n: S.Spirv.Next, g: Up.Ups(live, m0, m), hw: Se.Win(live, w), h: Gu.Leaves(live, lo, hi, m, n)) -> Se.Fine(live, m0, w, n):
  match n:
    case S.Spirv.Next.end{_}:
      Unit{}
    case S.Spirv.Next.go{S.Spirv.State{+r, _, _, _, _, _, _}}:
      (joined(live, lo, hi, m0, m, r, g, h), hw)

# a step of a lane maps no window
def window.lanes(w: Sh.Spirv.Window, +l: Ln.Lane, +more: Wr.Lanes(), +bs: Mm.Buffers, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +ins: Gu.Bss(), +reqs: Gu.Bss()) ->
  {Sh.Spirv.window(w, S.Spirv.State{Ds.Run.on{Con{l, more}, bs}, c, order, rounds, grows, ins, reqs}) == w : Sh.Spirv.Window}:
  match w:
    case Sh.Spirv.Window.local{}:
      {==}
    case Sh.Spirv.Window.request{}:
      {==}
    case Sh.Spirv.Window.mapped{_, _, _, _}:
      {==}

def window.host(w: Sh.Spirv.Window, +bs: Mm.Buffers, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), ins: Gu.Bss(), +reqs: Gu.Bss()) ->
  {Sh.Spirv.window(w, S.Spirv.State{Ds.Run.on{Nil{}, bs}, c, order, rounds, grows, ins, reqs}) == Se.Next(w, S.Spirv.control(bs, 0), S.Spirv.control(bs, 3), S.Spirv.control(bs, 4), ins) : Sh.Spirv.Window}:
  match w ins:
    case Sh.Spirv.Window.local{} Nil{}:
      {==}
    case Sh.Spirv.Window.local{} Con{_, _}:
      {==}
    case Sh.Spirv.Window.request{} Nil{}:
      {==}
    case Sh.Spirv.Window.request{} Con{_, _}:
      {==}
    case Sh.Spirv.Window.mapped{_, _, _, _} Nil{}:
      {==}
    case Sh.Spirv.Window.mapped{_, _, _, _} Con{_, _}:
      {==}

def asks(+live: H.Live, +w: Sh.Spirv.Window, +bs: Mm.Buffers, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), ins: Gu.Bss(), +reqs: Gu.Bss(),
  h: {Sh.Spirv.allowed(live, w, S.Spirv.State{Ds.Run.on{Nil{}, bs}, c, order, rounds, grows, ins, reqs}) == True{} : Bool}) -> Se.Asks(live, S.Spirv.control(bs, 0), S.Spirv.control(bs, 3), S.Spirv.control(bs, 4), ins):
  match ins:
    case Nil{}:
      {==}
    case Con{_, _}:
      h

# LEMMA: each step that the guard lets pass
def step(+live: H.Live, +m0: Se.MB(), +w: Sh.Spirv.Window, +h: S.Spirv.Host, r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +ins: Gu.Bss(), +reqs: Gu.Bss(), +hm: Pg.Low(S.Spirv.Host.most(h)),
  +ok: {Sh.Spirv.allowed(live, w, S.Spirv.State{r, c, order, rounds, grows, ins, reqs}) == True{} : Bool}, g: Se.Held(live, m0, r), hw: Se.Win(live, w)) ->
  Se.Fine(live, m0, Sh.Spirv.window(w, S.Spirv.State{r, c, order, rounds, grows, ins, reqs}), S.Spirv.step(S.Spirv.State{r, c, order, rounds, grows, ins, reqs}, h)):
  match r:
    case Ds.Run.unsupported{}:
      Unit{}
    case Ds.Run.on{Con{+l, +more}, +bs}:
      +x = {S.Spirv.State{Ds.Run.on{Con{l, more}, bs}, c, order, rounds, grows, ins, reqs} : S.Spirv.State}
      %Equal.sym(Sh.Spirv.Window, Sh.Spirv.window(w, x), w, window.lanes(w, l, more, bs, c, order, rounds, grows, ins, reqs)) : Se.Fine(live, m0, _, S.Spirv.step(x, h))
      left(live, Gu.Window.lo(w), Gu.Window.hi(w), m0, Mm.Buffers.at(bs, 1), w, S.Spirv.step(x, h), g, hw, Gu.lanes(live, w, l, more, bs, c, order, rounds, grows, ins, reqs, h, ok))
    case Ds.Run.on{Nil{}, +bs}:
      +x = {S.Spirv.State{Ds.Run.on{Nil{}, bs}, c, order, rounds, grows, ins, reqs} : S.Spirv.State}
      +s = S.Spirv.control(bs, 0)
      +a = S.Spirv.control(bs, 3)
      +n = S.Spirv.control(bs, 4)
      %Equal.sym(Sh.Spirv.Window, Sh.Spirv.window(w, x), Se.Next(w, s, a, n, ins), window.host(w, bs, c, order, rounds, grows, ins, reqs)) : Se.Fine(live, m0, _, S.Spirv.step(x, h))
      Se.serve(s, live, m0, w, h, bs, a, n, order, rounds, grows, ins, reqs, hm, asks(live, w, bs, c, order, rounds, grows, ins, reqs, ok), g, hw)

# A slice
# -------

# a slice that ended, from the memory m0 on
def Ends(-live: H.Live, -h: S.Spirv.Host, m0: Se.MB(), p: Gu.Slice()) -> Type:
  match p:
    case None{}:
      Unit
    case Some{H.Pulse.end{_, _}}:
      Unit
    case Some{H.Pulse.reply{Sh.Spirv.Resident.live{h2, S.Spirv.State{Ds.Run.on{_, bs}, _, _, _, _, _, _}}, _}}:
      {h2 == h : S.Spirv.Host} & Up.Ups(live, m0, Mm.Buffers.at(bs, 1))
    case Some{H.Pulse.reply{_, _}}:
      Empty

def unmapped(m: Se.MB(), +live: H.Live, +m0: Se.MB(), +a: U32, +zeros: Se.Bs(), +ls: Wr.Lanes(), +bs: Mm.Buffers, +e: {Mm.Buffers.at(bs, 1) == m : Se.MB()}, g: Up.Ups(live, m0, m), hw: @+b: Mm.Buffer -> Kp.Stay(live, 0n, 0n, b, S.Spirv.write(zeros, Ln.U32.div4(a), b))) ->
  Se.Held(live, m0, Maybe.default(&2, Ds.Run, Maybe.map(&2, Mm.Buffer, Ds.Run, b => Ds.Run.on{ls, Mm.Buffers.with(bs, 1, S.Spirv.write(zeros, Ln.U32.div4(a), b))}, m), Ds.Run.unsupported{})):
  match m:
    case None{}:
      Unit{}
    case Some{+b}:
      +d = S.Spirv.write(zeros, Ln.U32.div4(a), b)
      Up.ups.trans(live, m0, Some{b}, Mm.Buffers.at(Mm.Buffers.with(bs, 1, d), 1), g,
        (%e : Up.Ups(live, _, Mm.Buffers.at(Mm.Buffers.with(bs, 1, d), 1)); Up.with(live, bs, 1, b, d, e, Up.stay.up(live, 0n, 0n, b, d, hw(b)))))

def unmap(+live: H.Live, +m0: Se.MB(), w: Sh.Spirv.Window, r: Ds.Run, g: Se.Held(live, m0, r), hw: Se.Win(live, w)) -> Se.Held(live, m0, Sh.Spirv.unmap(w, r)):
  match w r:
    case Sh.Spirv.Window.local{} Ds.Run.unsupported{}:
      Unit{}
    case Sh.Spirv.Window.local{} Ds.Run.on{_, _}:
      g
    case Sh.Spirv.Window.request{} Ds.Run.unsupported{}:
      Unit{}
    case Sh.Spirv.Window.request{} Ds.Run.on{_, _}:
      Unit{}
    case Sh.Spirv.Window.mapped{_, _, _, _} Ds.Run.unsupported{}:
      Unit{}
    case Sh.Spirv.Window.mapped{+a, _, _, +zeros} Ds.Run.on{+ls, +bs}:
      unmapped(Mm.Buffers.at(bs, 1), live, m0, a, zeros, ls, bs, {==}, g, hw)

def accept(+live: H.Live, +m0: Se.MB(), +h: S.Spirv.Host, r: Ds.Run, -c: Ln.Code, -order: List<&2, Nat>, -rounds: Gu.Rounds(), -grows: Gu.Grows(), -req: Se.Bs(), g: Se.Held(live, m0, r)) ->
  Ends(live, h, m0, Some{Sh.Spirv.accept(h, r, c, order, rounds, grows, req)}):
  match r:
    case Ds.Run.unsupported{}:
      Unit{}
    case Ds.Run.on{_, _}:
      ({==}, g)

def stepped(ok: Bool, +live: H.Live, +m0: Se.MB(), +p: Nat, +w: Sh.Spirv.Window, +h: S.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +ins: Gu.Bss(), +hm: Pg.Low(S.Spirv.Host.most(h)),
  +e: {Sh.Spirv.allowed(live, w, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}) == ok : Bool}, g: Se.Held(live, m0, r), hw: Se.Win(live, w),
  go: Se.Fine(live, m0, Sh.Spirv.window(w, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}), S.Spirv.step(S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}, h)) ->
    Ends(live, h, m0, Sh.Spirv.advance(live, p, Sh.Spirv.window(w, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}), h, S.Spirv.step(S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}, h)))) ->
  Ends(live, h, m0, Gu.Step(live, p, w, h, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}, ok)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      go(step(live, m0, w, h, r, c, order, rounds, grows, ins, Nil{}, hm, e, g, hw))

# LEMMA: a slice of any number of steps
def advance(+live: H.Live, +m0: Se.MB(), f: Nat, +w: Sh.Spirv.Window, +h: S.Spirv.Host, n: S.Spirv.Next, +hm: Pg.Low(S.Spirv.Host.most(h)), t: Se.Fine(live, m0, w, n)) -> Ends(live, h, m0, Sh.Spirv.advance(live, f, w, h, n)):
  match f n:
    case 0n S.Spirv.Next.end{_}:
      Unit{}
    case 1n+_ S.Spirv.Next.end{_}:
      Unit{}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Nil{}}}:
      Unit{}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Nil{}}}:
      Unit{}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Con{_, _}}}}:
      Unit{}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Con{_, _}}}:
      Unit{}
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Con{_, _}}}}:
      Unit{}
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Con{_, _}}}:
      Unit{}
    case 0n S.Spirv.Next.go{S.Spirv.State{+r, +c, +order, +rounds, +grows, Nil{}, Con{+req, Nil{}}}}:
      (g, hw) = t
      accept(live, m0, h, Sh.Spirv.unmap(w, r), c, order, rounds, grows, req, unmap(live, m0, w, r, g, hw))
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{+r, +c, +order, +rounds, +grows, Nil{}, Con{+req, Nil{}}}}:
      (g, hw) = t
      accept(live, m0, h, Sh.Spirv.unmap(w, r), c, order, rounds, grows, req, unmap(live, m0, w, r, g, hw))
    case 1n++p S.Spirv.Next.go{S.Spirv.State{+r, +c, +order, +rounds, +grows, Nil{}, Nil{}}}:
      (g, hw) = t
      stepped(Sh.Spirv.allowed(live, w, S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}), live, m0, p, w, h, r, c, order, rounds, grows, Nil{}, hm, {==}, g, hw,
        q => advance(live, m0, p, Sh.Spirv.window(w, S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}), h, S.Spirv.step(S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}, h), hm, q))
    case 1n++p S.Spirv.Next.go{S.Spirv.State{+r, +c, +order, +rounds, +grows, Con{+i, +more}, Nil{}}}:
      (g, hw) = t
      stepped(Sh.Spirv.allowed(live, w, S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}), live, m0, p, w, h, r, c, order, rounds, grows, Con{i, more}, hm, {==}, g, hw,
        q => advance(live, m0, p, Sh.Spirv.window(w, S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}), h, S.Spirv.step(S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}, h), hm, q))

# What the reply says of the machine
# ----------------------------------

def Mem(x: Sh.Spirv.Resident) -> Se.MB():
  match x:
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.on{_, bs}, _, _, _, _, _, _}}:
      Mm.Buffers.at(bs, 1)
    case _:
      None{}

def paged.fst(-live: H.Live, -b: Mm.Buffer, -d: Mm.Buffer, t: K.P2(Up.Longer(b, d), Up.Paged(Mm.Buffer.size(d))) & Kp.Same(live, 0n, 0n, b, d)) -> Up.Paged(Mm.Buffer.size(d)):
  (g, _) = t
  K.p2.snd(Up.Longer(b, d), Up.Paged(Mm.Buffer.size(d)), g)

def paged.up(+live: H.Live, m: Se.MB(), m2: Se.MB(), p: Paged(m), u: Up.Ups(live, m, m2)) -> Paged(m2):
  match m m2:
    case None{} None{}:
      Unit{}
    case None{} Some{+d}:
      Empty.absurd(Up.Paged(Mm.Buffer.size(d)), u)
    case Some{_} None{}:
      Unit{}
    case Some{+b} Some{+d}:
      paged.fst(live, b, d, u(p))

def sized.on(+live: H.Live, +h: S.Spirv.Host, h2: S.Spirv.Host, +m0: Se.MB(), +ls: Wr.Lanes(), +bs: Mm.Buffers, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +ins: Gu.Bss(), +reqs: Gu.Bss(), +hm: Pg.Low(S.Spirv.Host.most(h)), +hp: Paged(m0),
  t: {h2 == h : S.Spirv.Host} & Up.Ups(live, m0, Mm.Buffers.at(bs, 1))) -> Sized(Sh.Spirv.Resident.live{h2, S.Spirv.State{Ds.Run.on{ls, bs}, c, order, rounds, grows, ins, reqs}}):
  match h2:
    case S.Spirv.Host{+ps, +groups, +most}:
      (+e, u) = t
      ((%Equal.sym(S.Spirv.Host, S.Spirv.Host{ps, groups, most}, h, e) : Pg.Low(S.Spirv.Host.most(_)); hm), paged.up(live, m0, Mm.Buffers.at(bs, 1), hp, u))

# LEMMA: the machine of a reply
def sized.reply(+live: H.Live, +h: S.Spirv.Host, +m0: Se.MB(), y: Sh.Spirv.Resident, -q: Se.Bs(), +hm: Pg.Low(S.Spirv.Host.most(h)), +hp: Paged(m0), t: Ends(live, h, m0, Some{H.Pulse.reply{y, q}})) -> Sized(y):
  match y:
    case Sh.Spirv.Resident.new{_, _}:
      Unit{}
    case Sh.Spirv.Resident.closed{_}:
      Unit{}
    case Sh.Spirv.Resident.live{+h2, S.Spirv.State{Ds.Run.on{+ls, +bs}, +c, +order, +rounds, +grows, +ins, +reqs}}:
      sized.on(live, h, h2, m0, ls, bs, c, order, rounds, grows, ins, reqs, hm, hp, t)
    case Sh.Spirv.Resident.live{S.Spirv.Host{_, _, _}, S.Spirv.State{Ds.Run.unsupported{}, _, _, _, _, _, _}}:
      Unit{}

# The start of a program
# ----------------------

def first.paged(+code: List<&2, U32>) -> Paged(Mm.Buffers.at(S.Spirv.first(code), 1)):
  ({==}, {==})

# a reply says so of its machine
def Says(m0: Gu.Slice()) -> Data:
  match m0:
    case Some{H.Pulse.reply{y, _}}:
      Sized(y)
    case _:
      Unit

def says(+live: H.Live, +h: S.Spirv.Host, +m0: Se.MB(), p: Gu.Slice(), +hm: Pg.Low(S.Spirv.Host.most(h)), +hp: Paged(m0), t: Ends(live, h, m0, p)) -> Says(p):
  match p:
    case None{}:
      Unit{}
    case Some{H.Pulse.end{_, _}}:
      Unit{}
    case Some{H.Pulse.reply{+y, +q}}:
      sized.reply(live, h, m0, y, q, hm, hp, t)

def started(p: Maybe<&2, S.Spirv.Program>, ok: Bool, +live: H.Live, +w: Sh.Spirv.Window, +f: Nat, +m: Word(64n), +groups: Word(16n), +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +i: Se.Bs(), hw: Se.Win(live, w)) ->
  Says(Sh.Spirv.start(live, w, p, ok, f, m, groups, order, rounds, grows, i)):
  match p ok:
    case None{} True{}:
      Unit{}
    case None{} False{}:
      Unit{}
    case Some{_} False{}:
      Unit{}
    case Some{S.Spirv.Program{+ps, +code}} True{}:
      +h = {S.Spirv.Host{ps, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), S.Spirv.most(m)} : S.Spirv.Host}
      +bs = S.Spirv.first(code)
      +n = S.Spirv.dispatch(h, bs, order, rounds, grows, [i], Nil{})
      says(live, h, Mm.Buffers.at(bs, 1), Sh.Spirv.advance(live, f, w, h, n), Pg.most(m), first.paged(code),
        advance(live, Mm.Buffers.at(bs, 1), f, w, h, n, Pg.most(m), Se.dispatch(live, Mm.Buffers.at(bs, 1), w, h, bs, order, rounds, grows, [i], Nil{}, Up.ups.refl(live, Mm.Buffers.at(bs, 1)), hw)))

# The facts of the pair
# ---------------------

# what the pair starts a SPIR-V machine from, and the steps of a slice
type Setup is Data:
  Setup{f: Nat, w: T.Bytes(), d: S.Spirv.Driver}

def start(e: Setup, _: Nat) -> Maybe<&2, Sh.Spirv.Resident>:
  match e:
    case Setup{_, w, d}:
      Some{Sh.Spirv.Resident.new{w, d}}

# the window as the pair gives it (Pair/instances.bend)
def Seen(mapped: Bool) -> Sh.Spirv.Window:
  Bool.pick(Sh.Spirv.Window, mapped, Sh.Spirv.Window.request{}, Sh.Spirv.Window.local{})

def drive(e: Setup, _: Nat, live: H.Live, mapped: Bool, x: Sh.Spirv.Resident, i: T.Bytes()) -> Gu.Slice():
  match e:
    case Setup{f, _, _}:
      Sh.Spirv.drive(live, Seen(mapped), f, x, i)

def win(+live: H.Live, mapped: Bool) -> Se.Win(live, Seen(mapped)):
  match mapped:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

# LEMMA: a slice of a machine that runs, from its own memory on
def ends(+live: H.Live, +w: Sh.Spirv.Window, +f: Nat, +h: S.Spirv.Host, r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +i: Se.Bs(), +hm: Pg.Low(S.Spirv.Host.most(h)), hw: Se.Win(live, w)) ->
  Ends(live, h, Mem(Sh.Spirv.Resident.live{h, S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}}), Sh.Spirv.advance(live, f, w, h, S.Spirv.Next.go{S.Spirv.State{r, c, order, rounds, grows, [i], Nil{}}})):
  match r:
    case Ds.Run.unsupported{}:
      advance(live, None{}, f, w, h, S.Spirv.Next.go{S.Spirv.State{Ds.Run.unsupported{}, c, order, rounds, grows, [i], Nil{}}}, hm, (Unit{}, hw))
    case Ds.Run.on{+ls, +bs}:
      advance(live, Mm.Buffers.at(bs, 1), f, w, h, S.Spirv.Next.go{S.Spirv.State{Ds.Run.on{ls, bs}, c, order, rounds, grows, [i], Nil{}}}, hm, (Up.ups.refl(live, Mm.Buffers.at(bs, 1)), hw))

def dead.next(p: Nat, -live: H.Live, -w: Sh.Spirv.Window, -h: S.Spirv.Host) -> Says(Sh.Spirv.advance(live, p, w, h, S.Spirv.bad())):
  match p:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

# a machine that cannot go on gives no reply
def dead(+live: H.Live, +w: Sh.Spirv.Window, f: Nat, +h: S.Spirv.Host, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +i: Se.Bs()) ->
  Says(Sh.Spirv.advance(live, f, w, h, S.Spirv.Next.go{S.Spirv.State{Ds.Run.unsupported{}, c, order, rounds, grows, [i], Nil{}}})):
  match f:
    case 0n:
      Unit{}
    case 1n+p:
      dead.next(p, live, Sh.Spirv.window(w, S.Spirv.State{Ds.Run.unsupported{}, c, order, rounds, grows, [i], Nil{}}), h)

# each reply comes from a machine that is Sized
def sized.at(x: Sh.Spirv.Resident, +live: H.Live, +mapped: Bool, +f: Nat, +i: Se.Bs(), hx: Sized(x)) -> Says(Sh.Spirv.drive(live, Seen(mapped), f, x, i)):
  match x:
    case Sh.Spirv.Resident.new{+w, S.Spirv.Driver{+m, +grows, +ok, +rounds, +groups, +order}}:
      started(Maybe.bind(&2, List<&2, U32>, S.Spirv.Program, S.Spirv.words(w), ws => S.Spirv.program(ws)), ok, live, Seen(mapped), f, m, groups, order, rounds, grows, i, win(live, mapped))
    case Sh.Spirv.Resident.closed{_}:
      Unit{}
    case Sh.Spirv.Resident.live{S.Spirv.Host{+ps, +g, +most}, S.Spirv.State{Ds.Run.on{+ls, +bs}, +c, +order, +rounds, +grows, Nil{}, Nil{}}}:
      +h = {S.Spirv.Host{ps, g, most} : S.Spirv.Host}
      +hy = {hx : K.P2(Pg.Low(most), Paged(Mm.Buffers.at(bs, 1)))}
      +hm = K.p2.fst(Pg.Low(most), Paged(Mm.Buffers.at(bs, 1)), hy)
      says(live, h, Mm.Buffers.at(bs, 1), Sh.Spirv.advance(live, f, Seen(mapped), h, S.Spirv.Next.go{S.Spirv.State{Ds.Run.on{ls, bs}, c, order, rounds, grows, [i], Nil{}}}), hm, K.p2.snd(Pg.Low(most), Paged(Mm.Buffers.at(bs, 1)), hy),
        ends(live, Seen(mapped), f, h, Ds.Run.on{ls, bs}, c, order, rounds, grows, i, hm, win(live, mapped)))
    case Sh.Spirv.Resident.live{S.Spirv.Host{+ps, +g, +most}, S.Spirv.State{Ds.Run.unsupported{}, +c, +order, +rounds, +grows, Nil{}, Nil{}}}:
      dead(live, Seen(mapped), f, S.Spirv.Host{ps, g, most}, c, order, rounds, grows, i)
    case Sh.Spirv.Resident.live{_, S.Spirv.State{_, _, _, _, _, Con{_, _}, Nil{}}}:
      Unit{}
    case Sh.Spirv.Resident.live{_, S.Spirv.State{_, _, _, _, _, Con{_, _}, Con{_, _}}}:
      Unit{}
    case Sh.Spirv.Resident.live{_, S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, _}}}:
      Unit{}

def reply.sized(+p: Gu.Slice(), -y: Sh.Spirv.Resident, -q: Se.Bs(), h: Says(p), e: {p == Some{H.Pulse.reply{y, q}} : Gu.Slice()}) -> Sized(y):
  (%e : Says(_); h)

def sized.env(e: Setup, -k: Nat, +live: H.Live, +mapped: Bool, +x: Sh.Spirv.Resident, +i: Se.Bs(), hx: Sized(x)) -> Says(drive(e, k, live, mapped, x, i)):
  match e:
    case Setup{+f, _, _}:
      sized.at(x, live, mapped, f, i, hx)

def start.is(e: Setup, -k: Nat, +x: Sh.Spirv.Resident, h: {start(e, k) == Some{x} : Maybe<&2, Sh.Spirv.Resident>}) -> Sized(x):
  match e:
    case Setup{_, +w, +d}:
      (%K.some.inj(Sh.Spirv.Resident, Sh.Spirv.Resident.new{w, d}, x, h) : Sized(_); Unit{})

# FACT: the machine at the start is Sized
def start.sized() -> F.Start.sized(Setup, Sh.Spirv.Resident, start, Sized, _ => Unit):
  +e => +k => +x => _ => h => start.is(e, k, x, h)

# FACT: a slice that gives a reply keeps Sized
def drive.sized() -> F.Drive.sized(Setup, Sh.Spirv.Resident, drive, Sized):
  +e => +k => +t => +ps => +w => +x => +i => +y => +q => hx => h => reply.sized(drive(e, k, H.Live{k, t, ps}, w, x, i), y, q, sized.env(e, k, H.Live{k, t, ps}, w, x, i, hx), h)

# What a read gives after the slice
# ---------------------------------

def Read(m: Se.MB(), +a: Nat, +n: Nat) -> Maybe<&2, Se.Bs()>:
  Maybe.bind(&2, Mm.Buffer, Se.Bs(), m, b => Sh.Spirv.slice(a, n, b))

def reads.up(+live: H.Live, +b: Mm.Buffer, +d: Mm.Buffer, +a: Nat, +n: Nat, +bs: Se.Bs(), t: K.P2(Up.Longer(b, d), Up.Paged(Mm.Buffer.size(d))) & Kp.Same(live, 0n, 0n, b, d), hc: Sl.Closed(live, a, n),
  e: {Sh.Spirv.slice(a, n, b) == Some{bs} : Maybe<&2, Se.Bs()>}) -> {Sh.Spirv.slice(a, n, d) == Some{bs} : Maybe<&2, Se.Bs()>}:
  (+g, k) = t
  Sl.slice(live, a, n, b, d, bs, K.p2.fst(Up.Longer(b, d), Up.Paged(Mm.Buffer.size(d)), g), k, hc, e)

def reads.at(m: Se.MB(), m2: Se.MB(), +live: H.Live, +a: Nat, +n: Nat, +bs: Se.Bs(), hp: Paged(m), u: Up.Ups(live, m, m2), hc: Sl.Closed(live, a, n), e: {Read(m, a, n) == Some{bs} : Maybe<&2, Se.Bs()>}) ->
  {Read(m2, a, n) == Some{bs} : Maybe<&2, Se.Bs()>}:
  match m m2:
    case None{} None{}:
      e
    case None{} Some{+d}:
      Empty.absurd({Sh.Spirv.slice(a, n, d) == Some{bs} : Maybe<&2, Se.Bs()>}, u)
    case Some{_} None{}:
      Empty.absurd({None{} == Some{bs} : Maybe<&2, Se.Bs()>}, u)
    case Some{+b} Some{+d}:
      reads.up(live, b, d, a, n, bs, u(hp), hc, e)

def reads.of(+live: H.Live, -h: S.Spirv.Host, -h2: S.Spirv.Host, +m0: Se.MB(), +bs: Mm.Buffers, +a: Nat, +n: Nat, +out: Se.Bs(), hp: Paged(m0), t: {h2 == h : S.Spirv.Host} & Up.Ups(live, m0, Mm.Buffers.at(bs, 1)), hc: Sl.Closed(live, a, n),
  e: {Read(m0, a, n) == Some{out} : Maybe<&2, Se.Bs()>}) -> {Read(Mm.Buffers.at(bs, 1), a, n) == Some{out} : Maybe<&2, Se.Bs()>}:
  (_, u) = t
  reads.at(m0, Mm.Buffers.at(bs, 1), live, a, n, out, hp, u, hc, e)

def reads(y: Sh.Spirv.Resident, +live: H.Live, +h: S.Spirv.Host, +m0: Se.MB(), -q: Se.Bs(), +a: Nat, +n: Nat, +out: Se.Bs(), hp: Paged(m0), t: Ends(live, h, m0, Some{H.Pulse.reply{y, q}}), hc: Sl.Closed(live, a, n),
  e: {Read(m0, a, n) == Some{out} : Maybe<&2, Se.Bs()>}) -> {Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}:
  match y:
    case Sh.Spirv.Resident.new{_, _}:
      Empty.absurd({None{} == Some{out} : Maybe<&2, Se.Bs()>}, t)
    case Sh.Spirv.Resident.closed{_}:
      Empty.absurd({None{} == Some{out} : Maybe<&2, Se.Bs()>}, t)
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.unsupported{}, _, _, _, _, _, _}}:
      Empty.absurd({None{} == Some{out} : Maybe<&2, Se.Bs()>}, t)
    case Sh.Spirv.Resident.live{+h2, S.Spirv.State{Ds.Run.on{_, +bs}, _, _, _, _, _, _}}:
      reads.of(live, h, h2, m0, bs, a, n, out, hp, t, hc, e)

def is_reply(p: Gu.Slice()) -> Bool:
  match p:
    case Some{H.Pulse.reply{_, _}}:
      True{}
    case _:
      False{}

def no_reply(-G: Type, +o: Oc.Outcome, -y: Sh.Spirv.Resident, -q: Se.Bs(), e: {Some{Sh.Spirv.closed(o)} == Some{H.Pulse.reply{y, q}} : Gu.Slice()}) -> G:
  K.ff(G, Equal.cong(Gu.Slice(), Bool, p => is_reply(p), Some{Sh.Spirv.closed(o)}, Some{H.Pulse.reply{y, q}}, e))

def keeps.at(x: Sh.Spirv.Resident, +live: H.Live, +mapped: Bool, +f: Nat, +i: Se.Bs(), +y: Sh.Spirv.Resident, +q: Se.Bs(), +a: Nat, +n: Nat, +out: Se.Bs(), hx: Sized(x),
  e: {Sh.Spirv.drive(live, Seen(mapped), f, x, i) == Some{H.Pulse.reply{y, q}} : Gu.Slice()}, hc: Sl.Closed(live, a, n), hr: {Sh.Spirv.read(x, a, n) == Some{out} : Maybe<&2, Se.Bs()>}) ->
  {Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}:
  match x:
    case Sh.Spirv.Resident.new{_, _}:
      K.none.some(Se.Bs(), {Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}, out, hr)
    case Sh.Spirv.Resident.closed{_}:
      K.none.some(Se.Bs(), {Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}, out, hr)
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.unsupported{}, _, _, _, _, _, _}}:
      K.none.some(Se.Bs(), {Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}, out, hr)
    case Sh.Spirv.Resident.live{S.Spirv.Host{+ps, +g, +most}, S.Spirv.State{Ds.Run.on{+ls, +bs}, +c, +order, +rounds, +grows, Nil{}, Nil{}}}:
      +h = {S.Spirv.Host{ps, g, most} : S.Spirv.Host}
      +hy = {hx : K.P2(Pg.Low(most), Paged(Mm.Buffers.at(bs, 1)))}
      reads(y, live, h, Mm.Buffers.at(bs, 1), q, a, n, out, K.p2.snd(Pg.Low(most), Paged(Mm.Buffers.at(bs, 1)), hy),
        (%e : Ends(live, h, Mm.Buffers.at(bs, 1), _);
         ends(live, Seen(mapped), f, h, Ds.Run.on{ls, bs}, c, order, rounds, grows, i, K.p2.fst(Pg.Low(most), Paged(Mm.Buffers.at(bs, 1)), hy), win(live, mapped))), hc, hr)
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.on{_, _}, _, _, _, _, Con{_, _}, Nil{}}}:
      no_reply({Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}, Oc.Outcome.unsupported{}, y, q, e)
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.on{_, _}, _, _, _, _, Con{_, _}, Con{_, _}}}:
      no_reply({Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}, Oc.Outcome.unsupported{}, y, q, e)
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.on{_, _}, _, _, _, _, Nil{}, Con{_, _}}}:
      no_reply({Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}, Oc.Outcome.unsupported{}, y, q, e)

def keeps.env(s: Setup, -k: Nat, +live: H.Live, +mapped: Bool, +x: Sh.Spirv.Resident, +i: Se.Bs(), +y: Sh.Spirv.Resident, +q: Se.Bs(), +a: Nat, +n: Nat, +out: Se.Bs(), hx: Sized(x),
  e: {drive(s, k, live, mapped, x, i) == Some{H.Pulse.reply{y, q}} : Gu.Slice()}, hc: Sl.Closed(live, a, n), hr: {Sh.Spirv.read(x, a, n) == Some{out} : Maybe<&2, Se.Bs()>}) ->
  {Sh.Spirv.read(y, a, n) == Some{out} : Maybe<&2, Se.Bs()>}:
  match s:
    case Setup{+f, _, _}:
      keeps.at(x, live, mapped, f, i, y, q, a, n, out, hx, e, hc, hr)

# FACT: a slice that gives a reply changes no byte that is not safe to write
def drive.keeps() -> F.Drive.keeps(Setup, Sh.Spirv.Resident, Sh.Spirv.read, drive, Sized):
  +e => +k => +t => +ps => +w => +x => +i => +y => +q => +a => +n => +bs => hx => h => hc => hr => keeps.env(e, k, H.Live{k, t, ps}, w, x, i, y, q, a, n, bs, hx, h, hc, hr)
