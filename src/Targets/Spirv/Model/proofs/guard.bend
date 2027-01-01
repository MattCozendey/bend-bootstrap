# The guard of a slice
# ====================
#
# A step that the guard refuses does not run, and the slice gives None. When the guard lets each step pass, the slice is the one of the machine without a guard.
# A step of a lane that passes leaves the protected words and the size of the memory, for each number of lanes and each order.

import Base
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/kit.bend as K
import ../../../Pair/Model/host.bend as H
import ../../../shared/outcome.bend as Oc
import ../host.bend as Sh
import ../impl.bend as S
import ../shared/dispatch.bend as Ds
import ../shared/lane.bend as Ln
import ../shared/memory.bend as Mm
import ./keep.bend as Kp
import ./writes.bend as Wr

def Bs() -> Data:
  List<&2, Word(8n)>

def Bss() -> Data:
  List<&2, Bs()>

def Rounds() -> Data:
  List<&2, S.Spirv.Round>

def Grows() -> Data:
  List<&2, Maybe<&2, Nat>>

def Slice() -> Data:
  Maybe<&2, H.Pulse<Sh.Spirv.Resident>>

# Steps
# -----

# one step of a slice, with its guard
def Step(live: H.Live, f: Nat, +window: Sh.Spirv.Window, +h: S.Spirv.Host, +x: S.Spirv.State, ok: Bool) -> Slice():
  Sh.Spirv.guarded(ok, _ => Sh.Spirv.advance(live, f, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)))

def one(+live: H.Live, +f: Nat, +window: Sh.Spirv.Window, +h: S.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Rounds(), +grows: Grows(), ins: Bss()) ->
  {Sh.Spirv.advance(live, 1n+f, window, h, S.Spirv.Next.go{S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}}) == Step(live, f, window, h, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}, Sh.Spirv.allowed(live, window, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}})) : Slice()}:
  match ins:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# FACT: a step that the guard refuses does not run
def refused(+live: H.Live, +f: Nat, +window: Sh.Spirv.Window, +h: S.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Rounds(), +grows: Grows(), +ins: Bss(),
  e: {Sh.Spirv.allowed(live, window, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}) == False{} : Bool}) -> {Sh.Spirv.advance(live, 1n+f, window, h, S.Spirv.Next.go{S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}}) == None{} : Slice()}:
  %e : {Sh.Spirv.advance(live, 1n+f, window, h, S.Spirv.Next.go{S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}}) == Step(live, f, window, h, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}, _) : Slice()}
  one(live, f, window, h, r, c, order, rounds, grows, ins)

# FACT: a step that the guard lets pass is the step of the machine
def passed(+live: H.Live, +f: Nat, +window: Sh.Spirv.Window, +h: S.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Rounds(), +grows: Grows(), +ins: Bss(),
  e: {Sh.Spirv.allowed(live, window, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}) == True{} : Bool}) ->
  {Sh.Spirv.advance(live, 1n+f, window, h, S.Spirv.Next.go{S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}}) == Sh.Spirv.advance(live, f, Sh.Spirv.window(window, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}), h, S.Spirv.step(S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}, h)) : Slice()}:
  %e : {Sh.Spirv.advance(live, 1n+f, window, h, S.Spirv.Next.go{S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}}) == Step(live, f, window, h, S.Spirv.State{r, c, order, rounds, grows, ins, Nil{}}, _) : Slice()}
  one(live, f, window, h, r, c, order, rounds, grows, ins)

# A whole slice
# -------------

# the slice of the machine without a guard
def Old.advance(f: Nat, +window: Sh.Spirv.Window, +h: S.Spirv.Host, n: S.Spirv.Next) -> Slice():
  match f n:
    case _ S.Spirv.Next.end{o}:
      Some{Sh.Spirv.closed(o)}
    case _ S.Spirv.Next.go{S.Spirv.State{r, code, order, rounds, grows, Nil{}, Con{req, Nil{}}}}:
      Some{Sh.Spirv.accept(h, Sh.Spirv.unmap(window, r), code, order, rounds, grows, req)}
    case _ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, _, Con{_, _}}}:
      Some{Sh.Spirv.closed(Oc.Outcome.unsupported{})}
    case 0n S.Spirv.Next.go{_}:
      Some{Sh.Spirv.closed(Oc.Outcome.not_done{})}
    case 1n+rest S.Spirv.Next.go{+x}:
      Old.advance(rest, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h))

# whether the guard lets each step of the slice pass
def Passes(+live: H.Live, f: Nat, +window: Sh.Spirv.Window, +h: S.Spirv.Host, n: S.Spirv.Next) -> Bool:
  match f n:
    case _ S.Spirv.Next.end{_}:
      True{}
    case _ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, _, Con{_, _}}}:
      True{}
    case 0n S.Spirv.Next.go{_}:
      True{}
    case 1n+rest S.Spirv.Next.go{+x}:
      Bool.and(Sh.Spirv.allowed(live, window, x), Passes(live, rest, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)))

def pick.and(a: Bool, -b: Bool, -x: Slice(), -y: Slice(), e: {y == Bool.pick(Slice(), b, x, None{}) : Slice()}) -> {Sh.Spirv.guarded(a, _ => y) == Bool.pick(Slice(), Bool.and(a, b), x, None{}) : Slice()}:
  match a:
    case True{}:
      e
    case False{}:
      {==}

# FACT: the slice is the one of the machine without a guard when each step passes, and None when one does not
def whole(+live: H.Live, f: Nat, +window: Sh.Spirv.Window, +h: S.Spirv.Host, n: S.Spirv.Next) ->
  {Sh.Spirv.advance(live, f, window, h, n) == Bool.pick(Slice(), Passes(live, f, window, h, n), Old.advance(f, window, h, n), None{}) : Slice()}:
  match f n:
    case 0n S.Spirv.Next.end{_}:
      {==}
    case 1n+_ S.Spirv.Next.end{_}:
      {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Nil{}}}:
      {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Nil{}}}:
      {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Nil{}}}}:
      {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Con{_, _}}}}:
      {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Con{_, _}}}:
      {==}
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Nil{}}}}:
      {==}
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Con{_, _}}}}:
      {==}
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Con{_, _}}}:
      {==}
    case 1n++p S.Spirv.Next.go{S.Spirv.State{+r, +c, +order, +rounds, +grows, Nil{}, Nil{}}}:
      +x = {S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}} : S.Spirv.State}
      pick.and(Sh.Spirv.allowed(live, window, x), Passes(live, p, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)), Old.advance(p, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)),
        Sh.Spirv.advance(live, p, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)), whole(live, p, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)))
    case 1n++p S.Spirv.Next.go{S.Spirv.State{+r, +c, +order, +rounds, +grows, Con{+i, +more}, Nil{}}}:
      +x = {S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}} : S.Spirv.State}
      pick.and(Sh.Spirv.allowed(live, window, x), Passes(live, p, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)), Old.advance(p, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)),
        Sh.Spirv.advance(live, p, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)), whole(live, p, Sh.Spirv.window(window, x), h, S.Spirv.step(x, h)))

# What a step of a lane leaves
# ----------------------------

# the words that no lane writes, from lo to hi
def Window.lo(w: Sh.Spirv.Window) -> Nat:
  match w:
    case Sh.Spirv.Window.mapped{_, lo, _, _}:
      lo
    case Sh.Spirv.Window.local{}:
      0n
    case Sh.Spirv.Window.request{}:
      0n

def Window.hi(w: Sh.Spirv.Window) -> Nat:
  match w:
    case Sh.Spirv.Window.mapped{_, _, hi, _}:
      hi
    case Sh.Spirv.Window.local{}:
      0n
    case Sh.Spirv.Window.request{}:
      0n

# the memory m after a step that a machine takes
def Leaves(-live: H.Live, -lo: Nat, -hi: Nat, m: Wr.MB(), n: S.Spirv.Next) -> Type:
  match n:
    case S.Spirv.Next.end{_}:
      Unit
    case S.Spirv.Next.go{S.Spirv.State{r, _, _, _, _, _, _}}:
      Wr.On(live, lo, hi, m, r)

def selected(+live: H.Live, w: Sh.Spirv.Window, +l: Maybe<&2, Ln.Lane>, +c: Ln.Code, h: {Sh.Spirv.selected(live, w, l, c) == True{} : Bool}) -> {Sh.Spirv.lane(live, l, c, Window.lo(w), Window.hi(w)) == True{} : Bool}:
  match w:
    case Sh.Spirv.Window.mapped{_, _, _, _}:
      h
    case Sh.Spirv.Window.local{}:
      h
    case Sh.Spirv.Window.request{}:
      h

def mod.zero(+b: Nat) -> {Nat.mod(0n, b) == 0n : Nat}:
  K.le.zero(Nat.mod(0n, b), Dv.mod.le(0n, b))

# FACT: a step of the lane that the order chooses, for each number of lanes
def lanes(+live: H.Live, +w: Sh.Spirv.Window, +first: Ln.Lane, +more: Wr.Lanes(), +bs: Mm.Buffers, +c: Ln.Code, order: List<&2, Nat>, +rounds: Rounds(), +grows: Grows(), +ins: Bss(), +reqs: Bss(), +h: S.Spirv.Host,
  e: {Sh.Spirv.allowed(live, w, S.Spirv.State{Ds.Run.on{Con{first, more}, bs}, c, order, rounds, grows, ins, reqs}) == True{} : Bool}) ->
  Leaves(live, Window.lo(w), Window.hi(w), Mm.Buffers.at(bs, 1), S.Spirv.step(S.Spirv.State{Ds.Run.on{Con{first, more}, bs}, c, order, rounds, grows, ins, reqs}, h)):
  match order:
    case Nil{}:
      Wr.lane(live, Window.lo(w), Window.hi(w), Con{first, more}, Nil{}, c, bs,
        (%mod.zero(1n+List.length(&2, Ln.Lane, more)) : {Sh.Spirv.lane(live, List.get(&2, Ln.Lane, Con{first, more}, _), c, Window.lo(w), Window.hi(w)) == True{} : Bool};
          selected(live, w, List.get(&2, Ln.Lane, Con{first, more}, Nat.mod(0n, 1n+List.length(&2, Ln.Lane, more))), c, e)))
    case Con{+o, _}:
      +n = Nat.mod(o, 1n+List.length(&2, Ln.Lane, more))
      Wr.lane(live, Window.lo(w), Window.hi(w), List.drop(&2, Ln.Lane, Con{first, more}, n), List.take(&2, Ln.Lane, Con{first, more}, n), c, bs,
        (%Wr.get.head(Con{first, more}, n) : {Sh.Spirv.lane(live, _, c, Window.lo(w), Window.hi(w)) == True{} : Bool};
          selected(live, w, List.get(&2, Ln.Lane, Con{first, more}, n), c, e)))
