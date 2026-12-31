import Base
import ./impl.bend as S
import ./shared/shared/syntax.bend as Sx
import ./shared/memory.bend as Mm
import ./shared/lane.bend as Ln
import ./shared/dispatch.bend as Ds
import ../../../Shared/shared.bend as Sd
import ../../Pair/Model/host.bend as P
import ../../shared/outcome.bend as Oc
import ../../shared/target.bend as T

type Spirv.Resident is Data:
  Spirv.Resident.new{w: T.Bytes(), d: S.Spirv.Driver}
  Spirv.Resident.live{h: S.Spirv.Host, x: S.Spirv.State}
  Spirv.Resident.closed{o: Oc.Outcome}

def Spirv.resident(w: T.Bytes(), d: S.Spirv.Driver) -> Spirv.Resident:
  Spirv.Resident.new{w, d}

def Spirv.closed(+o: Oc.Outcome) -> P.Pulse<Spirv.Resident>:
  P.Pulse.end{Spirv.Resident.closed{o}, o}

type Spirv.Window is Data:
  Spirv.Window.local{}
  Spirv.Window.request{}
  Spirv.Window.mapped{address: U32, first: Nat, end: Nat, zeros: T.Bytes()}

def Spirv.window.at(ok: Bool, +a: U32, +xs: T.Bytes()) -> Spirv.Window:
  match ok:
    case True{}:
      +lo = U32.to_nat(Ln.U32.div4(a))
      Spirv.Window.mapped{a, lo, Nat.add(lo, Nat.div(3n+List.length(&2, Word(8n), xs), 4n)), P.InputImage.clear(xs)}
    case False{}: Spirv.Window.request{}

def Spirv.window(w: Spirv.Window, s: S.Spirv.State) -> Spirv.Window:
  match w s:
    case Spirv.Window.request{} S.Spirv.State{Ds.Run.on{Nil{}, +bs}, _, _, _, _, Con{+xs, _}, _}:
      Spirv.window.at(U32.is_eq(S.Spirv.control(bs, 0), 1) && Bool.not(S.Spirv.is_short(xs, S.Spirv.control(bs, 4))),
        S.Spirv.control(bs, 3), xs)
    case old _: old

def Spirv.unmap(w: Spirv.Window, r: Ds.Run) -> Ds.Run:
  match w r:
    case Spirv.Window.local{} live: live
    case Spirv.Window.mapped{a, _, _, zeros} Ds.Run.on{ls, +bs}:
      Maybe.default(&2, Ds.Run, Maybe.map(&2, Mm.Buffer, Ds.Run,
        b => Ds.Run.on{ls, Mm.Buffers.with(bs, 1, S.Spirv.write(zeros, Ln.U32.div4(a), b))},
        Mm.Buffers.at(bs, 1)), Ds.Run.unsupported{})
    case _ _: Ds.Run.unsupported{}

def Spirv.accept(h: S.Spirv.Host, r: Ds.Run, code: Ln.Code, order: List<&2, Nat>,
  rounds: List<&2, S.Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>, req: T.Bytes()) -> P.Pulse<Spirv.Resident>:
  match r:
    case Ds.Run.unsupported{}: Spirv.closed(Oc.Outcome.unsupported{})
    case live:
      P.Pulse.reply{Spirv.Resident.live{h, S.Spirv.State{live, code, order, rounds, grows, Nil{}, Nil{}}}, req}

def Spirv.outside(live: P.Live, +lo: Nat, +hi: Nat, +at: Nat, +n: Nat) -> Bool:
  P.Live.safe(live, Nat.mul(4n, at), Nat.mul(4n, n)) && (Nat.is_le(Nat.add(at, n), lo) || Nat.is_le(hi, at))

def Spirv.words(k: Sx.Shape) -> Nat:
  match k:
    case Sx.Shape.int{True{}, _}: 2n
    case _: 1n

def Spirv.leaves(+live: P.Live, xs: List<&2, Ln.Leaf>, +a: U32, +lo: Nat, +hi: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Ln.Leaf{offset, k}, rest}:
      Spirv.outside(live, lo, hi, U32.to_nat(Ln.U32.div4(U32.add(a, offset))), Spirv.words(k)) &&
        Spirv.leaves(live, rest, a, lo, hi)

def Spirv.access(live: P.Live, p: Maybe<&2, Ln.Pointer>, lo: Nat, hi: Nat, atomic: Bool) -> Bool:
  match p atomic:
    case Some{Ln.Pointer{Sx.Place.buffer{1, a}, _}} True{}:
      Spirv.outside(live, lo, hi, U32.to_nat(Ln.U32.div4(a)), 1n)
    case Some{Ln.Pointer{Sx.Place.buffer{1, a}, t}} False{}:
      Spirv.leaves(live, Ln.Layout.of([Sx.Member{t, None{}}]), a, lo, hi)
    case _ _: True{}

def Spirv.lane(live: P.Live, l: Maybe<&2, Ln.Lane>, code: Ln.Code, lo: Nat, hi: Nat) -> Bool:
  match l:
    case Some{+lane}:
      match lane:
        case Ln.Lane{_, _, _, _, _, Con{Sx.Ins.store{p, _, _}, _}, _, _, _}:
          Spirv.access(live, Ln.Lane.pointer(lane, code, p), lo, hi, False{})
        case Ln.Lane{_, _, _, _, _, Con{Sx.Ins.copy{p, _, _}, _}, _, _, _}:
          Spirv.access(live, Ln.Lane.pointer(lane, code, p), lo, hi, False{})
        case Ln.Lane{_, _, _, _, _, Con{Sx.Ins.atomic{_, _, _, p, _, _}, _}, _, _, _}:
          Spirv.access(live, Ln.Lane.pointer(lane, code, p), lo, hi, True{})
        case _: True{}
    case None{}: False{}

def Spirv.selected(live: P.Live, w: Spirv.Window, lane: Maybe<&2, Ln.Lane>, code: Ln.Code) -> Bool:
  match w:
    case Spirv.Window.mapped{_, lo, hi, _}: Spirv.lane(live, lane, code, lo, hi)
    case _: Spirv.lane(live, lane, code, 0n, 0n)

def Spirv.allowed(live: P.Live, w: Spirv.Window, s: S.Spirv.State) -> Bool:
  match s:
    case S.Spirv.State{Ds.Run.on{Con{+first, +more}, _}, code, order, _, _, _, _}:
      Spirv.selected(live, w, List.get(&2, Ln.Lane, Con{first, more},
        Nat.mod(Maybe.default(&2, Nat, List.head(&2, Nat, order), 0n), 1n+List.length(&2, Ln.Lane, more))), code)
    case S.Spirv.State{Ds.Run.on{Nil{}, +bs}, _, _, _, _, Con{+xs, _}, _}:
      Bool.not(U32.is_eq(S.Spirv.control(bs, 0), 1)) || S.Spirv.is_short(xs, S.Spirv.control(bs, 4)) ||
        P.Live.safe(live, U32.to_nat(S.Spirv.control(bs, 3)), Nat.mul(4n, Nat.div(3n+List.length(&2, Word(8n), xs), 4n)))
    case _: True{}

def Spirv.guarded(ok: Bool, s: S.Spirv.State, h: S.Spirv.Host) -> S.Spirv.Next:
  match ok:
    case False{}: S.Spirv.bad()
    case True{}: S.Spirv.step(s, h)

def Spirv.denied(m: Maybe<&2, Mm.Buffer>, answer: Maybe<&2, Nat>, most: U32) -> Bool:
  match m:
    case Some{b}:
      +old = S.Spirv.pages(b)
      U32.is_eq(S.Spirv.grown(answer, old, 1, most), old)
    case None{}: False{}

def Spirv.last(s: S.Spirv.State, h: S.Spirv.Host, prior: Bool) -> Bool:
  match s:
    case S.Spirv.State{Ds.Run.on{Nil{}, +bs}, _, _, _, grows, _, _}:
      +a = S.Spirv.control(bs, 3)
      Bool.pick(Bool, U32.is_eq(S.Spirv.control(bs, 0), 4),
        (U32.is_eq(a, 1) || U32.is_eq(a, 2)) && U32.is_eq(S.Spirv.control(bs, 4), 1) &&
        Spirv.denied(Mm.Buffers.at(bs, a), S.Spirv.answer(grows), S.Spirv.Host.most(h)), prior)
    case _: prior

def Spirv.report(s: S.Spirv.State, denied: Bool) -> Bool:
  match s:
    case S.Spirv.State{Ds.Run.on{Nil{}, bs}, _, _, _, _, _, _}:
      denied || Bool.not(U32.is_eq(S.Spirv.control(bs, 0), 5))
    case _: True{}

def Spirv.advance(+live: P.Live, f: Nat, +window: Spirv.Window, +h: S.Spirv.Host, n: S.Spirv.Next, +denied: Bool) -> P.Pulse<Spirv.Resident>:
  match f n:
    case _ S.Spirv.Next.end{o}: Spirv.closed(o)
    case _ S.Spirv.Next.go{S.Spirv.State{r, code, order, rounds, grows, Nil{}, Con{req, Nil{}}}}:
      Spirv.accept(h, Spirv.unmap(window, r), code, order, rounds, grows, req)
    case _ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, _, Con{_, _}}}: Spirv.closed(Oc.Outcome.unsupported{})
    case 0n S.Spirv.Next.go{_}: Spirv.closed(Oc.Outcome.not_done{})
    case 1n+rest S.Spirv.Next.go{+x}:
      Spirv.advance(live, rest, Spirv.window(window, x), h, Spirv.guarded(Spirv.allowed(live, window, x) && Spirv.report(x, denied), x, h), Spirv.last(x, h, denied))

def Spirv.begin(live: P.Live, window: Spirv.Window, f: Nat, +h: S.Spirv.Host, code: List<&2, U32>, order: List<&2, Nat>,
  rounds: List<&2, S.Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>, bs: T.Bytes()) -> P.Pulse<Spirv.Resident>:
  Spirv.advance(live, f, window, h, S.Spirv.dispatch(h, S.Spirv.first(code), order, rounds, grows, [bs], Nil{}), False{})

def Spirv.start(live: P.Live, window: Spirv.Window, p: Maybe<&2, S.Spirv.Program>, ok: Bool, f: Nat, m: Word(64n), groups: Word(16n), order: List<&2, Nat>,
  rounds: List<&2, S.Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>, bs: T.Bytes()) -> P.Pulse<Spirv.Resident>:
  match p ok:
    case None{} _: Spirv.closed(Oc.Outcome.unsupported{})
    case Some{_} False{}: Spirv.closed(Oc.Outcome.refused{})
    case Some{S.Spirv.Program{ps, code}} True{}:
      Spirv.begin(live, window, f, S.Spirv.Host{ps, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), S.Spirv.most(m)}, code, order, rounds, grows, bs)

def Spirv.drive(live: P.Live, window: Spirv.Window, f: Nat, x: Spirv.Resident, bs: T.Bytes()) -> P.Pulse<Spirv.Resident>:
  match x:
    case Spirv.Resident.new{w, S.Spirv.Driver{m, grows, ok, rounds, groups, order}}:
      Spirv.start(live, window, Maybe.bind(&2, List<&2, U32>, S.Spirv.Program, S.Spirv.words(w), ws => S.Spirv.program(ws)),
        ok, f, m, groups, order, rounds, grows, bs)
    case Spirv.Resident.live{h, S.Spirv.State{r, code, order, rounds, grows, Nil{}, Nil{}}}:
      Spirv.advance(live, f, window, h, S.Spirv.Next.go{S.Spirv.State{r, code, order, rounds, grows, [bs], Nil{}}}, False{})
    case Spirv.Resident.live{_, _}: Spirv.closed(Oc.Outcome.unsupported{})
    case Spirv.Resident.closed{o}: Spirv.closed(o)

# ins holds at most one public reply. A status-3 transition is intercepted
# before a subsequent status-1 transition can see the next one.
def Spirv.keep(qs: List<&2, T.Bytes()>, o: Oc.Outcome) -> Oc.Outcome:
  match o:
    case Oc.Outcome.halt{_, out}: Oc.Outcome.halt{List.reverse(&2, T.Bytes(), qs), out}
    case Oc.Outcome.yield{_}: Oc.Outcome.yield{List.reverse(&2, T.Bytes(), qs)}
    case other: other

def Spirv.send(ok: Bool, next: Unit -> Oc.Outcome) -> Oc.Outcome:
  match ok:
    case False{}: Oc.Outcome.unsupported{}
    case True{}: next(Unit{})

def Spirv.check(n: S.Spirv.Next, rs: List<&2, T.Bytes()>, +saved: List<&2, T.Bytes()>, qs: List<&2, T.Bytes()>,
  next: S.Spirv.Next -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome) -> Oc.Outcome:
  match n rs:
    case S.Spirv.Next.go{S.Spirv.State{r, c, a, b, g, Nil{}, Con{+q, Nil{}}}} Con{x, rest}:
      Spirv.send(P.Request.allowed(saved, q), _ => next(S.Spirv.Next.go{S.Spirv.State{r, c, a, b, g, [x], Nil{}}}, rest,
        P.List.rest(~T.Bytes(), saved), Con{q, qs}))
    case S.Spirv.Next.go{S.Spirv.State{r, c, a, b, g, Nil{}, Con{q, Nil{}}}} Nil{}:
      Spirv.send(Nat.is_eq(List.length(&2, T.Bytes(), saved), 0n),
        _ => next(S.Spirv.Next.go{S.Spirv.State{r, c, a, b, g, Nil{}, Nil{}}}, Nil{}, saved, Con{q, qs}))
    case S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, _, Con{_, _}}} _: Oc.Outcome.unsupported{}
    case other replies: next(other, replies, saved, qs)

def Spirv.replay(f: Nat, +h: S.Spirv.Host, n: S.Spirv.Next, rs: List<&2, T.Bytes()>,
  saved: List<&2, T.Bytes()>, qs: List<&2, T.Bytes()>) -> Oc.Outcome:
  match f n:
    case _ S.Spirv.Next.end{o}: P.Request.final(saved, Spirv.keep(qs, o))
    case 0n S.Spirv.Next.go{_}: Oc.Outcome.not_done{}
    case 1n+rest S.Spirv.Next.go{s}:
      Spirv.check(S.Spirv.step(s, h), rs, saved, qs,
        more => replies => due => seen => Spirv.replay(rest, h, more, replies, due, seen))

def Spirv.remake(p: Maybe<&2, S.Spirv.Program>, ok: Bool, f: Nat, +m: Word(64n), +groups: Word(16n), order: List<&2, Nat>,
  rounds: List<&2, S.Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>, i: T.Bytes(), rs: List<&2, T.Bytes()>, saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  match p ok:
    case None{} _: Oc.Outcome.unsupported{}
    case Some{_} False{}: Oc.Outcome.refused{}
    case Some{S.Spirv.Program{+ps, code}} True{}:
      Spirv.replay(f, S.Spirv.Host{ps, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), S.Spirv.most(m)},
        S.Spirv.dispatch(S.Spirv.Host{ps, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), S.Spirv.most(m)},
          S.Spirv.first(code), order, rounds, grows, [i], Nil{}), rs, saved, Nil{})

def Spirv.restore(f: Nat, w: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, d: S.Spirv.Driver, saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  match d:
    case S.Spirv.Driver{m, grows, ok, rounds, groups, order}:
      Spirv.remake(Maybe.bind(&2, List<&2, U32>, S.Spirv.Program, S.Spirv.words(w), ws => S.Spirv.program(ws)),
        ok, f, m, groups, order, rounds, grows, i, rs, saved)

def Spirv.slice(+a: Nat, +n: Nat, +b: Mm.Buffer) -> Maybe<&2, T.Bytes()>:
  +end = Nat.add(a, n)
  +skip = Nat.mod(a, 4n)
  +size = Nat.add(n, skip)
  Bool.pick(Unit -> Maybe<&2, T.Bytes()>, Nat.is_le(end, Nat.mul(4n, U32.to_nat(Mm.Buffer.size(b)))) && S.Spirv.input.fits(Nat.sub(end, 1n)),
    _ => Some{List.drop(&2, Word(8n), List.take(&2, Word(8n),
      S.Spirv.bytes(Nat.div(3n+size, 4n), U32.from_nat(Nat.div(a, 4n)), b), size), skip)},
    _ => None{})(Unit{})

def Spirv.read(x: Spirv.Resident, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Spirv.Resident.live{_, S.Spirv.State{Ds.Run.on{_, bs}, _, _, _, _, _, _}}:
      Maybe.bind(&2, Mm.Buffer, T.Bytes(), Mm.Buffers.at(bs, 1), b => Spirv.slice(a, n, b))
    case _: None{}
