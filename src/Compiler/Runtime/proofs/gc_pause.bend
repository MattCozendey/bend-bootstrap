import Base
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Gc

type Lane is Data:
  Lane{ws: List<&2, Nt.Wd>, ask: Nat, hp: Nat}

type Stop is Data:
  Stop{s: Nt.State, lanes: List<&2, Lane>, base: Nt.Wd}

type Resume is Data:
  Resume.together{t: Nt.State, lanes: List<&2, Lane>}
  Resume.alone{e: Gc.End}

# A group image emitted by the generator. The functions are ordinary Native
# definitions. The selectors are their actual names in this same image.
type GroupCode is Data:
  GroupCode{funs: List<&2, Nt.Fun>, enter: List<&2, Nt.Fn>, save: Nt.Fn, seal: Nt.Fn, move: Nt.Fn, finish: Nt.Fn}

def Runtime.funs(+y: Rt.Layout, lanes: Nat, image: GroupCode) -> List<&2, Nt.Fun>:
  match lanes image:
    case 0n _:
      Rt.Runtime.funs.of(y)
    case 1n _:
      Rt.Runtime.funs.of(y)
    case 2n+_ GroupCode{fs, _, _, _, _, _}:
      fs

def Frame.words(n: Nat, +m: List<&2, Nt.Wd>, +p: Nat) -> List<&2, Nt.Wd>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      Con{Nt.Mem.get(m, p), Frame.words(k, m, 1n+p)}

def Frame.lane(m: List<&2, Nt.Wd>, i: Nat, len: Nt.Wd, need: Nt.Wd, at: Nt.Wd) -> Maybe<&2, Lane>:
  match len need at:
    case Nt.Wd.num{n} Nt.Wd.num{ask} Nt.Wd.adr{hp}:
      Some{Lane{Frame.words(n, m, 3n+i), ask, hp}}
    case _ _ _:
      None{}

def Frame.read(+m: List<&2, Nt.Wd>, p: Nt.Wd) -> Maybe<&2, Lane>:
  match p:
    case Nt.Wd.adr{+i}:
      Frame.lane(m, i, Nt.Mem.get(m, i), Nt.Mem.get(m, 1n+i), Nt.Mem.get(m, 2n+i))
    case _:
      None{}

def Frame.all(n: Nat, +m: List<&2, Nt.Wd>, +p: Nat) -> Maybe<&2, List<&2, Lane>>:
  match n:
    case 0n:
      Some{Nil{}}
    case 1n+k:
      Maybe.bind(&2, Lane, List<&2, Lane>, Frame.read(m, Nt.Mem.get(m, p)), v =>
        Maybe.map(&2, List<&2, Lane>, List<&2, Lane>, vs => Con{v, vs}, Frame.all(k, m, 1n+p)))

def Frame.count(m: List<&2, Nt.Wd>, p: Nat, w: Nt.Wd) -> Maybe<&2, List<&2, Lane>>:
  match w:
    case Nt.Wd.num{n}:
      Frame.all(n, m, 1n+p)
    case _:
      None{}

def Frame.others(+m: List<&2, Nt.Wd>, w: Nt.Wd) -> Maybe<&2, List<&2, Lane>>:
  match w:
    case Nt.Wd.none{}:
      Some{Nil{}}
    case Nt.Wd.adr{+p}:
      Frame.count(m, p, Nt.Mem.get(m, p))
    case _:
      None{}

def Frame.stop(+s: Nt.State, w: Nt.Wd) -> Maybe<&2, Stop>:
  match w:
    case Nt.Wd.adr{+p}:
      Maybe.map(&2, List<&2, Lane>, Stop, vs => Stop{s, vs, Nt.Wd.adr{p}},
        Frame.others(Gc.State.mem(s), Nt.Wd.adr{2n+p}))
    case _:
      None{}

# Each scheduling choice advances generated Native code. A trace orders
# independent invocations. There is no scheduler loop in the emitted program.
def Run.work(+p: Nat, +fs: List<&2, Nt.Fun>, +worker: Nt.Fn, +last: Nt.Fn, +lanes: Nat,
  turns: List<&2, Nat>, order: List<&2, Nat>, r: Nt.Res) -> Nt.Res:
  match turns order r:
    case _ Nil{} Nt.Res.ret{Nt.Wd.adr{b}, s}:
      Gc.Fn.run(p, last, [Nt.Wd.adr{b}], s, fs)
    case Nil{} Con{i, more} Nt.Res.ret{Nt.Wd.adr{b}, s}:
      Run.work(p, fs, worker, last, lanes, Nil{}, more,
        Gc.Fn.run(p, worker, [Nt.Wd.adr{b}, Nt.Wd.num{Nat.mod(i, lanes)}, Nt.Wd.num{0n}], s, fs))
    case Con{n, ns} Con{i, more} Nt.Res.ret{Nt.Wd.adr{b}, s}:
      Run.work(p, fs, worker, last, lanes, ns, more,
        Gc.Fn.run(p, worker, [Nt.Wd.adr{b}, Nt.Wd.num{Nat.mod(i, lanes)}, Nt.Wd.num{n}], s, fs))
    case _ _ other:
      other

def Run.stopped(r: Nt.Res, ws: List<&2, Nt.Wd>, ask: Nat) -> Maybe<&2, Stop>:
  match r:
    case Nt.Res.ret{Nt.Wd.none{}, s}:
      Some{Stop{s, [Lane{ws, ask, 0n}], Nt.Wd.none{}}}
    case Nt.Res.ret{w, s}:
      Frame.stop(s, w)
    case _:
      None{}

def Run.enter(+fs: List<&2, Nt.Fun>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +a: Nat, f: Nt.Fn,
  saved: Nt.Wd, +k: Nat, turns: List<&2, Nat>, order: List<&2, Nat>, save: Nt.Fn, seal: Nt.Fn, fn: Maybe<&2, Nt.Fn>) -> Maybe<&2, Stop>:
  match fn:
    case None{}:
      None{}
    case Some{entry}:
      +p = Gc.Steps(Gc.State.max(s))
      Run.stopped(Run.work(p, fs, save, seal, 2n+k, turns, order,
        Gc.Fn.run(p, entry, List.append(&2, Nt.Wd, ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, saved, Nt.Wd.num{2n+k}]), s, fs)), ws, a)

def Run.pause(image: GroupCode, +fs: List<&2, Nt.Fun>, +s: Nt.State, +ws: List<&2, Nt.Wd>, +a: Nat, f: Nt.Fn,
  saved: Nt.Wd, lanes: Nat, turns: List<&2, Nat>, order: List<&2, Nat>) -> Maybe<&2, Stop>:
  match image lanes:
    case _ 0n:
      None{}
    case _ 1n:
      Some{Stop{s, [Lane{ws, a, 0n}], Nt.Wd.none{}}}
    case GroupCode{_, enter, save, seal, _, _} 2n+(+k):
      Run.enter(fs, s, ws, a, f, saved, k, turns, order, save, seal, List.get(&2, Nt.Fn, enter, List.length(&2, Nt.Wd, ws)))

# A group result points at the same frame format. A recovered main
# result uses a none tag and a single descriptor in place of the array.
def Run.observed(r: Nt.Res, +a: Nat, +f: Nt.Fn, e: Resume) -> Data:
  match r e:
    case Nt.Res.ret{Nt.Wd.adr{+i}, +s} Resume.together{t, ls}:
      Gc.And({Frame.stop(s, Nt.Wd.adr{i}) == Some{Stop{t, ls, Nt.Wd.adr{i}}} : Maybe<&2, Stop>},
        Gc.And({Nt.Mem.get(Gc.State.mem(s), i) == Nt.Wd.hdr{0n, f} : Nt.Wd},
          {Nt.Mem.get(Gc.State.mem(s), 1n+i) == Nt.Wd.num{a} : Nt.Wd}))
    case Nt.Res.ret{Nt.Wd.adr{+i}, +s} Resume.alone{Gc.End.goes{ws, t, r0, _, _}}:
      Gc.And({s == t : Nt.State},
        Gc.And({Nt.Mem.get(Gc.State.mem(s), i) == Nt.Wd.hdr{0n, f} : Nt.Wd},
          Gc.And({Nt.Mem.get(Gc.State.mem(s), 1n+i) == Nt.Wd.none{} : Nt.Wd},
            {Frame.read(Gc.State.mem(s), Nt.Wd.adr{2n+i}) == Some{Lane{ws, a, Gc.Regs.hp(r0)}} : Maybe<&2, Lane>})))
    case Nt.Res.ret{w, s} Resume.alone{Gc.End.full{t}}:
      Gc.And({w == Nt.Status.memory() : Nt.Wd}, {s == t : Nt.State})
    case _ _:
      Empty

def Run.collect(p: Nat, image: GroupCode, +fs: List<&2, Nt.Fun>, b: Stop, +a: Nat, +f: Nt.Fn,
  +lanes: Nat, moves: List<&2, Nat>, e: Resume) -> Data:
  match image b e:
    case _ Stop{s, Con{Lane{+ws, _, _}, Nil{}}, Nt.Wd.none{}} Resume.alone{end}:
      {Gc.Fn.run(1n+p, Nt.Fn.rt{Sl.Rt.collect(List.length(&2, Nt.Wd, ws))},
        List.append(&2, Nt.Wd, ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}]), s, fs) == Gc.End.collected(end, p, f, fs) : Nt.Res}
    case GroupCode{_, _, _, _, worker, last} Stop{s, _, Nt.Wd.adr{i}} out:
      Run.observed(Run.work(p, fs, worker, last, lanes, Nil{}, moves, Nt.Res.ret{Nt.Wd.adr{i}, s}), a, f, out)
    case _ _ _:
      Empty
