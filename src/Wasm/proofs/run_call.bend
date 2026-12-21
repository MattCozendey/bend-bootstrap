import Base
import ../shared/shared/syntax.bend as Sx
import ../shared/exec.bend as Ex
import ../impl.bend as Wa
import ../i32/impl.bend as Old
import ./run_rel.bend as R
import ./run_lists.bend as Ls
import ./run_step.bend as St

# Run: the call stack
# ===================
#
# The model's call stack (impl.bend: Wasm.call.go), of frames and a store in
# the old subset, ends as the old model's (Wasm/i32/impl.bend), in the same fuel and
# the same steps: the model counts the steps up from n, the old model adds
# one per step to the steps of the rest (old.add).

# Calls
# -----

def old.call(L: U32, c: Wa.Wasm.Call) -> Old.Wasm.Call:
  match c:
    case Wa.Wasm.Call.done{rs, s, cs, n}:
      Old.Wasm.Call.done{R.old.values(rs), R.old.mem(L, s), cs, n}
    case Wa.Wasm.Call.trap{s, cs}:
      Old.Wasm.Call.trap{R.old.mem(L, s), cs}
    case Wa.Wasm.Call.exception{s, cs}:
      Old.Wasm.Call.trap{R.old.mem(L, s), cs}
    case Wa.Wasm.Call.out_of_stack{_, _}:
      Old.Wasm.Call.out_of_stack{}
    case Wa.Wasm.Call.not_done{}:
      Old.Wasm.Call.not_done{}

def ok.call(c: Wa.Wasm.Call) -> Data:
  match c:
    case Wa.Wasm.Call.done{rs, s, _, _}:
      R.Both(R.ok.values(rs), R.ok.store(s))
    case Wa.Wasm.Call.trap{s, _}:
      R.ok.store(s)
    case Wa.Wasm.Call.exception{_, _}:
      Empty
    case Wa.Wasm.Call.out_of_stack{_, _}:
      Unit
    case Wa.Wasm.Call.not_done{}:
      Unit

# a call of the model that stands for the old call o
def sim.call(L: U32, c: Wa.Wasm.Call, o: Old.Wasm.Call) -> Data:
  R.Both({old.call(L, c) == o : Old.Wasm.Call}, ok.call(c))

# the old call c, after n more steps
def old.add(n: Nat, c: Old.Wasm.Call) -> Old.Wasm.Call:
  match c:
    case Old.Wasm.Call.done{rs, m, cs, k}:
      Old.Wasm.Call.done{rs, m, cs, Nat.add(n, k)}
    case Old.Wasm.Call.trap{m, cs}:
      Old.Wasm.Call.trap{m, cs}
    case Old.Wasm.Call.out_of_stack{}:
      Old.Wasm.Call.out_of_stack{}
    case Old.Wasm.Call.not_done{}:
      Old.Wasm.Call.not_done{}

# Facts
# -----

def nat.add.succ(n: Nat, +k: Nat) -> {Nat.add(n, 1n+k) == 1n+Nat.add(n, k) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %nat.add.succ(p, k) : {1n+Nat.add(p, 1n+k) == 1n+_ : Nat}
      {==}

def nat.add.zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %nat.add.zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add.plus(+n: Nat, c: Old.Wasm.Call) -> {old.add(n, Old.Wasm.call.plus(c)) == old.add(1n+n, c) : Old.Wasm.Call}:
  match c:
    case Old.Wasm.Call.done{rs, m, cs, k}:
      %nat.add.succ(n, k) : {Old.Wasm.Call.done{rs, m, cs, Nat.add(n, 1n+k)} == Old.Wasm.Call.done{rs, m, cs, _} : Old.Wasm.Call}
      {==}
    case Old.Wasm.Call.trap{m, cs}:
      {==}
    case Old.Wasm.Call.out_of_stack{}:
      {==}
    case Old.Wasm.Call.not_done{}:
      {==}

def add.zero(c: Old.Wasm.Call) -> {old.add(0n, c) == c : Old.Wasm.Call}:
  match c:
    case Old.Wasm.Call.done{rs, m, cs, k}:
      {==}
    case Old.Wasm.Call.trap{m, cs}:
      {==}
    case Old.Wasm.Call.out_of_stack{}:
      {==}
    case Old.Wasm.Call.not_done{}:
      {==}

def grants.call.old(cs: List<&2, Nat>, +k: Nat) -> {Wa.Wasm.grants.call(cs, k) == Old.Wasm.grants.call(cs, k) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, r}:
      {==}

def frames.length.old(fs: List<&2, Ex.Wasm.Frame>) ->
  {List.length(&2, Old.Wasm.Frame, R.old.frames(fs)) == List.length(&2, Ex.Wasm.Frame, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{f, r}:
      %frames.length.old(r) : {1n+List.length(&2, Old.Wasm.Frame, R.old.frames(r)) == 1n+_ : Nat}
      {==}

# The call stack
# --------------

def ots(fx: Ex.Wasm.Fixed) -> List<&2, Old.Wasm.Type>:
  R.old.types(Ex.Wasm.Fixed.types(fx))

def ofs(fx: Ex.Wasm.Fixed) -> List<&2, Old.Wasm.Func>:
  R.old.funcs(Ex.Wasm.Fixed.funcs(fx))

# the claim of a call stack's run: fuel k, after n steps
def go.goal(+fx: Ex.Wasm.Fixed, +k: Nat, +n: Nat, +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>) -> Data:
  sim.call(R.lim(fx), Wa.Wasm.call.go(k, n, fx, fs, s, cs),
    old.add(n, Old.Wasm.call.go(k, ots(fx), ofs(fx), R.old.frames(fs), R.old.mem(R.lim(fx), s), cs)))

def ret.old(+rs: List<&2, Sx.Wasm.Value>, +stack: List<&2, Sx.Wasm.Value>) ->
  {R.old.values(List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack)) ==
    List.append(&2, U32, List.reverse(&2, U32, R.old.values(rs)), R.old.values(stack)) : List<&2, U32>}:
  %Ls.reverse.old(rs, Nil{}) :
    {R.old.values(List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack)) ==
      List.append(&2, U32, _, R.old.values(stack)) : List<&2, U32>}
  Ls.append.old(List.reverse(&2, Sx.Wasm.Value, rs), stack)

def ret.ok(+rs: List<&2, Sx.Wasm.Value>, +stack: List<&2, Sx.Wasm.Value>, hrs: R.ok.values(rs), hst: R.ok.values(stack)) ->
  R.ok.values(List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack)):
  Ls.append.ok(List.reverse(&2, Sx.Wasm.Value, rs), stack, Ls.reverse.ok(rs, Nil{}, hrs, Unit{}), hst)

def pushed.sim(
  +fx: Ex.Wasm.Fixed, +k: Nat, +n: Nat, ok: Bool, +frames: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hfr: R.ok.frames(frames), hs: R.ok.store(s),
  ih: @fs2: List<&2, Ex.Wasm.Frame> -> @s2: Ex.Wasm.Store -> @c2: List<&2, Nat> -> @h1: R.ok.frames(fs2) -> @h2: R.ok.store(s2) ->
    go.goal(fx, k, 1n+n, fs2, s2, c2)
) -> sim.call(R.lim(fx), Wa.Wasm.call.pushed(ok, frames, s, cs, fs => st => c => Wa.Wasm.call.go(k, 1n+n, fx, fs, st, c)),
    old.add(n, Old.Wasm.call.plus(Old.Wasm.call.pushed(ok, R.old.frames(frames), R.old.mem(R.lim(fx), s), cs,
      fs => m => c => Old.Wasm.call.go(k, ots(fx), ofs(fx), fs, m, c))))):
  match ok:
    case True{}:
      +o = Old.Wasm.call.go(k, ots(fx), ofs(fx), R.old.frames(frames), R.old.mem(R.lim(fx), s), cs)
      %Equal.sym(Old.Wasm.Call, old.add(n, Old.Wasm.call.plus(o)), old.add(1n+n, o), add.plus(n, o)) :
        sim.call(R.lim(fx), Wa.Wasm.call.go(k, 1n+n, fx, frames, s, cs), _)
      ih(frames, s, cs, hfr, hs)
    case False{}:
      ({==}, Unit{})

def return.sim(
  +fx: Ex.Wasm.Fixed, +k: Nat, +n: Nat, +rs: List<&2, Sx.Wasm.Value>, callers: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hrs: R.ok.values(rs), hcallers: R.ok.frames(callers), hs: R.ok.store(s),
  ih: @fs2: List<&2, Ex.Wasm.Frame> -> @s2: Ex.Wasm.Store -> @c2: List<&2, Nat> -> @h1: R.ok.frames(fs2) -> @h2: R.ok.store(s2) ->
    go.goal(fx, k, 1n+n, fs2, s2, c2)
) -> sim.call(R.lim(fx), Wa.Wasm.call.return(rs, callers, s, cs, 1n+n, fs => st => c => Wa.Wasm.call.go(k, 1n+n, fx, fs, st, c)),
    old.add(n, Old.Wasm.call.return(R.old.values(rs), R.old.frames(callers), R.old.mem(R.lim(fx), s), cs,
      fs => m => c => Old.Wasm.call.go(k, ots(fx), ofs(fx), fs, m, c)))):
  match callers:
    case Nil{}:
      +d: Wa.Wasm.Call = Wa.Wasm.Call.done{rs, s, cs, 1n+n}
      %Equal.sym(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), nat.add.succ(n, 0n)) :
        sim.call(R.lim(fx), d, Old.Wasm.Call.done{R.old.values(rs), R.old.mem(R.lim(fx), s), cs, _})
      %Equal.sym(Nat, Nat.add(n, 0n), n, nat.add.zero(n)) :
        sim.call(R.lim(fx), d, Old.Wasm.Call.done{R.old.values(rs), R.old.mem(R.lim(fx), s), cs, 1n+_})
      ({==}, (hrs, hs))
    case Con{f, +rest}:
      match f:
        case Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}:
          (hf, hrest) = hcallers
          (hc, h1) = hf
          (hl, h2) = h1
          (hst, hlo) = h2
          +ns = List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack)
          +fs2: List<&2, Ex.Wasm.Frame> = Con{Ex.Wasm.Frame{code, labels, results, ns, locals}, rest}
          +o = Old.Wasm.call.go(k, ots(fx), ofs(fx), Con{Old.Wasm.Frame{R.old.instrs(code), R.old.labels(labels), results,
            List.append(&2, U32, List.reverse(&2, U32, R.old.values(rs)), R.old.values(stack)), R.old.values(locals)}, R.old.frames(rest)},
            R.old.mem(R.lim(fx), s), cs)
          %Equal.sym(Old.Wasm.Call, old.add(n, Old.Wasm.call.plus(o)), old.add(1n+n, o), add.plus(n, o)) :
            sim.call(R.lim(fx), Wa.Wasm.call.go(k, 1n+n, fx, fs2, s, cs), _)
          %ret.old(rs, stack) :
            sim.call(R.lim(fx), Wa.Wasm.call.go(k, 1n+n, fx, fs2, s, cs),
              old.add(1n+n, Old.Wasm.call.go(k, ots(fx), ofs(fx), Con{Old.Wasm.Frame{R.old.instrs(code), R.old.labels(labels), results,
                _, R.old.values(locals)}, R.old.frames(rest)}, R.old.mem(R.lim(fx), s), cs)))
          ih(fs2, s, cs, ((hc, (hl, (ret.ok(rs, stack, hrs, hst), hlo))), hrest), hs)

def stepped.sim(
  +fx: Ex.Wasm.Fixed, +k: Nat, +n: Nat, st: Ex.Wasm.Step, hst: R.ok.step(st), +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +hcallers: R.ok.frames(callers),
  ih: @fs2: List<&2, Ex.Wasm.Frame> -> @s2: Ex.Wasm.Store -> @c2: List<&2, Nat> -> @h1: R.ok.frames(fs2) -> @h2: R.ok.store(s2) ->
    go.goal(fx, k, 1n+n, fs2, s2, c2)
) -> sim.call(R.lim(fx), Wa.Wasm.call.stepped(st, callers, cs, 1n+n, fs => s2 => c => Wa.Wasm.call.go(k, 1n+n, fx, fs, s2, c)),
    old.add(n, Old.Wasm.call.stepped(R.old.step(R.lim(fx), st), R.old.frames(callers), cs,
      fs => m => c => Old.Wasm.call.go(k, ots(fx), ofs(fx), fs, m, c)))):
  match st:
    case Ex.Wasm.Step.next{+f, +s}:
      (hf, hs) = hst
      +o = Old.Wasm.call.go(k, ots(fx), ofs(fx), Con{R.old.frame(f), R.old.frames(callers)}, R.old.mem(R.lim(fx), s), cs)
      %Equal.sym(Old.Wasm.Call, old.add(n, Old.Wasm.call.plus(o)), old.add(1n+n, o), add.plus(n, o)) :
        sim.call(R.lim(fx), Wa.Wasm.call.go(k, 1n+n, fx, Con{f, callers}, s, cs), _)
      ih(Con{f, callers}, s, cs, (hf, hcallers), hs)
    case Ex.Wasm.Step.call{+callee, +caller, +s}:
      (hce, h1) = hst
      (hcr, hs) = h1
      +fs2: List<&2, Ex.Wasm.Frame> = Con{callee, Con{caller, callers}}
      +cs2 = List.drop(&2, Nat, cs, 1n)
      %Equal.sym(Nat, List.length(&2, Old.Wasm.Frame, R.old.frames(callers)), List.length(&2, Ex.Wasm.Frame, callers), frames.length.old(callers)) :
        sim.call(R.lim(fx), Wa.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), fs2, s, cs2,
            fs => s2 => c => Wa.Wasm.call.go(k, 1n+n, fx, fs, s2, c)),
          old.add(n, Old.Wasm.call.plus(Old.Wasm.call.pushed(Old.Wasm.grants.call(cs, 2n+_), R.old.frames(fs2), R.old.mem(R.lim(fx), s), cs2,
            fs => m => c => Old.Wasm.call.go(k, ots(fx), ofs(fx), fs, m, c)))))
      %grants.call.old(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)) :
        sim.call(R.lim(fx), Wa.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), fs2, s, cs2,
            fs => s2 => c => Wa.Wasm.call.go(k, 1n+n, fx, fs, s2, c)),
          old.add(n, Old.Wasm.call.plus(Old.Wasm.call.pushed(_, R.old.frames(fs2), R.old.mem(R.lim(fx), s), cs2,
            fs => m => c => Old.Wasm.call.go(k, ots(fx), ofs(fx), fs, m, c)))))
      pushed.sim(fx, k, n, Wa.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), fs2, s, cs2, (hce, (hcr, hcallers)), hs, ih)
    case Ex.Wasm.Step.tail{callee, s}:
      match hst:
    case Ex.Wasm.Step.done{rs, s}:
      (hrs, hs) = hst
      return.sim(fx, k, n, rs, callers, s, cs, hrs, hcallers, hs, ih)
    case Ex.Wasm.Step.trap{s}:
      ({==}, hst)
    case Ex.Wasm.Step.throw{a, s}:
      match hst:

def go.con(
  +fx: Ex.Wasm.Fixed, +k: Nat, +n: Nat, +f: Ex.Wasm.Frame, +callers: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hcallers: R.ok.frames(callers),
  sim: R.sim.step(R.lim(fx), Ex.Wasm.step(fx, f, s), Old.Wasm.step(ots(fx), ofs(fx), R.old.frame(f), R.old.mem(R.lim(fx), s))),
  ih: @fs2: List<&2, Ex.Wasm.Frame> -> @s2: Ex.Wasm.Store -> @c2: List<&2, Nat> -> @h1: R.ok.frames(fs2) -> @h2: R.ok.store(s2) ->
    go.goal(fx, k, 1n+n, fs2, s2, c2)
) -> go.goal(fx, 1n+k, n, Con{f, callers}, s, cs):
  (e, hst) = sim
  %e : sim.call(R.lim(fx), Wa.Wasm.call.stepped(Ex.Wasm.step(fx, f, s), callers, cs, 1n+n, fs => s2 => c => Wa.Wasm.call.go(k, 1n+n, fx, fs, s2, c)),
    old.add(n, Old.Wasm.call.stepped(_, R.old.frames(callers), cs, fs => m => c => Old.Wasm.call.go(k, ots(fx), ofs(fx), fs, m, c))))
  stepped.sim(fx, k, n, Ex.Wasm.step(fx, f, s), hst, callers, cs, hcallers, ih)

# the run of a call stack of the subset, on a store of the subset, of a
# module whose functions are of the subset, ends as the old one, n steps
# later
def go.sim(
  fuel: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, frames: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)), hfr: R.ok.frames(frames), hs: R.ok.store(s)
) -> go.goal(fx, fuel, n, frames, s, cs):
  match fuel frames:
    case 0n _:
      ({==}, Unit{})
    case 1n+k Nil{}:
      ({==}, hs)
    case 1n+(+k) Con{+f, +callers}:
      (hf, hcallers) = hfr
      go.con(fx, k, n, f, callers, s, cs, hcallers, St.step(fx, f, s, hfs, hf, hs),
        fs2 => s2 => c2 => h1 => h2 => go.sim(k, 1n+n, fx, fs2, s2, c2, hfs, h1, h2))

# A call
# ------

def locals.old(+args: List<&2, Sx.Wasm.Value>, +ls: List<&2, Sx.Wasm.Valtype>, hls: R.ok.i32s(ls)) ->
  {R.old.values(List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))) ==
    List.append(&2, U32, R.old.values(args), List.replicate(U32, List.length(&2, Sx.Wasm.Valtype, ls), 0)) : List<&2, U32>}:
  %Ls.defaults.old(ls, hls) :
    {R.old.values(List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))) == List.append(&2, U32, R.old.values(args), _) : List<&2, U32>}
  Ls.append.old(args, Ex.Wasm.defaults(ls))

def called.sim(
  +fuel: Nat, +fx: Ex.Wasm.Fixed, ok: Bool, +frame: Ex.Wasm.Frame, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)), hf: R.ok.frame(frame), hs: R.ok.store(s)
) -> sim.call(R.lim(fx), Wa.Wasm.call.pushed(ok, [frame], s, cs, fs => st => c => Wa.Wasm.call.go(fuel, 0n, fx, fs, st, c)),
    Old.Wasm.call.pushed(ok, [R.old.frame(frame)], R.old.mem(R.lim(fx), s), cs, fs => m => c => Old.Wasm.call.go(fuel, ots(fx), ofs(fx), fs, m, c))):
  match ok:
    case True{}:
      +o = Old.Wasm.call.go(fuel, ots(fx), ofs(fx), [R.old.frame(frame)], R.old.mem(R.lim(fx), s), cs)
      %add.zero(o) : sim.call(R.lim(fx), Wa.Wasm.call.go(fuel, 0n, fx, [frame], s, cs), _)
      go.sim(fuel, 0n, fx, [frame], s, cs, hfs, (hf, Unit{}), hs)
    case False{}:
      ({==}, Unit{})

# a call of a function of the subset, to arguments of the subset, on a store
# of the subset, ends as the old call
def call.sim(
  +fuel: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)), +hfunc: R.ok.func(func), hargs: R.ok.values(args), hs: R.ok.store(s)
) -> sim.call(R.lim(fx), Wa.Wasm.call(fuel, fx, q, func, args, s, cs),
    Old.Wasm.call(fuel, ots(fx), ofs(fx), q, R.old.func(func), R.old.values(args), R.old.mem(R.lim(fx), s), cs)):
  match func:
    case Sx.Wasm.Func{x, +ls, +body}:
      (hls, hb) = hfunc
      +frame: Ex.Wasm.Frame = Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}
      +cs2 = List.drop(&2, Nat, cs, 1n)
      %grants.call.old(cs, 1n) :
        sim.call(R.lim(fx), Wa.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 1n), [frame], s, cs2, fs => st => c => Wa.Wasm.call.go(fuel, 0n, fx, fs, st, c)),
          Old.Wasm.call.pushed(_, [Old.Wasm.Frame{R.old.instrs(body), Nil{}, q, Nil{},
            List.append(&2, U32, R.old.values(args), List.replicate(U32, List.length(&2, Sx.Wasm.Valtype, ls), 0))}],
            R.old.mem(R.lim(fx), s), cs2, fs => m => c => Old.Wasm.call.go(fuel, ots(fx), ofs(fx), fs, m, c)))
      %locals.old(args, ls, hls) :
        sim.call(R.lim(fx), Wa.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 1n), [frame], s, cs2, fs => st => c => Wa.Wasm.call.go(fuel, 0n, fx, fs, st, c)),
          Old.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 1n), [Old.Wasm.Frame{R.old.instrs(body), Nil{}, q, Nil{}, _}],
            R.old.mem(R.lim(fx), s), cs2, fs => m => c => Old.Wasm.call.go(fuel, ots(fx), ofs(fx), fs, m, c)))
      called.sim(fuel, fx, Wa.Wasm.grants.call(cs, 1n), frame, s, cs2, hfs,
        (hb, (Unit{}, (Unit{}, Ls.append.ok(args, Ex.Wasm.defaults(ls), hargs, Ls.defaults.ok(ls, hls))))), hs)
