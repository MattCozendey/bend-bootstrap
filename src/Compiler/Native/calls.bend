import Base
import ../../Book/impl.bend as Bk
import ../Flow/impl.bend as Fl
import ../Flow/spec.bend as Fs
import ./impl.bend as Nt

# Forks
# =====
#
# A call A runs, and the frame f above the others waits for its value. It is a fork when the code of f
# comes for sure to a call B that does not use this value. Then somebody else can run B while A runs.
#
# B needs no code of its own: the other one enters f with a hole in the place of the value of A, and is done
# when a value comes back to the frame g that f pushes under B. When A gives x, the first one enters f with x as
# always, makes g with its real values, and gives the value of B to g in place of running B.
# The frame g can be a fork again while its values have holes: so a chain of calls runs side by side.

# the levels of the values of a block that are not there yet
def Holes() -> Data:
  List<&2, Nat>

def Holes.has(hs: Holes(), +i: Nat) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Nat.is_eq(j, i), Holes.has(rest, i))

def Atom.is_there(a: Fl.Atom, hs: Holes()) -> Bool:
  match a:
    case Fl.Atom.loc{i}:
      Bool.not(Holes.has(hs, i))
    case Fl.Atom.imm{_}:
      True{}

def Atoms.are_there(as: List<&2, Fl.Atom>, +hs: Holes()) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Atom.is_there(a, hs) && Atoms.are_there(rest, hs)

# the holes of a list of the values as, whose first one gets the level i
def Holes.kept(as: List<&2, Fl.Atom>, +i: Nat, +hs: Holes()) -> Holes():
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Bool.pick(Holes(), Atom.is_there(a, hs), Holes.kept(rest, 1n+i, hs), Con{i, Holes.kept(rest, 1n+i, hs)})

# those of the values of a frame that waits: its first value is not there either
def Holes.frame(as: List<&2, Fl.Atom>, hs: Holes()) -> Holes():
  Con{0n, Holes.kept(as, 1n, hs)}

def Op.is_there(o: Fl.Op, +hs: Holes()) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      Atom.is_there(a, hs) && Atom.is_there(b, hs)
    case Fl.Op.con{a, b}:
      Atom.is_there(a, hs) && Atom.is_there(b, hs)
    case Fl.Op.ctor{_, as}:
      Atoms.are_there(as, hs)
    case Fl.Op.fun{_, as}:
      Atoms.are_there(as, hs)
    case Fl.Op.exp{_, as}:
      Atoms.are_there(as, hs)
    case Fl.Op.prim{_, a, b}:
      Atom.is_there(a, hs) && Atom.is_there(b, hs)
    case Fl.Op.pick{_, a, b, x, y}:
      Atom.is_there(a, hs) && Atom.is_there(b, hs) && Atom.is_there(x, hs) && Atom.is_there(y, hs)
    case Fl.Op.whole{a}:
      Atom.is_there(a, hs)

# o only puts its values in a cell. It gives something whatever they are, so a hole may go in
def Op.is_cell(o: Fl.Op) -> Bool:
  match o:
    case Fl.Op.prim{_, _, _}:
      False{}
    case Fl.Op.pick{_, _, _, _, _}:
      False{}
    case _:
      True{}

def Op.holes.if(there: Bool, cell: Bool, n: Nat, hs: Holes()) -> Maybe<&2, Holes()>:
  match there cell:
    case True{} _:
      Some{hs}
    case False{} True{}:
      Some{Con{n, hs}}
    case False{} False{}:
      None{}

# the holes after o, which binds the level n; none: o needs a value that is not there
def Op.holes(+o: Fl.Op, n: Nat, +hs: Holes()) -> Maybe<&2, Holes()>:
  Op.holes.if(Op.is_there(o, hs), Op.is_cell(o), n, hs)

def Holes.when(there: Bool, hs: Holes()) -> Maybe<&2, Holes()>:
  match there:
    case True{}:
      Some{hs}
    case False{}:
      None{}

# the holes after the next instruction of c, in a block with n values so far; none: it needs a value that is not
# there, or it leaves the block
def Code.holes(c: Fl.Code, n: Nat, +hs: Holes()) -> Maybe<&2, Holes()>:
  match c:
    case Fl.Code.op{o, _}:
      Op.holes(o, n, hs)
    case Fl.Code.push{_, _, _}:
      Some{hs}
    case Fl.Code.open{a, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.split{_, a, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.unpair{a, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.pair{_, a, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.data{a, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.rfl{a, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.mat{a, _, _, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.norm{a, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.arm{a, _, _, _, _, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.more{a, _, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.num{_, a, _, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.test{_, a, b, _, _}:
      Holes.when(Atom.is_there(a, hs) && Atom.is_there(b, hs), hs)
    case Fl.Code.len{a, _, _}:
      Holes.when(Atom.is_there(a, hs), hs)
    case Fl.Code.at{a, n, i, _, _}:
      Holes.when(Atom.is_there(a, hs) && Atom.is_there(n, hs) && Atom.is_there(i, hs), hs)
    case Fl.Code.put{a, n, i, x, _, _}:
      Holes.when(Atom.is_there(a, hs) && Atom.is_there(n, hs) && Atom.is_there(i, hs) && Atom.is_there(x, hs), hs)
    case _:
      None{}

# The test on the code
# --------------------
#
# One walk of the code of a frame. It says for each push whether the code after it is a B.

# a frame g that waits for the value of a B, and the holes of its values
type Rejoin is Data:
  Rejoin{g: Nt.Fn, hs: Holes()}

type Look is Data:
  # there: the code uses no hole. calls: it makes a call. ws: the frames in it that wait for a B
  Look{there: Bool, calls: Bool, ws: List<&2, Rejoin>}

# the same code, after an operation: there: it uses no hole
def Look.hide(there: Bool, s: Look) -> Look:
  match s:
    case Look{t, c, ws}:
      Look{there && t, c, ws}

def Look.op(there: Bool, hs: Maybe<&2, Holes()>, more: Holes() -> Look, ws: List<&2, Rejoin>) -> Look:
  match hs:
    case Some{h}:
      Look.hide(there, more(h))
    case None{}:
      Look{False{}, True{}, ws}

# a code that starts with the use of a value. ws: the frames found elsewhere
def Look.use(there: Bool, s: Look, ws: List<&2, Rejoin>) -> Look:
  match there:
    case True{}:
      s
    case False{}:
      Look{False{}, True{}, ws}

# a push of g with the values as, before the code of s. ws: the frames found elsewhere. When the code of s is a B, the
# frames in it are not counted: they belong to the work of B
def Look.push(g: Nt.Fn, +as: List<&2, Fl.Atom>, +hs: Holes(), s: Look, ws: List<&2, Rejoin>) -> Look:
  match s:
    case Look{True{}, True{}, _}:
      Look{Atoms.are_there(as, hs), True{}, Con{Rejoin{g, Holes.frame(as, hs)}, ws}}
    case Look{t, _, rs}:
      Look{t && Atoms.are_there(as, hs), True{}, rs}

def Look.join(t: Bool, c: Bool, s: Look) -> Look:
  match s:
    case Look{t2, c2, ws}:
      Look{t && t2, Bool.or(c, c2), ws}

def Look.both(h: List<&2, Rejoin> -> Look, m: Look) -> Look:
  match m:
    case Look{t, c, ws}:
      Look.join(t, c, h(ws))

# the code c of a block with n values so far and the holes hs. ws: the frames found so far
def Code.scan(c: Fl.Code, +n: Nat, +hs: Holes(), +ws: List<&2, Rejoin>) -> Look:
  match c:
    case Fl.Code.op{+o, d}:
      Look.op(Op.is_there(o, hs), Op.holes(o, n, hs), h => Code.scan(d, 1n+n, h, ws), ws)
    case Fl.Code.push{g, as, d}:
      Look.push(g, as, hs, Code.scan(d, n, hs, ws), ws)
    case Fl.Code.open{a, d}:
      Look.use(Atom.is_there(a, hs), Code.scan(d, 2n+n, hs, ws), ws)
    case Fl.Code.split{_, a, d}:
      Look.use(Atom.is_there(a, hs), Code.scan(d, 2n+n, hs, ws), ws)
    case Fl.Code.unpair{a, d}:
      Look.use(Atom.is_there(a, hs), Code.scan(d, 3n+n, hs, ws), ws)
    case Fl.Code.pair{_, a, d}:
      Look.use(Atom.is_there(a, hs), Code.scan(d, 2n+n, hs, ws), ws)
    case Fl.Code.data{a, d}:
      Look.use(Atom.is_there(a, hs), Code.scan(d, n, hs, ws), ws)
    case Fl.Code.rfl{a, d}:
      Look.use(Atom.is_there(a, hs), Code.scan(d, n, hs, ws), ws)
    case Fl.Code.mat{a, _, h, m}:
      Look.use(Atom.is_there(a, hs), Look.both(r => Code.scan(h, n, hs, r), Code.scan(m, n, hs, ws)), ws)
    case Fl.Code.norm{a, d}:
      Look.use(Atom.is_there(a, hs), Code.scan(d, 1n+n, hs, ws), ws)
    case Fl.Code.arm{a, _, k, h, o, m}:
      Look.use(Atom.is_there(a, hs), Look.both(r => Code.scan(h, Nat.add(k, n), hs, r), Look.both(r => Code.scan(o, n, hs, r), Code.scan(m, n, hs, ws))), ws)
    case Fl.Code.more{a, h, m}:
      Look.use(Atom.is_there(a, hs), Look.both(r => Code.scan(h, n, hs, r), Code.scan(m, n, hs, ws)), ws)
    case Fl.Code.num{_, a, h, m}:
      Look.use(Atom.is_there(a, hs), Look.both(r => Code.scan(h, n, hs, r), Code.scan(m, n, hs, ws)), ws)
    case Fl.Code.test{_, a, b, h, m}:
      Look.use(Atom.is_there(a, hs) && Atom.is_there(b, hs), Look.both(r => Code.scan(h, n, hs, r), Code.scan(m, n, hs, ws)), ws)
    case Fl.Code.len{a, h, m}:
      Look.use(Atom.is_there(a, hs), Look.both(r => Code.scan(h, 1n+n, hs, r), Code.scan(m, n, hs, ws)), ws)
    case Fl.Code.at{a, k, i, h, m}:
      Look.use(Atom.is_there(a, hs) && Atom.is_there(k, hs) && Atom.is_there(i, hs), Look.both(r => Code.scan(h, 1n+n, hs, r), Code.scan(m, n, hs, ws)), ws)
    case Fl.Code.put{a, k, i, x, h, m}:
      Look.use(Atom.is_there(a, hs) && Atom.is_there(k, hs) && Atom.is_there(i, hs) && Atom.is_there(x, hs),
        Look.both(r => Code.scan(h, 1n+n, hs, r), Code.scan(m, n, hs, ws)), ws)
    case Fl.Code.ret{a}:
      Look{Atom.is_there(a, hs), False{}, ws}
    case Fl.Code.eval{a}:
      Look{Atom.is_there(a, hs), True{}, ws}
    case Fl.Code.app{_, f, x}:
      Look{Atom.is_there(f, hs) && Atom.is_there(x, hs), True{}, ws}
    case Fl.Code.apply{_, f, p}:
      Look{Atom.is_there(f, hs) && Atom.is_there(p, hs), True{}, ws}
    case Fl.Code.jump{_, as}:
      Look{Atoms.are_there(as, hs), True{}, ws}
    case Fl.Code.min{a, b}:
      Look{Atom.is_there(a, hs) && Atom.is_there(b, hs), False{}, ws}
    case Fl.Code.stuck{}:
      Look{True{}, False{}, ws}

def Look.is_beside(s: Look) -> Bool:
  match s:
    case Look{there, calls, _}:
      there && calls

def Look.waits(s: Look) -> List<&2, Rejoin>:
  match s:
    case Look{_, _, ws}:
      ws

# the frames that wait for a B in the block of a frame whose values have the holes hs. None: it is no fork. The
# compiler asks this once for each push of a frame, with the hole 0, and for each frame of the answer with its holes
def Block.waits(b: Fl.Block, hs: Holes()) -> List<&2, Rejoin>:
  match b:
    case Fl.Block{_, Fl.Way.frame{}, n, c}:
      Look.waits(Code.scan(c, n, hs, Nil{}))
    case _:
      Nil{}

# The call beside
# ---------------

# B: its code c with the values e, which have the holes hs, and the frame g that waits for its value, whose values
# have the holes gs. js: the frames that f pushed before g
type Beside is Data:
  Beside{c: Fl.Code, e: Fl.Val, hs: Holes(), g: Fl.Frame, gs: Holes(), js: List<&2, Fl.Frame>}

def Beside.with(ok: Bool, vs: Maybe<&2, Fl.Val>, g: Nt.Fn, as: List<&2, Fl.Atom>, d: Fl.Code, e: Fl.Val, +hs: Holes(), js: List<&2, Fl.Frame>) -> Maybe<&2, Beside>:
  match ok vs:
    case True{} Some{ws}:
      Some{Beside{d, e, hs, Fl.Frame{g, ws}, Holes.frame(as, hs), js}}
    case _ _:
      None{}

# the B that starts after the next instruction of c, when that is the push of its g
def Beside.here(c: Fl.Code, +e: Fl.Val, +hs: Holes(), js: List<&2, Fl.Frame>) -> Maybe<&2, Beside>:
  match c:
    case Fl.Code.push{g, +as, +d}:
      Beside.with(Look.is_beside(Code.scan(d, Fl.Val.length(e), hs, Nil{})), Fl.Atom.vals(e, as), g, as, d, e, hs, js)
    case _:
      None{}

def Beside.or(b: Maybe<&2, Beside>, hs: Maybe<&2, Holes()>, more: Holes() -> Maybe<&2, Beside>) -> Maybe<&2, Beside>:
  match b hs:
    case Some{x} _:
      Some{x}
    case None{} Some{h}:
      more(h)
    case None{} None{}:
      None{}

# the first B that the machine comes to from s in at most k steps, while it uses no hole and stays in the block
def Beside.find(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Holes()) -> Maybe<&2, Beside>:
  match k s:
    case 1n+m Fl.Step.next{Fl.State{+c, +e, +js}}:
      Beside.or(Beside.here(c, e, hs, js), Code.holes(c, Fl.Val.length(e), hs),
        h => Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), h))
    case _ _:
      None{}

# the B beside the call that the frame f waits for. x: the value of this call, or anything when it is a hole
def Frame.beside(k: Nat, +bs: List<&2, Fl.Block>, hs: Holes(), f: Fl.Frame, x: Fl.Val) -> Maybe<&2, Beside>:
  Beside.find(k, bs, Fl.Step.ret(bs, x, [f]), hs)

# the frames of b, with g on top, on the frames fs
def Beside.frames(b: Beside, fs: List<&2, Fl.Frame>) -> List<&2, Fl.Frame>:
  match b:
    case Beside{_, _, _, g, _, js}:
      Con{g, List.append(&2, Fl.Frame, js, fs)}

# the start of B with the values e on the frames fs
def Beside.start(b: Beside, e: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.Step:
  match b:
    case Beside{c, _, _, _, _, _}:
      Fl.Step.next{Fl.State{c, e, fs}}

def Beside.values(b: Beside) -> Fl.Val:
  match b:
    case Beside{_, e, _, _, _, _}:
      e

def Beside.holes(b: Beside) -> Holes():
  match b:
    case Beside{_, _, hs, _, _, _}:
      hs

# the B after b in a chain, while neither the value of b nor its other holes are there
def Beside.next(k: Nat, bs: List<&2, Fl.Block>, b: Beside) -> Maybe<&2, Beside>:
  match b:
    case Beside{_, _, _, g, gs, _}:
      Frame.beside(k, bs, gs, g, Fl.Val.opq{})

# What a fork promises
# --------------------

# e and u are the same values, but for the holes hs
def Alike(+hs: Holes(), +e: Fl.Val, +u: Fl.Val) -> Type:
  {Fl.Val.length(e) == Fl.Val.length(u) : Nat} &
    (@+i: Nat -> {Holes.has(hs, i) == False{} : Bool} -> {Fl.Val.at(e, i) == Fl.Val.at(u, i) : Maybe<&2, Fl.Val>})

# the values that came for the holes hs are terms
def Holes.are_terms(hs: Holes(), +e: Fl.Val) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{i, rest}:
      Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(e, i), Fl.Val.opq{})) && Holes.are_terms(rest, e)

# where a call is after some steps
type Stage is Data:
  # it still runs
  Stage.more{}
  # its value has come back to the frames below it
  Stage.back{y: Fl.Val}
  Stage.stuck{}
  Stage.wrong{}

# the step s of a call on the frames fs is in the stage h
def Stage.holds(h: Stage, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>, +s: Fl.Step) -> Type:
  match h:
    case Stage.more{}:
      Sigma<Fl.Code, c => Sigma<Fl.Val, e => Sigma<List<&2, Fl.Frame>, js =>
        {s == Fl.Step.next{Fl.State{c, e, List.append(&2, Fl.Frame, js, fs)}} : Fl.Step}>>>
    case Stage.back{y}:
      {s == Fl.Step.ret(bs, y, fs) : Fl.Step}
    case Stage.stuck{}:
      {s == Fl.Step.stuck{} : Fl.Step}
    case Stage.wrong{}:
      {s == Fl.Step.wrong{} : Fl.Step}

# the stage h after m steps says all of the first n steps: a call that still runs has done all n
def Stage.is_after(h: Stage, +m: Nat, +n: Nat) -> Bool:
  match h:
    case Stage.more{}:
      Nat.is_eq(m, n)
    case _:
      Nat.is_le(m, n)

# whatever stands in the holes, and whatever frames wait below, B does the same: after each number of steps it still
# runs, has given the same value, is stuck or is wrong
def Beside.is_one(+bs: List<&2, Fl.Block>, +b: Beside) -> Type:
  @+n: Nat -> Sigma<Nat, m => Sigma<Stage, h =>
    {Stage.is_after(h, m, n) == True{} : Bool} &
    (@+e: Fl.Val -> Alike(Beside.holes(b), Beside.values(b), e) -> @+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> ->
      Stage.holds(h, bs, Con{f, fs}, Fl.State.run(m, bs, Beside.start(b, e, Con{f, fs}))))>>

# B gives y, as the one who runs it with the holes sees it
def Beside.gives(+bs: List<&2, Fl.Block>, +b: Beside, +y: Fl.Val) -> Type:
  @+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Sigma<Nat, n =>
    {Fl.State.run(n, bs, Beside.start(b, Beside.values(b), Con{f, fs})) == Fl.Step.ret(bs, y, Con{f, fs}) : Fl.Step}>

# r is b with other values in the holes: the same code of B, and the same frame g
def Beside.is_like(b: Beside, r: Beside) -> Type:
  match b r:
    case Beside{+c, e, +hs, Fl.Frame{+g, vs}, +gs, _} Beside{d, u, is, Fl.Frame{h, ws}, ks, _}:
      {c == d : Fl.Code} & {hs == is : Holes()} & {g == h : Nt.Fn} & {gs == ks : Holes()} &
        Alike(hs, e, u) & Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws})

# the call A gave x to the frame f with the real values ws. r: the call b with these values.
# The program comes to B, under it the real g. And when somebody has the value y of B, it goes on from g with y
def Beside.is_needed(+bs: List<&2, Fl.Block>, +b: Beside, +r: Beside, +f: Fl.Frame, +x: Fl.Val) -> Type:
  @+fs: List<&2, Fl.Frame> ->
    Sigma<Nat, n => {Fl.State.run(n, bs, Fl.Step.ret(bs, x, Con{f, fs})) == Beside.start(r, Beside.values(r), Beside.frames(r, fs)) : Fl.Step}> &
    (@+y: Fl.Val -> Beside.gives(bs, b, y) ->
      Sigma<Nat, n => {Fl.State.run(n, bs, Fl.Step.ret(bs, x, Con{f, fs})) == Fl.Step.ret(bs, y, Beside.frames(r, fs)) : Fl.Step}>)

# LAW: both calls of a fork are needed, the second one does not depend on the first, and with their values the program
# goes on as when one call ran after the other. b: found with the values vs and h, of which those at hs are holes.
# Then for all real values ws and x: the program comes to b with them. Only when a value for a hole is no term
# can it be wrong before, as it is without a fork
law a_fork_needs_both_calls:
  for +bs: List<&2, Fl.Block>
  for +k: Nat
  for +hs: Holes()
  for +f: Nt.Fn
  for +vs: Fl.Val
  for +h: Fl.Val
  for +b: Beside
  for found: {Frame.beside(k, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Maybe<&2, Beside>}
  Beside.is_one(bs, b) &
    (@+ws: Fl.Val -> @+x: Fl.Val -> Alike(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}) ->
      Either<
        {Holes.are_terms(hs, Fl.Val.con{x, ws}) == False{} : Bool} &
          (@+fs: List<&2, Fl.Frame> -> Sigma<Nat, n => {Fl.State.run(n, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs})) == Fl.Step.wrong{} : Fl.Step}>),
        Sigma<Beside, r => {Frame.beside(k, bs, hs, Fl.Frame{f, ws}, x) == Some{r} : Maybe<&2, Beside>} &
          Beside.is_like(b, r) & Beside.is_needed(bs, b, r, Fl.Frame{f, ws}, x)>>)

# The pair of two waiting calls
# -----------------------------

type Call is Data:
  Call{f: Nt.Fn, xs: Fl.Val}

def Call.thunk(c: Call) -> Fl.Val:
  match c:
    case Call{f, xs}:
      Fl.Val.exp{f, xs}

type Fork is Data:
  Fork{q: Bk.Quan, a: Call, b: Call}

def Fork.of(v: Fl.Val) -> Maybe<&2, Fork>:
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{f, xs}, Fl.Val.exp{g, ys}}:
      Some{Fork{Bk.Quan.Q1{}, Call{f, xs}, Call{g, ys}}}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{f, xs}, Fl.Val.exp{g, ys}}:
      Some{Fork{Bk.Quan.Q2{}, Call{f, xs}, Call{g, ys}}}
    case _:
      None{}

def Returns(+p: Fs.Prog, +c: Call, +v: Fl.Val) -> Type:
  {Fl.Val.is_term(v) == True{} : Bool} &
    (@+fs: List<&2, Fl.Frame> ->
      Sigma<Nat, n => {Fl.State.run(n, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), Call.thunk(c), fs)) ==
        Fl.Step.ret(Fs.Prog.blocks(p), v, fs) : Fl.Step}>)

def Fork.left(q: Bk.Quan, b: Call, fs: List<&2, Fl.Frame>) -> List<&2, Fl.Frame>:
  Con{Fl.Frame{Fl.Rt.pair_a(q), Fl.Val.con{Call.thunk(b), Fl.Val.nil{}}}, fs}

def Fork.right(q: Bk.Quan, x: Fl.Val, fs: List<&2, Fl.Frame>) -> List<&2, Fl.Frame>:
  Con{Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{x, Fl.Val.nil{}}}, fs}

# LAW: the old form. A pair of two waiting calls is a fork: its first frame is Rt.pair_a, and the
# call beside the first one is the second.
law a_pair_of_calls_is_a_fork:
  for +p: Fs.Prog
  for +v: Fl.Val
  for +q: Bk.Quan
  for +a: Call
  for +b: Call
  for split: {Fork.of(v) == Some{Fork{q, a, b}} : Maybe<&2, Fork>}
  for +fs: List<&2, Fl.Frame>
  for +x: Fl.Val
  for +y: Fl.Val
  Sigma<Nat, n => {Fl.State.run(n, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), v, fs)) ==
    Fl.Step.eval(Fs.Prog.blocks(p), Call.thunk(a), Fork.left(q, b, fs)) : Fl.Step}> &
    Sigma<Nat, m => {Fl.State.run(m, Fs.Prog.blocks(p), Fl.Step.ret(Fs.Prog.blocks(p), x, Fork.left(q, b, fs))) ==
      Fl.Step.eval(Fs.Prog.blocks(p), Call.thunk(b), Fork.right(q, x, fs)) : Fl.Step}> &
    (Returns(p, a, x) -> Returns(p, b, y) ->
      Sigma<Nat, k => {Fl.State.run(k, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), v, fs)) ==
        Fl.Step.ret(Fs.Prog.blocks(p), Fl.Val.tup{q, x, y}, fs) : Fl.Step}>)
