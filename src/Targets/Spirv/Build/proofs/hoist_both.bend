# frames in time: a run of the program with both versions of each block
# =====================================================================
#
# ../group.bend keeps each block of a program p and adds the new ones (Obj.of.hoists). No block of p names a new one: a lane comes to one
# only when it enters a block that has one of the kind Early.block, and only when it wants to (Go.early of ../../Machine/group.bend). So a
# run has a choice in each step. Here is what such a run has to do with the run of p, for all choices.
#
# In p a frame f waits, and pushes g when it has its value. In the other run f may wait under its new name, with g below it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../group.bend as Gb
import ./hoist_spec.bend as H

# Runs
# ----

# the block b under the name f
def Block.as(f: Nt.Fn, b: Fl.Block) -> Fl.Block:
  match b:
    case Fl.Block{_, w, n, c}:
      Fl.Block{f, w, n, c}

# what a lane that wants to go early finds under the name of b: the new block, when it may go there
def Block.enter(e: Gb.Early, b: Fl.Block, t: Gb.Hoists()) -> Fl.Block:
  match e b:
    case Gb.Early.block{} Fl.Block{+f, w, n, c}:
      Block.as(f, Gb.Block.hoist(Fl.Block{f, w, n, c}, t))
    case _ b2:
      b2

def Blocks.enter(bs: List<&2, Fl.Block>, +t: Gb.Hoists()) -> List<&2, Fl.Block>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      Con{Block.enter(Gb.Block.early(b, t), b, t), Blocks.enter(rest, t)}

# go: whether the lane goes early
def Home.enter(go: Bool, +bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match go:
    case True{}:
      Blocks.enter(bs, H.Home.hoists(bs))
    case False{}:
      bs

def Parts.enter(ps: List<&2, Fs.Part>, +go: Bool) -> List<&2, Fs.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, +bs}, rest}:
      Con{Fs.Part{h, List.append(&2, Fl.Block, Home.enter(go, bs), Gb.Blocks.early(bs, H.Home.hoists(bs)))}, Parts.enter(rest, go)}

# the blocks that a step finds: those of p, and behind the ones of each home the new ones
def New(p: Fs.Prog, +go: Bool) -> List<&2, Fl.Block>:
  match p:
    case Fs.Prog{st, ps}:
      Fs.Prog.blocks(Fs.Prog{st, Parts.enter(ps, go)})

# a run with one choice for each step
def Run(gos: List<&2, Bool>, +p: Fs.Prog, s: Fl.Step) -> Fl.Step:
  match gos s:
    case Con{go, rest} Fl.Step.next{u}:
      Run(rest, p, Fl.State.step(New(p, go), u))
    case _ s2:
      s2

# The same place
# --------------

# gs is the stack fs, where w frames wait under their new names, each with its g below it
def Stack(+ps: List<&2, Fs.Part>, +w: Nat, fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>) -> Data:
  match fs:
    case Nil{}:
      Sigma<&2, &2, {w == 0n : Nat}, _ => {gs == Nil{} : List<&2, Fl.Frame>}>
    case Con{Fl.Frame{+f, +vs}, rest}:
      Either<&2, &2,
        Sigma<&2, &2, List<&2, Fl.Frame>, +hs => Sigma<&2, &2, {gs == Con{Fl.Frame{f, vs}, hs} : List<&2, Fl.Frame>}, _ => Stack(ps, w, rest, hs)>>,
        Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, List<&2, Fl.Block>, +bs => Sigma<&2, &2, Nt.Fn, +g => Sigma<&2, &2, List<&2, Fl.Atom>, +as => Sigma<&2, &2, Fl.Val, +xs => Sigma<&2, &2, Nat, +v => Sigma<&2, &2, List<&2, Fl.Frame>, +hs =>
          Sigma<&2, &2, J.Among(ps, h, bs), _ => Sigma<&2, &2, {Gb.Hoists.get(H.Home.hoists(bs), f) == Some{Gb.Hoist{f, g, as}} : Maybe<&2, Gb.Hoist>}, _ => Sigma<&2, &2, {Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as) == Some{xs} : Maybe<&2, Fl.Val>}, _ =>
            Sigma<&2, &2, {w == 1n+v : Nat}, _ => Sigma<&2, &2, {gs == Con{Fl.Frame{Gb.Fn.early(f), vs}, Con{Fl.Frame{g, xs}, hs}} : List<&2, Fl.Frame>}, _ => Stack(ps, v, rest, hs)>>>>>>>>>>>>>

# d is the code c, or c is in a block of a home, and d is c as the new blocks write it
def Same.code(+ps: List<&2, Fs.Part>, +c: Fl.Code, +d: Fl.Code) -> Data:
  Either<&2, &2, {c == d : Fl.Code},
    Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, List<&2, Fl.Block>, +bs => Sigma<&2, &2, J.Among(ps, h, bs), _ => Sigma<&2, &2, {H.Code.is_framed(c, h, bs) == True{} : Bool}, _ => {Gb.Code.hoist(c, H.Home.hoists(bs)) == d : Fl.Code}>>>>>

# the state u of the other run is where the state s of p is
def Same(+ps: List<&2, Fs.Part>, +w: Nat, s: Fl.State, u: Fl.State) -> Data:
  match s u:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +a, +gs}:
      Sigma<&2, &2, Same.code(ps, c, d), _ => Sigma<&2, &2, {e == a : Fl.Val}, _ => Stack(ps, w, fs, gs)>>

# x: u is between the push of g and that of f, and x comes next. Else x is u
def Comes(+p: Fs.Prog, late: Bool, +u: Fl.State, +x: Fl.State) -> Data:
  match late:
    case True{}:
      {Fl.State.step(New(p, False{}), u) == Fl.Step.next{x} : Fl.Step}
    case False{}:
      {u == x : Fl.State}

# r: what the other run gives in n steps, when w frames waited under new names at its start. When it ends, p, from s, gives the same in n + w
# steps. When it goes on, p is at the same place after m steps, with v such frames in the other run. Or p is wrong: never for a book
def Follows(+p: Fs.Prog, +w: Nat, +n: Nat, +s: Fl.State, r: Fl.Step) -> Data:
  match p r:
    case Fs.Prog{+st, +ps} Fl.Step.next{+u}:
      Either<&2, &2, {Fl.State.run(Nat.add(n, w), H.Old(Fs.Prog{st, ps}), Fl.Step.next{s}) == Fl.Step.wrong{} : Fl.Step},
        Sigma<&2, &2, Bool, +late => Sigma<&2, &2, Nat, +m => Sigma<&2, &2, Nat, +v => Sigma<&2, &2, Fl.State, +t => Sigma<&2, &2, Fl.State, +x =>
          Sigma<&2, &2, {Fl.State.run(m, H.Old(Fs.Prog{st, ps}), Fl.Step.next{s}) == Fl.Step.next{t} : Fl.Step}, _ => Sigma<&2, &2, Comes(Fs.Prog{st, ps}, late, u, x), _ => Sigma<&2, &2, Same(ps, v, t, x), _ =>
            Sigma<&2, &2, {Nat.add(m, v) == Nat.add(H.Hoist.late(late), Nat.add(n, w)) : Nat}, _ => {Nat.is_le(v, Nat.add(w, m)) == True{} : Bool}>>>>>>>>>>
    case Fs.Prog{+st, +ps} +e:
      Either<&2, &2, {Fl.State.run(Nat.add(n, w), H.Old(Fs.Prog{st, ps}), Fl.Step.next{s}) == Fl.Step.wrong{} : Fl.Step}, {Fl.State.run(Nat.add(n, w), H.Old(Fs.Prog{st, ps}), Fl.Step.next{s}) == e : Fl.Step}>

# What is to prove
# ----------------

# the numbers of the new blocks start at 2^20 (Fn.early of ../group.bend): so no home has more blocks
def Parts.are_small(ps: List<&2, Fs.Part>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Fs.Part{_, bs}, rest}:
      Bool.and(Nat.is_le(List.length(&2, Fl.Block, bs), U32.to_nat(1048576)), Parts.are_small(rest))

def Prog.is_small(p: Fs.Prog) -> Bool:
  match p:
    case Fs.Prog{_, ps}:
      Parts.are_small(ps)

def Prog.parts(p: Fs.Prog) -> List<&2, Fs.Part>:
  match p:
    case Fs.Prog{_, ps}:
      ps

# from two states at the same place
def States.follow() -> Type:
  @+p: Fs.Prog -> @ok: {Fs.Prog.is_ok(p) == True{} : Bool} -> @framed: {H.Prog.is_framed(p) == True{} : Bool} -> @small: {Prog.is_small(p) == True{} : Bool} -> @+w: Nat -> @+s: Fl.State -> @+u: Fl.State -> @same: Same(Prog.parts(p), w, s, u) ->
    @+gos: List<&2, Bool> -> Follows(p, w, List.length(&2, Bool, gos), s, Run(gos, p, Fl.Step.next{u}))

# a turn: it starts at the same state
def Turns.follow() -> Type:
  @+p: Fs.Prog -> @ok: {Fs.Prog.is_ok(p) == True{} : Bool} -> @framed: {H.Prog.is_framed(p) == True{} : Bool} -> @small: {Prog.is_small(p) == True{} : Bool} -> @+k: Maybe<&2, Fl.Val> -> @+i: List<&2, Word(8n)> ->
    @+gos: List<&2, Bool> -> Follows(p, 0n, List.length(&2, Bool, gos), Fs.Turn.start(k, i), Run(gos, p, Fl.Step.next{Fs.Turn.start(k, i)}))
