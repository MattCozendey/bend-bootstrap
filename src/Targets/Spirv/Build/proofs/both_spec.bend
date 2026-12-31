# frames in time: blocks as they are, and new ones beside them
# ==========================================================
#
# A program p, and Prog.hoist(p) (./hoist_spec.bend), which has more blocks (../group.bend). For a frame f that pushes a frame g first and can do so
# earlier it has a block f', which is f without this push. For each other block q that pushes such an f or jumps to one it has q', which pushes g and
# then f'. Whenever a run of it is at the start of such a q it goes on with q or with q', each time anew. It never goes from f to f', or back.
#
# Then it is where the run of p is. What differs is the stack: a frame of p is there as it is, or as f' with g below it.
#
# The number of a new block is the old one and 2^20. So a home may have at most so many blocks; and p has to be never wrong, as p is wrong where it calls a
# block that it does not have, and the other program may have one of this name.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Shared/proofs/kit.bend as K
import ../group.bend as Gb
import ./hoist_spec.bend as H

# States
# ------

# the values that g gets when f, whose first frame it is, has the values vs
def Under(vs: Fl.Val, as: List<&2, Fl.Atom>) -> Fl.Val:
  Maybe.default(&2, Fl.Val, Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Fl.Val.nil{})

# the frame x of p is y with z below it
def Frame.pair(+p: Fs.Prog, x: Fl.Frame, y: Fl.Frame, z: Fl.Frame) -> Data:
  match x y z:
    case Fl.Frame{+f, +vs} Fl.Frame{+w, +us} Fl.Frame{+g, +zs}:
      Sigma<&2, &2, List<&2, Fl.Atom>, +as => K.P2({H.Prog.at(p, f) == Some{Gb.Hoist{f, g, as}} : Maybe<&2, Gb.Hoist>}, K.P2({Gb.Fn.early(f) == w : Nt.Fn}, K.P2({vs == us : Fl.Val}, {Under(vs, as) == zs : Fl.Val})))>

# the stack of p, and that of the other program
def Stacks(+p: Fs.Prog, fs: List<&2, Fl.Frame>, gs: List<&2, Fl.Frame>) -> Data:
  match fs gs:
    case Nil{} Nil{}:
      Unit
    case Con{+x, +fr} Con{+y, Nil{}}:
      K.P2({x == y : Fl.Frame}, Stacks(p, fr, Nil{}))
    case Con{+x, +fr} Con{+y, Con{+z, +gr}}:
      Either<&2, &2, K.P2({x == y : Fl.Frame}, Stacks(p, fr, Con{z, gr})), K.P2(Frame.pair(p, x, y, z), Stacks(p, fr, gr))>
    case _ _:
      Empty

# d is the code c of the start or of the runtime; or c is in a block of a home, and d is c, or c as a new block has it
def Codes(p: Fs.Prog, +c: Fl.Code, +d: Fl.Code) -> Data:
  match p:
    case Fs.Prog{_, +ps}:
      Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, List<&2, Fl.Block>, +bs => K.P2({H.Code.is_framed(c, h, bs) == True{} : Bool},
        Either<&2, &2, K.P2({h == Nt.Home.rt{} : Nt.Home}, {c == d : Fl.Code}), K.P2(J.Among(ps, h, bs), Either<&2, &2, {c == d : Fl.Code}, {Gb.Code.hoist(c, H.Home.hoists(bs)) == d : Fl.Code}>)>)>>

# the state t of the other program is where the state s of p is
def Moved(+p: Fs.Prog, +s: Fl.State, +t: Fl.State) -> Data:
  K.P2(Codes(p, H.State.code(s), H.State.code(t)), K.P2({H.State.vals(s) == H.State.vals(t) : Fl.Val}, Stacks(p, H.State.frames(s), H.State.frames(t))))

# Runs of the other program
# -------------------------

def Block.code(b: Fl.Block) -> Fl.Code:
  match b:
    case Fl.Block{_, _, _, c}:
      c

# t is at the start of the block b of p that has a new one, and the machine may leave it for this one; u is at the start of the new one
def Other(p: Fs.Prog, t: Fl.State, +u: Fl.State) -> Data:
  match p t:
    case Fs.Prog{_, +ps} Fl.State{+c, +e, +fs}:
      Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, List<&2, Fl.Block>, +bs => Sigma<&2, &2, Nt.Fn, +f => Sigma<&2, &2, Fl.Block, +b => K.P2(K.P2(J.Among(ps, h, bs), {Fl.Block.find(bs, f) == Some{b} : Maybe<&2, Fl.Block>}),
        K.P2({Gb.Block.early(b, H.Home.hoists(bs)) == Gb.Early.block{} : Gb.Early}, K.P2({c == Block.code(b) : Fl.Code}, {u == Fl.State{Block.code(Gb.Block.hoist(b, H.Home.hoists(bs))), e, fs} : Fl.State})))>>>>

# n steps from t to u, with a choice after each of them
def Walks(n: Nat, +p: Fs.Prog, +t: Fl.State, +u: Fl.State) -> Data:
  match n:
    case 0n:
      {t == u : Fl.State}
    case 1n+m:
      Sigma<&2, &2, Fl.State, +a => Sigma<&2, &2, Fl.State, +b => K.P2({Fl.State.step(H.New(p), t) == Fl.Step.next{a} : Fl.Step}, K.P2(Either<&2, &2, {a == b : Fl.State}, Other(p, a, b)>, Walks(m, p, b, u)))>>

# What p has to be
# ----------------

# a home has at most 2^20 blocks
def Parts.are_few(ps: List<&2, Fs.Part>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Fs.Part{_, bs}, rest}:
      Bool.and(Nat.is_le(List.length(&2, Fl.Block, bs), U32.to_nat(1048576)), Parts.are_few(rest))

def Prog.is_few(p: Fs.Prog) -> Bool:
  match p:
    case Fs.Prog{_, ps}:
      Parts.are_few(ps)

# the turn of p is never wrong
def Right(+p: Fs.Prog, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Type:
  @+m: Nat -> @wrong: {H.Goes(m, H.Old(p), k, i) == Fl.Step.wrong{} : Fl.Step} -> Empty

# What is to prove
# ----------------

# LAW swap: at the start of a block, the state of p is where the other one is with either block
def Both.swap() -> Type:
  @+p: Fs.Prog -> @ok: {Fs.Prog.is_ok(p) == True{} : Bool} -> @framed: {H.Prog.is_framed(p) == True{} : Bool} -> @few: {Prog.is_few(p) == True{} : Bool} -> @+s: Fl.State -> @+t: Fl.State -> @+u: Fl.State ->
    @moved: Moved(p, s, t) -> @other: Other(p, t, u) -> Moved(p, s, u)

# what the next step of the other program says of the run of p, when it ends the turn
def Ends(+p: Fs.Prog, r: Fl.Step, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Data:
  match r:
    case Fl.Step.next{_}:
      Unit
    case +r0:
      Sigma<&2, &2, Nat, +m => {H.Goes(m, H.Old(p), k, i) == r0 : Fl.Step}>

# LAW follow: each run of the other program, after n steps of a turn, or after one more when it has pushed g and not yet f', is where p is after m
# steps. It has gone as many steps more as its stack has frames more. When its next step ends the turn, p ends it with the same result
def Both.follow() -> Type:
  @+p: Fs.Prog -> @ok: {Fs.Prog.is_ok(p) == True{} : Bool} -> @framed: {H.Prog.is_framed(p) == True{} : Bool} -> @few: {Prog.is_few(p) == True{} : Bool} ->
    @+k: Maybe<&2, Fl.Val> -> @+i: List<&2, Word(8n)> -> @right: Right(p, k, i) -> @+n: Nat -> @+t: Fl.State -> @walks: Walks(n, p, Fs.Turn.start(k, i), t) ->
      K.P2(Ends(p, Fl.State.step(H.New(p), t), k, i), Sigma<&2, &2, Bool, +late => Sigma<&2, &2, Fl.State, +u => Sigma<&2, &2, Nat, +m => Sigma<&2, &2, Fl.State, +s => K.P2({Fl.State.run(H.Hoist.late(late), H.New(p), Fl.Step.next{t}) == Fl.Step.next{u} : Fl.Step},
        K.P2({H.Goes(m, H.Old(p), k, i) == Fl.Step.next{s} : Fl.Step}, K.P2(Moved(p, s, u), {Nat.add(List.length(&2, Fl.Frame, H.State.frames(u)), m) == Nat.add(List.length(&2, Fl.Frame, H.State.frames(s)), Nat.add(H.Hoist.late(late), n)) : Nat})))>>>>)
