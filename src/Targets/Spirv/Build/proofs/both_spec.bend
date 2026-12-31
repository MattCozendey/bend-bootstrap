# frames in time: two versions of a block
# =======================================
#
# A program p, and N, which has all blocks of p and more. For a block f that pushes a frame g first and can do so earlier (Hoists.of), N
# has f' too, which is f without this push. For each other block q that pushes such an f or jumps to one, N has q', which pushes g and
# then f'. Whenever a run of N comes to the block q it goes on with q or with q', each time anew; from f it never goes to f', or back.
#
# Then each run of N is where the run of p is. What differs is the stack: a frame of p is there as it is, or as f' with g below it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Shared/proofs/kit.bend as K
import ../group.bend as Gb
import ./hoist_spec.bend as H

# Versions
# --------

# the name f and the name of its other version
type Version is Data:
  Version{f: Nt.Fn, w: Nt.Fn}

def Versions() -> Data:
  List<&2, Version>

def Versions.get(v: Versions(), +f: Nt.Fn) -> Maybe<&2, Nt.Fn>:
  match v:
    case Nil{}:
      None{}
    case Con{Version{g, w}, rest}:
      Bool.pick(Maybe<&2, Nt.Fn>, Nt.Fn.is_eq(g, f), Some{w}, Versions.get(rest, f))

# the name that a push of f or a jump to f has in the other version of a block
def Name.wide(+p: Fs.Prog, +v: Versions(), +f: Nt.Fn) -> Nt.Fn:
  Bool.pick(Nt.Fn, Maybe.is_none(&2, Gb.Hoist, H.Prog.at(p, f)), f, Maybe.default(&2, Nt.Fn, Versions.get(v, f), f))

# c in the other version of a block
def Code.wide(c: Fl.Code, +p: Fs.Prog, +v: Versions()) -> Fl.Code:
  match c:
    case Fl.Code.op{o, c}:
      Fl.Code.op{o, Code.wide(c, p, v)}
    case Fl.Code.push{+f, +as, c}:
      Gb.Hoist.push(H.Prog.at(p, f), Name.wide(p, v, f), as, Code.wide(c, p, v))
    case Fl.Code.open{a, c}:
      Fl.Code.open{a, Code.wide(c, p, v)}
    case Fl.Code.split{d, a, c}:
      Fl.Code.split{d, a, Code.wide(c, p, v)}
    case Fl.Code.unpair{a, c}:
      Fl.Code.unpair{a, Code.wide(c, p, v)}
    case Fl.Code.pair{d, a, c}:
      Fl.Code.pair{d, a, Code.wide(c, p, v)}
    case Fl.Code.data{a, c}:
      Fl.Code.data{a, Code.wide(c, p, v)}
    case Fl.Code.rfl{a, c}:
      Fl.Code.rfl{a, Code.wide(c, p, v)}
    case Fl.Code.mat{a, k, h, m}:
      Fl.Code.mat{a, k, Code.wide(h, p, v), Code.wide(m, p, v)}
    case Fl.Code.norm{a, c}:
      Fl.Code.norm{a, Code.wide(c, p, v)}
    case Fl.Code.arm{a, k, n, h, o, m}:
      Fl.Code.arm{a, k, n, Code.wide(h, p, v), Code.wide(o, p, v), Code.wide(m, p, v)}
    case Fl.Code.more{a, h, m}:
      Fl.Code.more{a, Code.wide(h, p, v), Code.wide(m, p, v)}
    case Fl.Code.num{ty, a, h, m}:
      Fl.Code.num{ty, a, Code.wide(h, p, v), Code.wide(m, p, v)}
    case Fl.Code.test{r, a, b, h, m}:
      Fl.Code.test{r, a, b, Code.wide(h, p, v), Code.wide(m, p, v)}
    case Fl.Code.len{a, h, m}:
      Fl.Code.len{a, Code.wide(h, p, v), Code.wide(m, p, v)}
    case Fl.Code.at{a, n, i, h, m}:
      Fl.Code.at{a, n, i, Code.wide(h, p, v), Code.wide(m, p, v)}
    case Fl.Code.put{a, n, i, x, h, m}:
      Fl.Code.put{a, n, i, x, Code.wide(h, p, v), Code.wide(m, p, v)}
    case Fl.Code.ret{a}:
      Fl.Code.ret{a}
    case Fl.Code.eval{a}:
      Fl.Code.eval{a}
    case Fl.Code.app{d, f, x}:
      Fl.Code.app{d, f, x}
    case Fl.Code.apply{ty, f, p}:
      Fl.Code.apply{ty, f, p}
    case Fl.Code.jump{+f, +as}:
      Gb.Hoist.jump(H.Prog.at(p, f), Name.wide(p, v, f), as)
    case Fl.Code.min{a, b}:
      Fl.Code.min{a, b}
    case Fl.Code.stuck{}:
      Fl.Code.stuck{}

# the block b in its other version, which has the name w. A block that pushes its first frame early does not push it there
def Block.code(b: Fl.Block) -> Fl.Code:
  match b:
    case Fl.Block{_, _, _, c}:
      c

def Block.wide(b: Fl.Block, +w: Nt.Fn, +p: Fs.Prog, +v: Versions()) -> Fl.Block:
  match b:
    case Fl.Block{+f, +y, n, c}:
      Fl.Block{w, y, n, Code.wide(Gb.Body.hoist(y, H.Prog.at(p, f), c), p, v)}

def Two(-A: Type, -B: Type) -> Type:
  Sigma<&1, &1, A, _ => B>

def Four(-A: Type, -B: Type, -C: Type, -D: Type) -> Type:
  Two(A, Two(B, Two(C, D)))

# what the blocks bs have to be: those of p, and the other versions, under new names that no block of p and none of the runtime has
def Fits(+p: Fs.Prog, +bs: List<&2, Fl.Block>, +v: Versions()) -> Type:
  Four(@+f: Nt.Fn -> @+b: Fl.Block -> @a: {Fl.Block.find(H.Old(p), f) == Some{b} : Maybe<&2, Fl.Block>} -> {Fl.Block.find(bs, f) == Some{b} : Maybe<&2, Fl.Block>},
    @+f: Nt.Fn -> @+w: Nt.Fn -> @+b: Fl.Block -> @a: {Versions.get(v, f) == Some{w} : Maybe<&2, Nt.Fn>} -> @c: {Fl.Block.find(H.Old(p), f) == Some{b} : Maybe<&2, Fl.Block>} -> {Fl.Block.find(bs, w) == Some{Block.wide(b, w, p, v)} : Maybe<&2, Fl.Block>},
    @+f: Nt.Fn -> @+w: Nt.Fn -> @a: {Versions.get(v, f) == Some{w} : Maybe<&2, Nt.Fn>} -> K.P2({Fl.Block.find(H.Old(p), w) == None{} : Maybe<&2, Fl.Block>}, K.P2({H.Fn.is_rt(f) == False{} : Bool}, {H.Fn.is_rt(w) == False{} : Bool})),
    @+f: Nt.Fn -> @+h: Gb.Hoist -> @a: {H.Prog.at(p, f) == Some{h} : Maybe<&2, Gb.Hoist>} -> {Maybe.is_some(&2, Nt.Fn, Versions.get(v, f)) == True{} : Bool})

# States
# ------

# the values that g gets when f, whose first frame it is, has the values vs
def Under(vs: Fl.Val, as: List<&2, Fl.Atom>) -> Fl.Val:
  Maybe.default(&2, Fl.Val, Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Fl.Val.nil{})

# the frame x of p is y; or it is y with z below it
def Frame.pair(+p: Fs.Prog, +v: Versions(), x: Fl.Frame, y: Fl.Frame, z: Fl.Frame) -> Data:
  match x y z:
    case Fl.Frame{+f, +vs} Fl.Frame{+w, +us} Fl.Frame{+g, +zs}:
      Sigma<&2, &2, List<&2, Fl.Atom>, +as => K.P2({H.Prog.at(p, f) == Some{Gb.Hoist{f, g, as}} : Maybe<&2, Gb.Hoist>}, K.P2({Versions.get(v, f) == Some{w} : Maybe<&2, Nt.Fn>}, K.P2({vs == us : Fl.Val}, {Under(vs, as) == zs : Fl.Val})))>

# the stack of p, and that of N
def Stacks(+p: Fs.Prog, +v: Versions(), fs: List<&2, Fl.Frame>, gs: List<&2, Fl.Frame>) -> Data:
  match fs gs:
    case Nil{} Nil{}:
      Unit
    case Con{+x, +fr} Con{+y, Nil{}}:
      K.P2({x == y : Fl.Frame}, Stacks(p, v, fr, Nil{}))
    case Con{+x, +fr} Con{+y, Con{+z, +gr}}:
      Either<&2, &2, K.P2({x == y : Fl.Frame}, Stacks(p, v, fr, Con{z, gr})), K.P2(Frame.pair(p, v, x, y, z), Stacks(p, v, fr, gr))>
    case _ _:
      Empty

# d is c; or c is a code of a home of p, and d is c in the other version of its block
def Codes(p: Fs.Prog, +v: Versions(), +c: Fl.Code, +d: Fl.Code) -> Data:
  match p:
    case Fs.Prog{+st, +ps}:
      Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, List<&2, Fl.Block>, +bs => K.P2({H.Code.is_framed(c, h, bs) == True{} : Bool},
        Either<&2, &2, K.P2({h == Nt.Home.rt{} : Nt.Home}, {c == d : Fl.Code}), K.P2(J.Among(ps, h, bs), Either<&2, &2, {c == d : Fl.Code}, {Code.wide(c, Fs.Prog{st, ps}, v) == d : Fl.Code}>)>)>>

# the state t of N is where the state s of p is
def Moved(+p: Fs.Prog, +v: Versions(), +s: Fl.State, +t: Fl.State) -> Data:
  K.P2(Codes(p, v, H.State.code(s), H.State.code(t)), K.P2({H.State.vals(s) == H.State.vals(t) : Fl.Val}, Stacks(p, v, H.State.frames(s), H.State.frames(t))))

# Runs of N
# ---------

# the state t is at the start of the block b of p, which does not push its first frame early; u is at the start of its other version
def Other(+p: Fs.Prog, +v: Versions(), t: Fl.State, +u: Fl.State) -> Data:
  match t:
    case Fl.State{+c, +e, +fs}:
      Sigma<&2, &2, Nt.Fn, +f => Sigma<&2, &2, Fl.Block, +b => Sigma<&2, &2, Nt.Fn, +w => K.P2(K.P2({Fl.Block.find(H.Old(p), f) == Some{b} : Maybe<&2, Fl.Block>}, {Versions.get(v, f) == Some{w} : Maybe<&2, Nt.Fn>}),
        K.P2({H.Prog.at(p, f) == None{} : Maybe<&2, Gb.Hoist>}, K.P2({c == Block.code(b) : Fl.Code}, {u == Fl.State{Block.code(Block.wide(b, w, p, v)), e, fs} : Fl.State})))>>>

# n steps from t to u, with a choice after each of them
def Walks(n: Nat, +p: Fs.Prog, +bs: List<&2, Fl.Block>, +v: Versions(), +t: Fl.State, +u: Fl.State) -> Data:
  match n:
    case 0n:
      {t == u : Fl.State}
    case 1n+m:
      Sigma<&2, &2, Fl.State, +a => Sigma<&2, &2, Fl.State, +b => K.P2({Fl.State.step(bs, t) == Fl.Step.next{a} : Fl.Step}, K.P2(Either<&2, &2, {a == b : Fl.State}, Other(p, v, a, b)>, Walks(m, p, bs, v, b, u)))>>

# What is to prove
# ----------------

# LAW swap: at the start of a block, the state of p is where N is with either version
def Both.swap() -> Type:
  @+p: Fs.Prog -> @+bs: List<&2, Fl.Block> -> @+v: Versions() -> @ok: {Fs.Prog.is_ok(p) == True{} : Bool} -> @framed: {H.Prog.is_framed(p) == True{} : Bool} -> @fits: Fits(p, bs, v) -> @+s: Fl.State -> @+t: Fl.State -> @+u: Fl.State ->
    @moved: Moved(p, v, s, t) -> @other: Other(p, v, t, u) -> Moved(p, v, s, u)

# what the next step of N says of the run of p, for the results that end a turn
def Ends(+p: Fs.Prog, r: Fl.Step, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Data:
  match r:
    case Fl.Step.next{_}:
      Unit
    case +r0:
      Sigma<&2, &2, Nat, +m => {H.Goes(m, H.Old(p), k, i) == r0 : Fl.Step}>

# LAW follow: each run of N, after n steps of a turn, or after one more when it has pushed g and not yet f', is where p is after m steps. N has
# gone as many steps more as its stack has frames more. When its next step ends the turn, p ends it with the same result
def Both.follow() -> Type:
  @+p: Fs.Prog -> @+bs: List<&2, Fl.Block> -> @+v: Versions() -> @ok: {Fs.Prog.is_ok(p) == True{} : Bool} -> @framed: {H.Prog.is_framed(p) == True{} : Bool} -> @fits: Fits(p, bs, v) ->
    @+k: Maybe<&2, Fl.Val> -> @+i: List<&2, Word(8n)> -> @+n: Nat -> @+t: Fl.State -> @walks: Walks(n, p, bs, v, Fs.Turn.start(k, i), t) ->
      K.P2(Ends(p, Fl.State.step(bs, t), k, i), Sigma<&2, &2, Bool, +late => Sigma<&2, &2, Fl.State, +u => Sigma<&2, &2, Nat, +m => Sigma<&2, &2, Fl.State, +s => K.P2({Fl.State.run(H.Hoist.late(late), bs, Fl.Step.next{t}) == Fl.Step.next{u} : Fl.Step},
        K.P2({H.Goes(m, H.Old(p), k, i) == Fl.Step.next{s} : Fl.Step}, K.P2(Moved(p, v, s, u), {Nat.add(List.length(&2, Fl.Frame, H.State.frames(u)), m) == Nat.add(List.length(&2, Fl.Frame, H.State.frames(s)), Nat.add(H.Hoist.late(late), n)) : Nat})))>>>>)
