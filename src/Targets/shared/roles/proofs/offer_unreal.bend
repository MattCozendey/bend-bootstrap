# A frame with a cut whose offer no place needs
# =============================================
#
# COUNTEREXAMPLE to "a frame with a cut has an offer". The program q is well formed and never wrong. It pushes the frame F with a label as its
# value, and then it calls L, which never ends. The code of F takes the label for a pair, and only then it pushes G and calls H. So F has a cut
# (Cut.site is right), but the run beside gets stuck before the push: Place.offer is none for all k, and no place of q needs an offer. A main offers a
# call each time that it pushes a frame with a cut, so also here. For such a call Pair/role.bend has Offer.is_stuck.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../target.bend as T
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../Wasm/tuning.bend as Tune

def Home() -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, [Word.zero(8n)]}

def Fn(+u: Nat) -> Nt.Fn:
  Nt.Home.fn(Home(), u)

def F.code() -> Fl.Code:
  Fl.Code.split{False{}, Fl.Atom.loc{1n}, Fl.Code.push{Fn(2n), [Fl.Atom.loc{2n}], Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Fn(3n), Fl.Val.nil{}}}, Fl.Atom.loc{3n}}}}

def Loop() -> Fl.Code:
  Fl.Code.jump{Fn(0n), Nil{}}

def Ps() -> List<&2, Fs.Part>:
  [Fs.Part{Home(), [Fl.Block{Fn(0n), Fl.Way.run{}, 0n, Loop()}, Fl.Block{Fn(1n), Fl.Way.frame{}, 2n, F.code()}, Fl.Block{Fn(2n), Fl.Way.frame{}, 2n, Fl.Code.ret{Fl.Atom.loc{0n}}},
    Fl.Block{Fn(3n), Fl.Way.fun{False{}}, 1n, Fl.Code.ret{Fl.Atom.loc{0n}}}, Fl.Block{Fn(4n), Fl.Way.run{}, 0n, Fl.Code.push{Fn(1n), [Fl.Atom.imm{Fl.Val.lab{Nil{}}}], Loop()}}]}]

def q() -> Fs.Prog:
  Fs.Prog{[Fl.Block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, 1n, Fl.Code.jump{Fn(4n), Nil{}}}], Ps()}

def bs() -> List<&2, Fl.Block>:
  Fs.Prog.blocks(q())

def is_ok() -> {Fs.Prog.is_ok(q()) == True{} : Bool}:
  {==}

# FACT: F has a cut, and it is the only one
def has.cut() -> {Cu.Parts.cuts(Ps(), 0n, Cu.End.value{}) == [Cu.Cut{Fn(1n), 2n, 2, Fl.Block{Nt.Home.fn(Cu.Home.cuts(), 0n), Fl.Way.frame{}, 2n,
  Fl.Code.split{False{}, Fl.Atom.loc{1n}, Fl.Code.push{Fn(2n), [Fl.Atom.loc{2n}], Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}}}}}] : List<&2, Cu.Cut>}:
  {==}

# Its only place
# --------------

def P() -> Pa.Place:
  Pa.Place{Fl.Frame{Fn(1n), Fl.Val.con{Fl.Val.lab{Nil{}}, Fl.Val.nil{}}}, [0n]}

def MP() -> Data:
  Maybe<&2, Pa.Place>

def MB() -> Data:
  Maybe<&2, Nc.Beside>

def beside.none(k: Nat) -> {Nc.Frame.beside(k, bs(), [0n], Fl.Frame{Fn(1n), Fl.Val.con{Fl.Val.lab{Nil{}}, Fl.Val.nil{}}}, Fl.Val.opq{}) == None{} : MB()}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      {==}

def place.none(+k: Nat) -> {Pa.Place.beside(k, bs(), P()) == None{} : MB()}:
  +f = {Fl.Frame{Fn(1n), Fl.Val.con{Fl.Val.lab{Nil{}}, Fl.Val.nil{}}} : Fl.Frame}
  %Equal.sym(MB(), Nc.Frame.beside(k, bs(), [0n], f, Fl.Val.opq{}), None{}, beside.none(k)) : {Pa.Beside.first(_, Nc.Frame.beside(1n+k, bs(), [0n], f, Fl.Val.opq{})) == None{} : MB()}
  beside.none(1n+k)

# FACT: the offer that lemma 3 speaks of is not there
def offer.none(+k: Nat) -> {Pa.Place.offer(k, bs(), P()) == None{} : Maybe<&2, Pa.Offer>}:
  %Equal.sym(MB(), Pa.Place.beside(k, bs(), P()), None{}, place.none(k)) : {Pa.Offer.if(_, Pa.Offer.make(k, bs(), P())) == None{} : Maybe<&2, Pa.Offer>}
  {==}

def Late() -> Fl.Step:
  Fl.Step.next{Fl.State{Loop(), Fl.Val.nil{}, [Fl.Frame{Fn(1n), Fl.Val.con{Fl.Val.lab{Nil{}}, Fl.Val.nil{}}}]}}

def loops(n: Nat) -> {Fl.State.run(n, bs(), Late()) == Late() : Fl.Step}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      loops(m)

# all places of q are P
def Is.p(m: MP()) -> Data:
  match m:
    case Some{x}:
      {x == P() : Pa.Place}
    case None{}:
      Unit

def step.p(n: Nat, +i: T.Bytes()) -> Is.p(Pa.Step.fork(Fl.State.run(n, bs(), Fl.Step.next{Fs.Turn.start(None{}, i)}))):
  match n:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n:
      {==}
    case 3n:
      Unit{}
    case 4n+(+m):
      %Equal.sym(Fl.Step, Fl.State.run(m, bs(), Late()), Late(), loops(m)) : Is.p(Pa.Step.fork(_))
      Unit{}

def turn.more(n: Nat, +i: T.Bytes()) -> {Fs.Flow.turn(n, bs(), None{}, i) == Fs.Turn.more{} : Fs.Turn}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+m):
      %Equal.sym(Fl.Step, Fl.State.run(m, bs(), Late()), Late(), loops(m)) : {Fs.Step.turn(_) == Fs.Turn.more{} : Fs.Turn}
      {==}

def turn.p(turn: Nat, +fuel: Nat, +n: Nat, +i: T.Bytes(), rs: List<&2, T.Bytes()>) -> Is.p(Pa.Turn.fork(bs(), fuel, turn, n, None{}, i, rs)):
  match turn rs:
    case 0n _:
      step.p(n, i)
    case 1n+_ Nil{}:
      Unit{}
    case 1n+(+t) Con{+r, +rest}:
      %Equal.sym(Fs.Turn, Fs.Flow.turn(fuel, bs(), None{}, i), Fs.Turn.more{}, turn.more(fuel, i)) : Is.p(Pa.Turn.after(_, next => Pa.Turn.fork(bs(), fuel, t, n, Some{next}, r, rest)))
      Unit{}

def bind.none(m: MP(), +k: Nat, h: Is.p(m)) -> {Maybe.bind(&2, Pa.Place, Nc.Beside, m, p => Pa.Place.beside(k, bs(), p)) == None{} : MB()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      %Equal.sym(Pa.Place, x, P(), h) : {Pa.Place.beside(k, bs(), _) == None{} : MB()}
      place.none(k)

def path.p(x: Pa.Path, +i: T.Bytes(), +rs: List<&2, T.Bytes()>) -> Is.p(Pa.Path.fork(bs(), x, i, rs)):
  match x:
    case Pa.Path.turn{+fuel, +turn, +n}:
      turn.p(turn, fuel, n, i, rs)
    case Pa.Path.child{+path, +k, +n}:
      %Equal.sym(MB(), Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs(), path, i, rs), p => Pa.Place.beside(k, bs(), p)), None{}, bind.none(Pa.Path.fork(bs(), path, i, rs), k, path.p(path, i, rs))) : Is.p(Pa.Child.fork(bs(), n, _))
      Unit{}
    case Pa.Path.next{+path, +k}:
      %Equal.sym(MB(), Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs(), path, i, rs), p => Pa.Place.beside(k, bs(), p)), None{}, bind.none(Pa.Path.fork(bs(), path, i, rs), k, path.p(path, i, rs))) : Is.p(Pa.Next.fork(_))
      Unit{}

def no.offer(m: MP(), +k: Nat, +t: Pa.Offer, h: Is.p(m), e: {Maybe.bind(&2, Pa.Place, Pa.Offer, m, x => Pa.Place.offer(k, bs(), x)) == Some{t} : Maybe<&2, Pa.Offer>}) -> Empty:
  match m:
    case None{}:
      K.none.some(Pa.Offer, Empty, t, e)
    case Some{+x}:
      K.none.some(Pa.Offer, Empty, t, (%offer.none(k) : {_ == Some{t} : Maybe<&2, Pa.Offer>}; (%h : {Pa.Place.offer(k, bs(), _) == Some{t} : Maybe<&2, Pa.Offer>}; e)))

# FACT: no offer is real in any run of q
def unreal(+p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +o: Pa.Offer, r: Ro.Offer.is_needed(Ro.Run{q(), p, i, rs}, o)) -> Empty:
  (+path, (+k, (+t, (a, _)))) = r
  (_, (_, e)) = a
  no.offer(Pa.Path.fork(bs(), path, i, rs), k, t, path.p(path, i, rs), e)

# FACT: and no run of q is wrong
def End.is_more(e: Nt.End) -> Bool:
  match e:
    case Nt.End.more{}:
      True{}
    case _:
      False{}

def end.not(h: {Nt.End.more{} == Nt.End.wrong{} : Nt.End}) -> Empty:
  K.ft(Empty, Equal.cong(Nt.End, Bool, e => End.is_more(e), Nt.End.more{}, Nt.End.wrong{}, h))

def safe.of(rs: List<&2, T.Bytes()>, +n: Nat, h: {Fs.Flow.turns(rs, Fs.Turn.more{}, n, bs()) == Nt.End.wrong{} : Nt.End}) -> Empty:
  match rs:
    case Nil{}:
      end.not(h)
    case Con{_, _}:
      end.not(h)

def safe(+i: T.Bytes(), +rs: List<&2, T.Bytes()>) -> Fs.Safe(q(), i, rs):
  +n => h => safe.of(rs, n, (%turn.more(n, i) : {Fs.Flow.turns(rs, _, n, bs()) == Nt.End.wrong{} : Nt.End}; h))

# FACT: the module of a main offers this call: the function that pushes F has a site after Select, too
def Sites(ps: List<&2, Nt.Fun>, +ws: List<&2, Ma.Waiter>) -> List<&2, Bool>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Nt.Fun{_, +n, c}, rest}:
      Con{Ma.Site.has(c, ws, n, Nil{}), Sites(rest, ws)}

def has.site() -> {Sites(Sl.Home.funs(~Tune.limits(), Fs.Parts.blocks(Ps())), Ma.Cuts.waits(Cu.Parts.cuts(Ps(), 0n, Cu.End.value{}), Nm.Prog.names(q()))) == [False{}, False{}, False{}, False{}, True{}] : List<&2, Bool>}:
  {==}
