import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_all.bend as A
import ./lanes_behind_cases.bend as Cs
import ./lanes_jump_proof.bend as Jp
import ./lanes_jump_tasks.bend as Jt
import ./lanes_live.bend as Lv
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_tasks.bend as Tk

# What the program does when a lane leaves, or parks
# ==================================================
#
# The call c gives a value to the last frame that the lane watches (S.Call.enters). LEMMA last: then the lane has no entry, or this is the frame of its last entry. LEMMA gives: c is the call that gives a value x to this frame. LEMMA which: when no
# offer is open, the last entry is given, or the lane runs its call beside itself, or it is closed. LEMMA waits: when it is given, and the next call of the program is d, then the task may wait for the value of the offer (Jump.law of
# ./lanes_jump_tasks.bend).

def Es() -> Data:
  List<&2, S.Entry>

def Snoc(+as: Es(), +z: S.Entry) -> Es():
  List.append(&2, S.Entry, as, [z])

# The last entry
# --------------

# the entries es end with z, which c enters
def Ends(+es: Es(), +c: Ss.Call) -> Data:
  Hp.Ex(Es(), as => Hp.Ex(S.Entry, z => Gc.And({es == Snoc(as, z) : Es()}, S.Call.enters(c, Some{S.Entry.watch(z)}))))

def ends.con(+e: S.Entry, +rest: Es(), +c: Ss.Call, h: Ends(rest, c)) -> Ends(Con{e, rest}, c):
  match h:
    case Tuple{+as, Tuple{+z, Tuple{+q, +en}}}:
      (Con{e, as}, (z, (Equal.cong(Es(), Es(), r => Con{e, r}, rest, Snoc(as, z), q), en)))

def last.from(es: Es(), +e: S.Entry, +c: Ss.Call, h: S.Call.enters(c, N.Frames.last(S.Watched.entries(es, Nil{}), Some{S.Entry.watch(e)}))) -> Ends(Con{e, es}, c):
  match es h:
    case Nil{} h:
      (Nil{}, (e, ({==}, h)))
    case Con{+e2, +rest} h:
      ends.con(e, Con{e2, rest}, c, last.from(rest, e2, c, h))

# LEMMA
def last(own: Maybe<&2, S.Own>, b: Bool, es: Es(), +c: Ss.Call, h: S.Call.enters(c, N.Frames.last(S.Watched.own(own, b, S.Watched.entries(es, Nil{})), None{}))) -> Gc.Alt({es == Nil{} : Es()}, Ends(es, c)):
  match own b es h:
    case None{} _ Nil{} _:
      Inl{{==}}
    case Some{_} _ Nil{} _:
      Inl{{==}}
    case None{} _ Con{+e, +rest} h:
      Inr{last.from(rest, e, c, h)}
    case Some{S.Own{_, S.Offer{_, _}, _}} True{} Con{+e, +rest} h:
      Inr{last.from(rest, e, c, h)}
    case Some{S.Own{_, S.Offer{_, _}, _}} False{} Con{+e, +rest} h:
      Inr{last.from(rest, e, c, h)}

# The call
# --------

def Gives(+c: Ss.Call, +fs: S.Frames()) -> Data:
  Hp.Ex(Fl.Val, x => {c == Ss.Give.call(x, fs) : Ss.Call})

# LEMMA
def gives(c: Ss.Call, +fs: S.Frames(), h: S.Call.enters(c, Some{fs})) -> Gives(c, fs):
  match c h:
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.con{+x, +vs}, +gs} +h:
      %Equal.sym(S.Frames(), fs, Con{Fl.Frame{g, vs}, gs}, h) : Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.con{x, vs}, gs}, _)
      (x, {==})
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.lab{+a0}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.lab{a0}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.rfl{}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.rfl{}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.opq{}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.opq{}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.tup{+a0, +a1, +a2}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.tup{a0, a1, a2}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.ctor{+a0, +a1}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.ctor{a0, a1}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.nat{+a0}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.nat{a0}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.u32{+a0}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.u32{a0}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.word{+a0, +a1}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.word{a0, a1}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.odd{+a0}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.odd{a0}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.fun{+a0, +a1}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.fun{a0, a1}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.exp{+a0, +a1}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.exp{a0, a1}, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.frame{}, Fl.Val.nil{}, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.nil{}, gs}, fs), h)
    case Ss.Call.done{+x} h:
      Empty.absurd(Gives(Ss.Call.done{x}, fs), h)
    case Ss.Call.block{+g, Fl.Way.run{}, +x, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.run{}, x, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.fun{+k}, +x, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.fun{k}, x, gs}, fs), h)
    case Ss.Call.block{+g, Fl.Way.exp{}, +x, +gs} h:
      Empty.absurd(Gives(Ss.Call.block{g, Fl.Way.exp{}, x, gs}, fs), h)
    case Ss.Call.eval{+x, +gs} h:
      Empty.absurd(Gives(Ss.Call.eval{x, gs}, fs), h)
    case Ss.Call.apply{+f, +x, +y, +gs} h:
      Empty.absurd(Gives(Ss.Call.apply{f, x, y, gs}, fs), h)
    case Ss.Call.call{+f, +x, +y, +z, +gs} h:
      Empty.absurd(Gives(Ss.Call.call{f, x, y, z, gs}, fs), h)

# Which entry it is
# -----------------

def is_nil(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def nil.not(+id: Nat, +rest: List<&2, Nat>, h: {Con{id, rest} == Nil{} : List<&2, Nat>}) -> Empty:
  K.ft(Empty, Equal.sym(Bool, False{}, True{}, Equal.cong(List<&2, Nat>, Bool, r => is_nil(r), Con{id, rest}, Nil{}, h)))

def open.end(as: Es(), +z: S.Entry, h: {S.Entries.open(Snoc(as, z)) == Nil{} : List<&2, Nat>}) -> {S.Entries.open([z]) == Nil{} : List<&2, Nat>}:
  match as h:
    case Nil{} h:
      h
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +rest} h:
      open.end(rest, z, h)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest} h:
      open.end(rest, z, h)
    case Con{S.Entry.closed{_, _}, +rest} h:
      open.end(rest, z, h)
    case Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest} h:
      Empty.absurd({S.Entries.open([z]) == Nil{} : List<&2, Nat>}, nil.not(id, S.Entries.open(Snoc(rest, z)), h))

def Given(+z: S.Entry) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => {z == S.Entry{id, o, S.Phase.given{}, fs} : S.Entry})))

def Self(+z: S.Entry) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(Nc.Beside, r => Hp.Ex(S.Frames(), fs => {z == S.Entry{id, o, S.Phase.self{r}, fs} : S.Entry}))))

def Closed(+z: S.Entry) -> Data:
  Hp.Ex(Fl.Frame, f => Hp.Ex(S.Frames(), fs => {z == S.Entry.closed{f, fs} : S.Entry}))

def kind(z: S.Entry, h: {S.Entries.open([z]) == Nil{} : List<&2, Nat>}) -> Gc.Alt(Given(z), Gc.Alt(Self(z), Closed(z))):
  match z h:
    case S.Entry{+id, +o, S.Phase.given{}, +fs} _:
      Inl{(id, (o, (fs, {==})))}
    case S.Entry{+id, +o, S.Phase.self{+r}, +fs} _:
      Inr{Inl{(id, (o, (r, (fs, {==}))))}}
    case S.Entry.closed{+f, +fs} _:
      Inr{Inr{(f, (fs, {==}))}}
    case S.Entry{+id, +o, S.Phase.open{}, +fs} h:
      Empty.absurd(Gc.Alt(Given(S.Entry{id, o, S.Phase.open{}, fs}), Gc.Alt(Self(S.Entry{id, o, S.Phase.open{}, fs}), Closed(S.Entry{id, o, S.Phase.open{}, fs}))), nil.not(id, Nil{}, h))

# LEMMA
def which(+as: Es(), +z: S.Entry, h: {S.Entries.open(Snoc(as, z)) == Nil{} : List<&2, Nat>}) -> Gc.Alt(Given(z), Gc.Alt(Self(z), Closed(z))):
  kind(z, open.end(as, z, h))

# The task waits
# --------------

# what the program does next: one hop of Flow from the call c to the call d
def Hops(+bs: S.Blocks(), +c: Ss.Call, +d: Ss.Call) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Jt.Hop(bs, i, u, c, d)))

# LEMMA. a: the tasks before
def waits(+bs: S.Blocks(), +s: Fl.Step, +xs: A.Tasks(), +ys: A.Tasks(), +ss: Jt.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +as: Es(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +x: Fl.Val, +d: Ss.Call, r: Lv.Right(bs, s),
  me: Jt.Means(bs, s, S.All{A.Tasks.at(xs, S.Task{own, S.Hand.runs{l}, S.Point.call{Ss.Give.call(x, Con{S.Offer.frame(o), fs})}, Snoc(as, S.Entry{id, o, S.Phase.given{}, fs})}, ys), ss, ck}), +oc: S.Offer.comes(bs, o), +su: S.Call.suits(bs, d), h: Hops(bs, Ss.Give.call(x, Con{S.Offer.frame(o), fs}), d)) ->
  Sigma<&2, &1, Nc.Beside, r => Jt.Becomes(bs, s, xs, S.Task{own, Jt.Hand.waits(own, l), S.Point.waits{id, o, r, fs}, as}, ys, ss, ck) & N.Makes(bs, r, fs, d) &
    Hp.Ex(Nat, n => {Nc.Frame.beside(n, bs, [0n], S.Offer.frame(o), x) == Some{r} : Maybe<&2, Nc.Beside>}) & Jt.Hand.away(own, A.Tasks.at(xs, S.Task{own, Jt.Hand.waits(own, l), S.Point.waits{id, o, r, fs}, as}, ys))>:
  match h:
    case Tuple{+i, Tuple{+u, +k}}:
      Jp.jump()(bs, s, Jt.Jump.waits{own, l, x, id, o, S.Phase.given{}, fs, d, i, u, as}, xs, ys, ss, ck, r, me, (oc, (k, (su, {==}))), Unit{})
