# The last part of a turn, whole: from the last call to the first call of the next turn
# ==================================================================================
#
# Tail.law of ./lanes_done_start.bend from named premises, and with it Done.law of ./lanes_x2_laws.bend: LAW tail, LAW whole. What is not proven here has a name that ends in .law, and a word says who gives it:
# STATE a shared text does not say it yet (../../../../../handover/gaps/ENDS.txt), OTHER it is the law of somebody else, MINE it is a lemma of this package.
#
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/low.bend as Lo
import ../../tuning.bend as Tun
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as Fo
import ./lanes_solo.bend as So
import ./lanes_x2.bend as X
import ./lanes_done_parts.bend as Dp
import ./lanes_done_near.bend as Ne
import ./lanes_done_give.bend as Gi
import ./lanes_done_begin.bend as Bg
import ./lanes_done_state.bend as Ds
import ./lanes_done_turn.bend as Du
import ./lanes_done_answer.bend as An
import ./lanes_many_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_many_stand.bend as St
import ./lanes_many_closed.bend as Cl
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_done_turned.bend as Td
import ./lanes_x2_word.bend as Xw
import ./lanes_many_look.bend as Lk
import ./lanes_many_go.bend as Go
import ../../Model/impl.bend as Sv
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Flow/spec.bend as Fs
import ./lanes_solo_goes.bend as Ge
import ./lanes_done_put.bend as Pt
import ./lanes_done_served.bend as Se
import ./lanes_done_input.bend as In
import ./lanes_done_said.bend as Sa
import ./lanes_done_next.bend as Dx
import ./lanes_done_steps.bend as Dn
import ./lane_done_way.bend as Dw
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/ins.bend as I
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_x2_laws.bend as L
import ./lanes_done_grow.bend as Gw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_many_end.bend as En
import ./lanes_many_join.bend as Jn
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as Tt
import ./lanes_jumps.bend as Ju
import ./lanes_learn_deed.bend as Ld
import ./lanes_done_road.bend as Rd
import ./lanes_many_page.bend as Pg
import ./lanes_many_step.bend as Sp
import ./lanes_done_start.bend as Ts
import ./lanes_solo_serve.bend as Ss2
import ./lanes_solo_call.bend as Ca

# Where the first lane stands
# ---------------------------

# on the way of a part, n steps before the end at the most
def Standing(+z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers) -> Type:
  Sigma<St.Seg, p => St.Stand(p, z, s, n, keep, o, xs, zc, v)>

def Calls(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu, +u: Mm.Buffers) -> Type:
  B.Came(True{}, X.Fixed.g(z), X.Fixed.x(z), s, zc, u)

# or at the first call, when the first lane has looked for forks on the last jump: the mode is another one then than on the way, and so is the word of the cap
def Called(+z: X.Fixed, +s: Fl.Step, n: Nat, +keep: Bool, +o: B.Says, +zc: S.Cpu, +v: Mm.Buffers) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+_:
      Gc.And({o == B.Says.has{} : B.Says}, S.Placed(zc)) & (@+u: Mm.Buffers -> B.Near(keep, St.Two(z), v, u) -> S.Control.is(u, 0, 0) & Calls(z, s, zc, u))

def On(+z: X.Fixed, +s: Fl.Step, +n: Nat) -> B.Later():
  keep => o => xs => zc => v => Either<Standing(z, s, n, keep, o, xs, zc, v), Called(z, s, n, keep, o, zc, v)>

# The next step of the way
# ------------------------

# a turn that is no jump where the lane may look for forks
def Plains(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, last => Hp.Ex(Mm.Buffers, m => Hp.Ex(Bool, more => Hp.Ex(Ck.Rule, q => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, m2 =>
    Gc.And(Go.At(Tr.Act.turn{}, p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2), Gc.And(Dp.Flagged(St.Two(z), zc, m), Dp.Plain(St.Two(z), zc, m)))))))))))

# the jump to the first call
def Jumps(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, last => Hp.Ex(Mm.Buffers, m => Hp.Ex(Bool, more => Hp.Ex(Ck.Rule, q => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, m2 =>
    Gc.And(Go.At(Tr.Act.turn{}, p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2), Gc.And(Dp.Flagged(St.Two(z), zc, m), Gc.And({St.Call(p) == True{} : Bool}, {N.Enters(X.Fixed.g(z), d1) == True{} : Bool})))))))))))

# STATE. Such a jump and its frame, in the words v of the way: it is no return of a collection, and the frame that it gives is the bottom one, whose flags say that it is no fork. bo, fl: the first two halves of the bottom frame
def Bottomed(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), xs => Hp.Ex(U32, bo => Hp.Ex(U32, fl => Gc.And(Gc.And(Tr.From(two, vs, d), Ju.Runs(Ks.Turn.head(), vs, v, xs, v)),
    Gc.And(Gc.And({Me.Read(v, 1, 4) == Some{bo} : Maybe<&2, U32>}, {Me.Read(v, 1, 5) == Some{fl} : Maybe<&2, U32>}),
      Gc.And({Bool.and(Ju.Jump.is_goto(Tt.D(xs, Ma.Code())), U32.is_eq(Tt.D(xs, Ma.XHi()), 1920)) == False{} : Bool},
        Gc.Alt({Ju.Jump.is_frame(Ld.High(xs)) == False{} : Bool}, Gc.And({Ld.Low(xs) == G.Bottom.bytes() : U32}, Gc.And({U32.and(fl, 1) == 0 : U32}, {Bool.and(Ju.Jump.is_goto(Tt.D(xs, Ma.Code())), U32.is_eq(bo, Tt.D(xs, Ma.XL()))) == False{} : Bool}))))))))))

def Jumped(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, last => Hp.Ex(Mm.Buffers, m => Hp.Ex(Bool, more => Hp.Ex(Ck.Rule, q => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, m2 =>
    Gc.And(Go.At(Tr.Act.turn{}, p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2), Gc.And(Gc.And(Dp.Flagged(St.Two(z), zc, m), Bottomed(St.Two(z), zc, m)), Gc.And({St.Call(p) == True{} : Bool}, {N.Enters(X.Fixed.g(z), d1) == True{} : Bool})))))))))))

def side(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +last: Bool, +m: Mm.Buffers, +more: Bool, +q: Ck.Rule, +b: Bool, +d1: S.Cpu, +m2: Mm.Buffers, +h: Go.At(Tr.Act.turn{}, p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2),
  j: Gc.And(Dp.Flagged(St.Two(z), zc, m), Gc.Alt(Dp.Plain(St.Two(z), zc, m), Gc.And({St.Call(p) == True{} : Bool}, {N.Enters(X.Fixed.g(z), d1) == True{} : Bool})))) -> Gc.Alt(Plains(p, z, s, n, keep, o, xs, zc, u), Jumps(p, z, s, n, keep, o, xs, zc, u)):
  match j:
    case Tuple{+f, Inl{+pl}}:
      Inl{(as, (last, (m, (more, (q, (b, (d1, (m2, (h, (f, pl))))))))))}
    case Tuple{+f, Inr{+ca}}:
      Inr{(as, (last, (m, (more, (q, (b, (d1, (m2, (h, (f, ca))))))))))}

def sides(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, g: Go.Turns(p, z, s, n, keep, o, xs, zc, u)) -> Gc.Alt(Plains(p, z, s, n, keep, o, xs, zc, u), Jumps(p, z, s, n, keep, o, xs, zc, u)):
  (+as, (+last, (+m, (+more, (+q, (+b, (+d1, (+m2, (+he, (((+st, (+sy, (+wa, ((+lk, +ju), +bo)))), +op), (+ce, +le))))))))))) = g
  side(p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2, (he, (((st, (sy, (wa, ((lk, ju), bo)))), op), (ce, le))), ju)

# The premises
# ------------

# OTHER (the same as for the module of one, agent tail), and MINE for the module of many: the way is at the first call, and so is the lane
def Comes.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+n: Nat -> @+keep: Bool -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+u: Mm.Buffers -> X.Fixed.fine(z) -> Jn.Arrival(z, s, n, keep, xs, zc, u) -> Calls(z, s, zc, u)

# MINE: what the start of a dispatch leaves in this module is what it leaves in the other one
def Near.law() -> Type:
  @+z: X.Fixed -> @+keep: Bool -> @+v: Mm.Buffers -> @+u: Mm.Buffers -> X.Fixed.fine(z) -> B.Near(keep, St.Two(z), v, u) -> So.Near(keep, St.Two(z), v, u)

# STATE: to be a clause of Jumps in ./lanes_done_parts.bend
def Bottom.law() -> Type:
  @+p: St.Seg -> @+z: X.Fixed -> @+s: Fl.Step -> @+n: Nat -> @+keep: Bool -> @+o: B.Says -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+u: Mm.Buffers -> Jumps(p, z, s, n, keep, o, xs, zc, u) -> Jumped(p, z, s, n, keep, o, xs, zc, u)

# the program has its registers when it has its input
def There(o: B.Says, +u: Mm.Buffers) -> Data:
  match o:
    case B.Says.has{}:
      B.Regs.there(u)
    case _:
      Unit

# STATE: to be a clause of Counted in ./lanes_done_parts.bend, for the last part
def There.law() -> Type:
  @+p: St.Seg -> @+z: X.Fixed -> @+s: Fl.Step -> @+n: Nat -> @+keep: Bool -> @+o: B.Says -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+u: Mm.Buffers -> Lk.Go(p, z, s, n, True{}, keep, o, xs, zc, u) -> There(o, u)

# a lane that is to look for forks has nothing ready, and it watches nothing: what the end of the look writes is there already
def Unlooked(+more: B.Vars()) -> Data:
  Gc.Alt(B.Own.is(more, G.Late.var(), 0), Gc.And(B.Own.is(more, G.Ready(), 0), Gc.And(B.Own.is(more, G.Phase(), 0), B.Own.is(more, G.Watch(), 4294967295))))

# STATE: to be a clause of Looks in ./lanes_boots.bend
def Late.law() -> Type:
  @+two: Nat -> @+m: U32 -> @+more: B.Vars() -> B.Idle(two, m, more) -> Unlooked(more)

# what the lane has in the variables before a turn
def Ready(+z: X.Fixed, +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +m: U32, +vs: B.Vars(), +more: B.Vars()) -> Data:
  Gc.And(Gc.And(S.Control.is(u, 0, 0), B.Calm.mode(m)), Gc.And(Gc.And(B.Runs(vs, St.Two(z), zc, i), B.Idle(St.Two(z), m, more)), Gc.And(S.Link.is(u, St.Two(z), G.At.asks(), 0), S.Link.is(u, St.Two(z), G.At.ground(), 0))))

def Turned(+z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +u: Mm.Buffers, +i: U32, +m: U32, +vs: B.Vars(), +more: B.Vars()) -> Type:
  B.Turned(On(z, s, k), St.Two(z), m, o, xs, i, vs, more, u)

def Looked(+z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +m: U32, +vs: B.Vars(), +more: B.Vars()) -> Type:
  Gc.And(S.Yes(U32.is_lt(0, i)), B.Looks(m, more)) & B.Looked(On(z, s, k), St.Two(z), o, xs, zc, i, vs, more, u)

# MINE, one step: the turn of the many-lane module at a plain turn of the way
def Plain.law() -> Type:
  @+p: St.Seg -> @+z: X.Fixed -> @+s: Fl.Step -> @+k: Nat -> @+keep: Bool -> @+o: B.Says -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+u: Mm.Buffers -> @+i: U32 -> @+m: U32 -> @+vs: B.Vars() -> @+more: B.Vars() ->
    X.Fixed.fine(z) -> There(o, u) -> Plains(p, z, s, 1n+k, keep, o, xs, zc, u) -> Ready(z, zc, u, i, m, vs, more) -> Turned(z, s, k, o, xs, u, i, m, vs, more)

# MINE, one step: the jump to the first call. In the mode new the lane may look for forks there
def Jump.law() -> Type:
  @+p: St.Seg -> @+z: X.Fixed -> @+s: Fl.Step -> @+k: Nat -> @+keep: Bool -> @+o: B.Says -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+u: Mm.Buffers -> @+i: U32 -> @+m: U32 -> @+vs: B.Vars() -> @+more: B.Vars() ->
    X.Fixed.fine(z) -> Gc.And(There(o, u), Unlooked(more)) -> Jumped(p, z, s, 1n+k, keep, o, xs, zc, u) -> Ready(z, zc, u, i, m, vs, more) -> Either<Turned(z, s, k, o, xs, u, i, m, vs, more), Looked(z, s, k, o, xs, zc, u, i, m, vs, more)>

# MINE, one step: the turn in bulk, which writes many words of the memory at once
def Mark.law() -> Type:
  @+p: St.Seg -> @+z: X.Fixed -> @+s: Fl.Step -> @+k: Nat -> @+keep: Bool -> @+o: B.Says -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+u: Mm.Buffers -> @+i: U32 -> @+m: U32 -> @+vs: B.Vars() -> @+more: B.Vars() ->
    X.Fixed.fine(z) -> There(o, u) -> Go.Bulks(p, z, s, 1n+k, keep, o, xs, zc, u) -> Ready(z, zc, u, i, m, vs, more) -> Turned(z, s, k, o, xs, u, i, m, vs, more)

# the first lane, as the last dispatch of the turn left it. The two sides are those of Root.now of ./lanes_boots.bend, with the place in place of the road
def Left(+z: X.Fixed, +n: Nat, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers) -> Type:
  Either<(Gc.And(B.Short.is(St.Two(z), v, False{}), Hp.Ex(U32, q => Gc.And(S.Control.is(v, 0, q), Gc.And(B.Kept(Bool.not(U32.is_eq(q, 0)), v), B.Asks.open(St.Two(z), v, q))))) & On(z, s, n)(Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0)))(o)(xs)(zc)(v)),
    (Gc.And(B.Own.asks(St.Two(z), v), S.Link.is(v, St.Two(z), G.At.asks(), 0)) & On(z, s, n)(False{})(o)(xs)(zc)(B.Served(v)))>

def Begun(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +bs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, u => Sigma<S.Cpu, c => Gc.And(Gc.And(S.View.of(bs, 0n, St.Two(z), u), S.Cpu.saved(c, u)), Gc.And(S.Link.is(u, St.Two(z), 20, 0), B.Count.zero(u))) &
    Left(z, X.Done.steps(X.Fixed.size(z), s, v, xs), B.Start.next(Fs.Val.turn(v), xs, s), B.Says.gives{Fs.Val.turn(v)}, xs, c, u)>>

# STATE. The first lane is behind the start of its last call: it does not come back to it from a checkpoint, and it does not collect for it
def Went(+t: N.Turn, +v: Fl.Val, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Bool, last => N.Works.now.far(Some{N.Far.on{j, last}}, t, Ts.Over(v), bs)))

# STATE. A free driver has given all that the lane asked for since that call: there is such a way to the place where it is now
def Gave(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +bs: Mm.Buffers) -> Data:
  Gc.Alt({Dp.Free(z) == False{} : Bool}, Hp.Ex(Dp.Words(), mm => Hp.Ex(S.Space, x => Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, v0 => Hp.Ex(Tr.Acts(), as => Hp.Ex(S.Cpu, zc => Hp.Ex(Mm.Buffers, w => Hp.Ex(Bool, last => Hp.Ex(Mm.Buffers, u =>
    Gc.And(Gc.And(Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v0), Ca.At(X.Fixed.g(z), X.Fixed.x(z), s, Ss.Call.done{v}, mm, x, d, v0)), Gc.And(Gc.And(Wa.Made(as, St.Part(St.Seg.said{v}, z), False{}, last, d, v0, zc, w), Wy.Single(as)),
      Gc.And(Gc.And(S.View.of(bs, 0n, St.Two(z), u), S.Cpu.saved(zc, u)), Gc.And(N.Status.now(0n, St.Two(z), w, u), Gc.And(N.Unread(last, w, u), N.Scan.same(w, u, St.Two(z)))))))))))))))))

# STATE: to be two clauses of L.Last
def State.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+v: Fl.Val -> @+xs: X.Bs() -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+bs: Mm.Buffers ->
    L.Turn.at(z, s, xs) -> L.Last(z, X.Turn.of(z, s, r, e, w), v, bs) -> Gc.And(Went(X.Turn.of(z, s, r, e, w), v, bs), Gave(z, s, v, bs))

# MINE: the place of the first lane on the way of the part `said`
def Starts.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+v: Fl.Val -> @+xs: X.Bs() -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+bs: Mm.Buffers ->
    L.Turn.at(z, s, xs) -> N.Means(X.Turn.of(z, s, r, e, w), Ts.Over(v)) -> L.Last(z, X.Turn.of(z, s, r, e, w), v, bs) -> Gc.And(Went(X.Turn.of(z, s, r, e, w), v, bs), Gave(z, s, v, bs)) -> Begun(z, s, v, xs, bs)

# The premises of one step. A law is a function, and is used once
def Steps() -> Type:
  (St.Laws() & St.Laws()) & (Near.law() & (Comes.law() & ((Bottom.law() & (There.law() & Late.law())) & (Plain.law() & (Jump.law() & Mark.law())))))

def Copies(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Steps() & Copies(p)

# One step
# --------

def T(+z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> (B.Says -> Type):
  o => B.Road.turn(On(z, s, k), St.Two(z), o, xs, zc, u)

def Pages(+z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> (B.Says -> Type):
  o => B.Road.pages(On(z, s, k), X.Fixed.driver(z), o, xs, zc, u)

def idle.of(+z: X.Fixed, +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +m: U32, +vs: B.Vars(), +more: B.Vars(), h: Ready(z, zc, u, i, m, vs, more)) -> B.Idle(St.Two(z), m, more):
  (_, ((_, id), _)) = h
  id

def turn.side(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +m: U32, +vs: B.Vars(), +more: B.Vars(), +fi: X.Fixed.fine(z), +rd: Ready(z, zc, u, i, m, vs, more), +th: There(o, u), bt: Bottom.law(), la: Late.law(), pl: Plain.law(), ju: Jump.law(), h: Gc.Alt(Plains(p, z, s, 1n+k, keep, o, xs, zc, u), Jumps(p, z, s, 1n+k, keep, o, xs, zc, u))) ->
  Either<Turned(z, s, k, o, xs, u, i, m, vs, more), Looked(z, s, k, o, xs, zc, u, i, m, vs, more)>:
  match h:
    case Inl{+a}:
      Inl{pl(p)(z)(s)(k)(keep)(o)(xs)(zc)(u)(i)(m)(vs)(more)(fi)(th)(a)(rd)}
    case Inr{+b}:
      ju(p)(z)(s)(k)(keep)(o)(xs)(zc)(u)(i)(m)(vs)(more)(fi)((th, la(St.Two(z))(m)(more)(idle.of(z, zc, u, i, m, vs, more, rd))))(bt(p)(z)(s)(1n+k)(keep)(o)(xs)(zc)(u)(b))(rd)

def turn.at(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +m: U32, +vs: B.Vars(), +more: B.Vars(), +fi: X.Fixed.fine(z), +rd: Ready(z, zc, u, i, m, vs, more), +th: There(o, u), bt: Bottom.law(), la: Late.law(), pl: Plain.law(), ju: Jump.law(), ma: Mark.law(),
  h: Gc.Alt(Go.Turns(p, z, s, 1n+k, keep, o, xs, zc, u), Go.Bulks(p, z, s, 1n+k, keep, o, xs, zc, u))) -> Either<Turned(z, s, k, o, xs, u, i, m, vs, more), Looked(z, s, k, o, xs, zc, u, i, m, vs, more)>:
  match h:
    case Inl{+a}:
      turn.side(p, z, s, k, keep, o, xs, zc, u, i, m, vs, more, fi, rd, th, bt, la, pl, ju, sides(p, z, s, 1n+k, keep, o, xs, zc, u, a))
    case Inr{+b}:
      Inl{ma(p)(z)(s)(k)(keep)(o)(xs)(zc)(u)(i)(m)(vs)(more)(fi)(th)(b)(rd)}

def turn(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +fi: X.Fixed.fine(z), bt: Bottom.law(), th: There.law(), la: Late.law(), pl: Plain.law(), ju: Jump.law(), ma: Mark.law()) -> Sp.Turns(T(z, s, k, xs, zc, u), p, z, s, k, keep, o, xs, zc, u):
  +g => +e => +i => +m => +vs => +more => +cm => +rn => +id => +aa => turn.at(p, z, s, k, keep, o, xs, zc, u, i, m, vs, more, fi, ((e, cm), ((rn, id), aa)), th(p)(z)(s)(1n+k)(keep)(o)(xs)(zc)(u)(g), bt, la, pl, ju, ma, Go.split(p, z, s, 1n+k, keep, o, xs, zc, u, e, g))

def page.of(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>, h: Pg.Pages(p, z, s, k, o, xs, zc, u, x)) ->
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(u, a)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, B.Driver.most(X.Fixed.driver(z))) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & On(z, s, k)(True{})(o)(xs)(zc)(B.Served(w))>>>:
  (+a, (+n, (+w, (((_, +a0), ((+q, +pa), +ak)), ((+e, +cz), +sd))))) = h
  (a, (n, (w, ((((a0, Ss2.whole(u, a, q, pa)), ak), (e, cz)), Inl{(p, sd)}))))

def page(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +nr: So.Near(keep, St.Two(z), v, u)) -> Sp.Pages(Pages(z, s, k, xs, zc, u), p, z, s, k, keep, o, xs, zc, u):
  +g => +e => +x => +gv => page.of(p, z, s, k, o, xs, zc, u, x, Pg.pages(p, z, s, k, keep, o, xs, zc, v, u, x, fi, gv, e, nr, g))

# The same cases, as ./lanes_boots.bend has them
# ----------------------------------------------

def EnAt(-P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  En.At(P, Calls(z, s, zc, u), o2 => B.Road.turn(P, St.Two(z), o2, xs, zc, u), o2 => B.Road.pages(P, X.Fixed.driver(z), o2, xs, zc, u), z, s, xs, zc, u, q, o)

def At(-P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  B.Road.at(P, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, xs, zc, u, q, o)

def by.zero(o: B.Says, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: EnAt(P, z, s, xs, zc, u, 0n, o)) -> At(P, z, s, xs, zc, u, 0n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.one(o: B.Says, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: EnAt(P, z, s, xs, zc, u, 1n, o)) -> At(P, z, s, xs, zc, u, 1n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.two(o: B.Says, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: EnAt(P, z, s, xs, zc, u, 2n, o)) -> At(P, z, s, xs, zc, u, 2n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} y:
      y
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y

def by.three(o: B.Says, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: EnAt(P, z, s, xs, zc, u, 3n, o)) -> At(P, z, s, xs, zc, u, 3n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} y:
      y
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y

def by.four(o: B.Says, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: EnAt(P, z, s, xs, zc, u, 4n, o)) -> At(P, z, s, xs, zc, u, 4n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.five(o: B.Says, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: EnAt(P, z, s, xs, zc, u, 5n, o)) -> At(P, z, s, xs, zc, u, 5n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.six(o: B.Says, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: EnAt(P, z, s, xs, zc, u, 6n, o)) -> At(P, z, s, xs, zc, u, 6n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} y:
      y
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y

def by(q: Nat, +o: B.Says, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: EnAt(P, z, s, xs, zc, u, q, o)) -> At(P, z, s, xs, zc, u, q, o):
  match q h:
    case 0n x:
      by.zero(o, P, z, s, xs, zc, u, x)
    case 1n x:
      by.one(o, P, z, s, xs, zc, u, x)
    case 2n x:
      by.two(o, P, z, s, xs, zc, u, x)
    case 3n x:
      by.three(o, P, z, s, xs, zc, u, x)
    case 4n x:
      by.four(o, P, z, s, xs, zc, u, x)
    case 5n x:
      by.five(o, P, z, s, xs, zc, u, x)
    case 6n x:
      by.six(o, P, z, s, xs, zc, u, x)
    case 7n++r x:
      x

# the lane is on the way
def stands(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +h: St.Stand(p, z, s, 1n+k, keep, o, xs, zc, v), +nr: So.Near(keep, St.Two(z), v, u), l1: St.Laws(), l2: St.Laws(), co: Comes.law(), bt: Bottom.law(), th: There.law(), la: Late.law(), pl: Plain.law(), ju: Jump.law(), ma: Mark.law()) ->
  At(On(z, s, k), z, s, xs, zc, u, B.Status(u), o):
  by(B.Status(u), o, On(z, s, k), z, s, xs, zc, u, Sp.step(p, On(z, s, k), Calls(z, s, zc, u), T(z, s, k, xs, zc, u), Pages(z, s, k, xs, zc, u), z, s, k, keep, o, xs, zc, v, u, fi, h, nr, l1, l2,
    +p2 => +keep2 => +o2 => +xs2 => +y => +w => +h2 => Inl{(p2, h2)}, co(z)(s)(1n+k)(keep)(xs)(zc)(u)(fi), turn(p, z, s, k, keep, o, xs, zc, u, fi, bt, th, la, pl, ju, ma), page(p, z, s, k, keep, o, xs, zc, v, u, fi, nr)))

def stands.by(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +h: St.Stand(p, z, s, 1n+k, keep, o, xs, zc, v), +nr: B.Near(keep, St.Two(z), v, u), c: Steps()) -> At(On(z, s, k), z, s, xs, zc, u, B.Status(u), o):
  ((l1, l2), (ne, (co, ((bt, (th, la)), (pl, (ju, ma)))))) = c
  stands(p, z, s, k, keep, o, xs, zc, v, u, fi, h, ne(z)(keep)(v)(u)(fi)(nr), l1, l2, co, bt, th, la, pl, ju, ma)

# the lane is at the call
def at.call(+z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +eo: {o == B.Says.has{} : B.Says}, h: S.Control.is(u, 0, 0) & Calls(z, s, zc, u)) -> At(On(z, s, k), z, s, xs, zc, u, B.Status(u), o):
  (+e, c) = h
  %Equal.sym(B.Says, o, B.Says.has{}, eo) : At(On(z, s, k), z, s, xs, zc, u, B.Status(u), _)
  %Equal.sym(Nat, B.Status(u), 0n, Ge.status(u, 0, e)) : At(On(z, s, k), z, s, xs, zc, u, _, B.Says.has{})
  Inl{c}

# No step is left: that is never so on a way
# ------------------------------------------

def rest.one(p: St.Seg, +x: Ss.Fix, +xs: X.Bs()) -> Gc.Le(1n, St.Rest(p, x, xs)):
  match p:
    case St.Seg.said{_}:
      K.le.of_zero(Nat.double(Nat.add(Dn.Asks.turns(x), Nat.double(Dn.Takes.turns(x, Dn.First(xs))))))
    case St.Seg.asks{_}:
      K.le.of_zero(Nat.double(Nat.double(Dn.Takes.turns(x, Dn.First(xs)))))
    case St.Seg.takes{_, +i}:
      K.le.of_zero(Nat.double(Dn.Takes.turns(x, Dp.Len(i))))
    case St.Seg.first{_, _}:
      {==}

def none(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, h: St.Stand(p, z, s, 0n, keep, o, xs, zc, v)) -> Empty:
  (+as, (+last, (+m, ((_, (+r, (_, +f))), _)))) = h
  +c = St.Rest(p, X.Fixed.x(z), xs)
  +d = Nat.add(Nat.double(r), c)
  K.ff(Empty, K.le.trans(1n, c, 0n, rest.one(p, X.Fixed.x(z), xs), K.le.trans(c, d, 0n, K.le.right(Nat.double(r), c), K.le.trans(d, Nat.add(St.Pend(keep, last), d), 0n, K.le.right(St.Pend(keep, last), d), f))))

def placed(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, h: St.Stand(p, z, s, n, keep, o, xs, zc, v)) -> S.Placed(zc):
  (+as, (+last, (+m, ((+c, _), _)))) = h
  Go.came.placed(p, z, s, o, xs, as, last, zc, m, c)

def over(+z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, h: On(z, s, 0n)(keep)(o)(xs)(zc)(v)) -> Empty:
  match h:
    case Inl{Tuple{+p, +st}}:
      none(p, z, s, keep, o, xs, zc, v, st)
    case Inr{no}:
      no

# The road
# --------

def Goes(+z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers) -> Type:
  Rd.Ahead(On(z, s, k), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, zc, v)

def goes(+z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +fi: X.Fixed.fine(z), c: Steps(), h: On(z, s, 1n+k)(keep)(o)(xs)(zc)(v)) -> Goes(z, s, k, keep, o, xs, zc, v):
  match h:
    case Inl{Tuple{+p, +st}}:
      (placed(p, z, s, 1n+k, keep, o, xs, zc, v, st), +u => +nr => stands.by(p, z, s, k, keep, o, xs, zc, v, u, fi, st, nr, c))
    case Inr{Tuple{Tuple{+eo, +pl}, go}}:
      (pl, +u => +nr => at.call(z, s, k, o, xs, zc, u, eo, go(u)(nr)))

def kept(k: Nat, +z: X.Fixed, +s: Fl.Step, +fi: X.Fixed.fine(z), cs: Copies(k)) -> Rd.Kept(On(z, s), k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s):
  match k cs:
    case 0n _:
      +keep => +o => +xs => +zc => +v => h => over(z, s, keep, o, xs, zc, v, h)
    case 1n++p Tuple{c, rest}:
      (+keep => +o => +xs => +zc => +v => h => goes(z, s, p, keep, o, xs, zc, v, fi, c, h), kept(p, z, s, fi, rest))

# LEMMA. The place is a road
def road(+k: Nat, +z: X.Fixed, +s: Fl.Step, +fi: X.Fixed.fine(z), cs: Copies(k)) -> Rd.Carry(On(z, s, k), Rd.Roads(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s)):
  Rd.road(On(z, s), k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, kept(k, z, s, fi, cs))

# The law
# -------

def rooted(+k: Nat, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +fi: X.Fixed.fine(z), cs: Copies(k), h: Left(z, k, s, o, xs, zc, v)) -> B.Root.now(False{}, k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, o, xs, zc, v):
  match h:
    case Inl{Tuple{+a, on}}:
      Inl{(a, road(k, z, s, fi, cs)(Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0)))(o)(xs)(zc)(v)(on))}
    case Inr{Tuple{+a, on}}:
      Inr{(a, road(k, z, s, fi, cs)(False{})(o)(xs)(zc)(B.Served(v))(on))}

def ends(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +bs: Mm.Buffers, +fi: X.Fixed.fine(z), cs: Copies(X.Done.steps(X.Fixed.size(z), s, v, xs)), h: Begun(z, s, v, xs, bs)) -> Ts.Tail.ends(z, s, v, xs, bs):
  (+u, (+c, (+a, l))) = h
  (u, (c, (a, rooted(X.Done.steps(X.Fixed.size(z), s, v, xs), z, B.Start.next(Fs.Val.turn(v), xs, s), B.Says.gives{Fs.Val.turn(v)}, xs, c, u, fi, cs, l))))

def fine.of(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), h: L.Turn.at(z, s, xs)) -> X.Fixed.fine(z):
  (f, _) = h
  f

# LAW. Tail.law from the premises
def tail(cs: @+k: Nat -> Copies(k), sa: State.law(), be: Starts.law()) -> Ts.Tail.law():
  +z => +s => +v => +xs => +r => +e => +w => +bs => +at => me => +la => ends(z, s, v, xs, bs, fine.of(z, s, xs, at), cs(X.Done.steps(X.Fixed.size(z), s, v, xs)), be(z)(s)(v)(xs)(r)(e)(w)(bs)(at)(me)(la)(sa(z)(s)(v)(xs)(r)(e)(w)(bs)(at)(la)))

# LAW. Done.law from the premises
def whole(cs: @+k: Nat -> Copies(k), sa: State.law(), be: Starts.law()) -> L.Done.law():
  Ts.done(tail(cs, sa, be))
