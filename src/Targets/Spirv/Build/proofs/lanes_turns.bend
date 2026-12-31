import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_block.bend as Bl
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_program.bend as Pr
import ./lanes_quits.bend as Qt
import ../../Link/proofs/state.bend as St
import ../../../../Shared/proofs/nums.bend as Nu

# The way of a lane to its next call
# ==================================
#
# This is the text of Turns.law on which a lane is built, in place of the one in ./lanes_block.bend and of Quits.law in ./lanes_quits.bend. What those did not say:
# - the walk goes by a schedule: what the machine does at each step, and what the host puts. A lane has made some steps since its call, and the law speaks of the way that goes on from there, not of some way with other answers;
# - the answers oks of the engine in Native come from the schedule, and are the same for all calls d that the run comes to;
# - the buffer 3 has the program;
# - the engine e has as many pages as the program of the first lane counts. With more in e, Native makes a cell where the machine asks the host, who may refuse. What is asked here of c is there at d again.

# a step of a lane: a turn, a turn with a mark, or what the host leaves after the end of a dispatch
type Act is Data:
  Act.turn{}
  Act.bulk{}
  Act.host{w: Mm.Buffers}

def Acts() -> Data:
  List<&2, Act>

# as N.Walk.go, with the acts as
def Way.go(as: Acts(), +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match as:
    case Nil{}:
      Gc.And({hs == Nil{} : N.Halfs()}, Gc.And({w == v : Mm.Buffers}, S.Vars.cpu(vs, d)))
    case Con{Act.turn{}, rest}:
      Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(N.Turned(vs, v, ws, u), Gc.And({hs == List.append(&2, N.Half, N.Turn.half(ws, u), gs) : N.Halfs()}, Way.go(rest, two, ws, u, d, w, gs))))))
    case Con{Act.bulk{}, rest}:
      Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, u => Gc.And(N.Bulk(two, vs, v, ws, u), Way.go(rest, two, ws, u, d, w, hs))))
    case Con{Act.host{+u}, rest}:
      Gc.And(N.Break.puts(v, u, two), Way.go(rest, two, vs, u, d, w, hs))

def Way(+as: Acts(), +two: Nat, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Way.go(as, two, S.Cpu.vars(c, Gr.U(two)), v, d, w, hs)

# LEMMA walks: a way is a walk of the state. LEMMA acts: and each walk of the state has its acts
def walks.go(as: Acts(), +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Way.go(as, two, vs, v, d, w, hs)) -> N.Walk.go(List.length(&2, Act, as), two, vs, v, d, w, hs):
  match as h:
    case Nil{} h0:
      h0
    case Con{Act.turn{}, +rest} Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{t, Tuple{e, r}}}}}:
      Inl{(ws, (u, (gs, (t, (e, walks.go(rest, two, ws, u, d, w, gs, r))))))}
    case Con{Act.bulk{}, +rest} Tuple{+ws, Tuple{+u, Tuple{t, r}}}:
      Inr{Inl{(ws, (u, (t, walks.go(rest, two, ws, u, d, w, hs, r))))}}
    case Con{Act.host{+u}, +rest} Tuple{t, r}:
      Inr{Inr{(u, (t, walks.go(rest, two, vs, u, d, w, hs, r)))}}

def Has.acts(+j: Nat, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Hp.Ex(Acts(), as => Gc.And({List.length(&2, Act, as) == j : Nat}, Way.go(as, two, vs, v, d, w, hs)))

def acts.con(+a: Act, +j: Nat, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +hs: N.Halfs(), r: Has.acts(j, two, ws, u, d, w, gs), f: @+as: Acts() -> Way.go(as, two, ws, u, d, w, gs) -> Way.go(Con{a, as}, two, vs, v, d, w, hs)) ->
  Has.acts(1n+j, two, vs, v, d, w, hs):
  (+as, (e, h)) = r
  (Con{a, as}, (Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Act, as), j, e), f(as)(h)))

def acts.go(j: Nat, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Walk.go(j, two, vs, v, d, w, hs)) -> Has.acts(j, two, vs, v, d, w, hs):
  match j h:
    case 0n h0:
      (Nil{}, ({==}, h0))
    case 1n++k Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{+t, Tuple{+e, r}}}}}}:
      acts.con(Act.turn{}, k, two, vs, v, ws, u, d, w, gs, hs, acts.go(k, two, ws, u, d, w, gs, r), +as => x => (ws, (u, (gs, (t, (e, x))))))
    case 1n++k Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{+t, r}}}}}:
      acts.con(Act.bulk{}, k, two, vs, v, ws, u, d, w, hs, hs, acts.go(k, two, ws, u, d, w, hs, r), +as => x => (ws, (u, (t, x))))
    case 1n++k Inr{Inr{Tuple{+u, Tuple{+t, r}}}}:
      acts.con(Act.host{u}, k, two, vs, v, vs, u, d, w, hs, hs, acts.go(k, two, vs, u, d, w, hs, r), +as => x => (t, x))

# one schedule goes on where the other one ends
def Along(+as: Acts(), +bs: Acts()) -> Data:
  Hp.Ex(Acts(), r => Gc.Alt({as == List.append(&2, Act, bs, r) : Acts()}, {bs == List.append(&2, Act, as, r) : Acts()}))

# The premises
# ------------

# the engine e of Native fits to the slice v: its pages are those that the program counts (the word 32 of control; what the host gave is in the word 34, and may be more), and it stops where the host does, at the most pages
# of all. A lane other than the first one has only its piece (Far.eng of ./lanes_block.bend), and there Lane.tight says it
def Engine.is(l: Nat, +v: Mm.Buffers, +e: Hp.Eng) -> Data:
  match l:
    case 0n:
      Gc.And(St.Counts(True{}, v, 1, Nu.n16(), Hp.Eng.pages(e)), {Hp.Eng.max(e) == N.Pages.most() : Nat})
    case 1n+_:
      Unit

def Eng.with(e: Hp.Eng, +oks: List<&2, Bool>) -> Hp.Eng:
  match e:
    case Hp.Eng{p, m, _}:
      Hp.Eng{p, m, oks}

def Prog.has(g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{+bs, +n, +y, +top, +two, +ms}:
      Pr.Loaded(x, bs, n, y, top, two, ms, v)

# The lane l stands at the call c, in the function o with the words ws: the first word of its code comes next, on the machine z with the slice v. e: the engine of Native, but for its answers
def Stands(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, Gc.And(N.Prog.calls(g, l, c, w, z, v, cs, s), Gc.And(Bl.Where.is(l, N.Prog.layout(g), cs, s, p), Gc.And(Bl.Lane.tight(x, p, Bl.Space.here(s, S.Cells.mem(cs), e), zs),
    Gc.And(Bl.Lane.all(p, Bl.Space.here(s, S.Cells.mem(cs), e), Ss.Call.trees(c), ws), Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(o, c) == True{} : Bool}), Gc.And(Prog.has(g, x, v), Engine.is(l, v, e)))))))))

# The law
# -------

# along the schedule as, or a longer one, the machine comes to the call d in the memory of k, in one step or more
def Arrives(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Acts(), +d: Ss.Call, +k: Ss.Here) -> Data:
  Hp.Ex(Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(S.Space, s2 => Hp.Ex(Nt.Wd, w2 => Hp.Ex(N.Halfs(), hs => Gc.And(Along(as, bs), Gc.And(Gc.Le(1n, List.length(&2, Act, bs)), Gc.And(Way(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Gc.And(N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), Gc.And({k == Bl.Space.here(s2, m, Bl.Here.eng(k)) : Ss.Here}, Gc.And(Prog.has(g, x, u), Engine.is(l, u, Bl.Here.eng(k))))), Gc.And(Bl.Forks.at(hs, N.Prog.nums(g), d, m, w2, 0n), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))))))))))))

# or it comes to the end r of the run. No step at all when the code of c is only this return
def Ends(+g: N.Prog, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Acts(), +r: Nt.Res) -> Data:
  Hp.Ex(Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(N.Halfs(), hs => Gc.And(Along(as, bs), Gc.And(Way(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Qt.Quits(N.Prog.nums(g), N.Prog.two(g), z2, u, r), Gc.And(Qt.Memory.is(g, m, u), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)))))))))))

def Comes.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Acts(), +oks: List<&2, Bool>) -> Type:
  @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Arrives(g, x, l, z, v, cs, as, d, k)

def Ends.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Acts(), +oks: List<&2, Bool>) -> Type:
  @+r: Nt.Res -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Qt.Is.end(r, l) -> Qt.End.arrays(l, S.Cells.mem(cs), r) -> Ends(g, l, z, v, cs, as, r)

# LAW, open: a lane made the steps as since its call c. Then Native has some answers oks with which its run is this one: for each call d that the run from c with n steps comes to, the machine comes to d on the way as, or on
# a way that goes on from it; and when the run ends with nothing, with no memory or in a trap, so for this end. The answers are the same for both, since they decide which of the two there is. zh, vh, hh: where the lane is now
def Turns.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    @+as: Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o) -> Way(as, N.Prog.two(g), z, v, zh, vh, hh) ->
      Sigma<&2, &1, List<&2, Bool>, oks => Comes.all(g, x, l, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & Ends.all(g, x, l, z, v, cs, s, p, e, ws, o, n, as, oks)>
