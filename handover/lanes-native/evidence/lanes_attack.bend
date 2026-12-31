# lanes: wrong machines that the statement refuses. Each def proves that the thing does not exist
import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./run_flow.bend as Rf
import ./sim_spec.bend as Ss
import ./lanes_spec.bend as L
import ./lanes_calls.bend as C
import ./lanes_proof.bend as P
import ./lanes_case.bend as X

def Tree.is_cell(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.cell{_, _, _}:
      True{}
    case _:
      False{}

# the item i of the list z
def Tree.item(z: Gc.Tree, i: Nat) -> Gc.Tree:
  match z i:
    case Gc.Tree.con{x, _} 0n:
      x
    case Gc.Tree.con{_, rest} 1n+p:
      Tree.item(rest, p)
    case _ _:
      Gc.Tree.nil{}

def Tree.inside(z: Gc.Tree) -> Gc.Tree:
  match z:
    case Gc.Tree.cell{_, _, xs}:
      xs
    case _:
      Gc.Tree.nil{}

def Tree.is_one(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.leaf{Nt.Wd.nat{1n}}:
      True{}
    case _:
      False{}

def item.not(+i: Nat, -y: Gc.Tree, -z: Gc.Tree, e: {y == z : Gc.Tree}, h: {Tree.is_cell(Tree.item(y, i)) == False{} : Bool}, g: {Tree.is_cell(Tree.item(z, i)) == True{} : Bool}) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, Tree.is_cell(Tree.item(y, i)), True{}, Equal.sym(Bool, Tree.is_cell(Tree.item(y, i)), False{}, h),
    Equal.trans(Bool, Tree.is_cell(Tree.item(y, i)), Tree.is_cell(Tree.item(z, i)), True{}, Equal.cong(Gc.Tree, Bool, t => Tree.is_cell(Tree.item(t, i)), y, z, e), g)))

# the call that the owner goes on with after the outer fork, with its real value 1 in the frame
def Next() -> Ss.Call:
  L.Fork.next(X.Outer())

# 1. THE VALUE IN ANOTHER HOLE: the pair goes to the place of the first value, and the first value to the frame
def Hole.wrong() -> X.Wds():
  Nt.Mem.put([X.Hdr(3n, 6n), X.Fr(2n), X.Pr(28n)], X.H4(), 6n)

def hole.no(h: L.At.is(X.Has, X.Back(X.Hdr(3n, 6n), X.N1(), X.Fr(6n), X.St(Hole.wrong(), 9n)), Next())) -> Empty:
  (_, (_, (e, _))) = h
  item.not(0n, X.Read(24n, Hole.wrong(), [X.N1(), X.Fr(6n)]), Ss.Call.trees(Next()), e, {==}, {==})

# 2. A CELL THAT WAS USED AGAIN: other words are where the pair of the helper was
def Again() -> X.Wds():
  Nt.Mem.put([Nt.Wd.nat{0n}, X.N1()], X.M2(), 28n)

def first.not(-y: Gc.Tree, -z: Gc.Tree, e: {y == z : Gc.Tree}, h: {Tree.is_one(Tree.item(Tree.inside(Tree.item(y, 0n)), 0n)) == False{} : Bool}, g: {Tree.is_one(Tree.item(Tree.inside(Tree.item(z, 0n)), 0n)) == True{} : Bool}) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, Tree.is_one(Tree.item(Tree.inside(Tree.item(y, 0n)), 0n)), True{}, Equal.sym(Bool, Tree.is_one(Tree.item(Tree.inside(Tree.item(y, 0n)), 0n)), False{}, h),
    Equal.trans(Bool, Tree.is_one(Tree.item(Tree.inside(Tree.item(y, 0n)), 0n)), Tree.is_one(Tree.item(Tree.inside(Tree.item(z, 0n)), 0n)), True{},
      Equal.cong(Gc.Tree, Bool, t => Tree.is_one(Tree.item(Tree.inside(Tree.item(t, 0n)), 0n)), y, z, e), g)))

def again.no(h: L.At.is(X.Has, X.Back(X.Hdr(3n, 6n), X.Pr(28n), X.Fr(6n), X.St(Again(), 9n)), Next())) -> Empty:
  (_, (_, (e, _))) = h
  first.not(X.Read(24n, Again(), [X.Pr(28n), X.Fr(6n)]), Ss.Call.trees(Next()), e, {==}, {==})

# 3. THE FRAME WITH A HOLE: the owner goes on with the frame of the helper in place of its own
def gap.not(-y: Gc.Tree, -z: Gc.Tree, e: {y == z : Gc.Tree}, h: {Tree.is_one(Tree.item(Tree.inside(Tree.item(y, 1n)), 2n)) == False{} : Bool}, g: {Tree.is_one(Tree.item(Tree.inside(Tree.item(z, 1n)), 2n)) == True{} : Bool}) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, Tree.is_one(Tree.item(Tree.inside(Tree.item(y, 1n)), 2n)), True{}, Equal.sym(Bool, Tree.is_one(Tree.item(Tree.inside(Tree.item(y, 1n)), 2n)), False{}, h),
    Equal.trans(Bool, Tree.is_one(Tree.item(Tree.inside(Tree.item(y, 1n)), 2n)), Tree.is_one(Tree.item(Tree.inside(Tree.item(z, 1n)), 2n)), True{},
      Equal.cong(Gc.Tree, Bool, t => Tree.is_one(Tree.item(Tree.inside(Tree.item(t, 1n)), 2n)), y, z, e), g)))

def gap.no(h: L.At.is(X.Has, X.Back(X.Hdr(3n, 6n), X.Pr(28n), X.Fr(20n), X.St(X.M2(), 9n)), Next())) -> Empty:
  (_, (_, (e, _))) = h
  gap.not(X.Read(24n, X.M2(), [X.Pr(28n), X.Fr(20n)]), Ss.Call.trees(Next()), e, {==}, {==})

# 4. ANOTHER CALL'S VALUE, AND ANY CHOICE: every trace of this program that ends, with any helpers, gives (1, (1, 1))
def End.val(s: Fl.Step) -> Fl.Val:
  match s:
    case Fl.Step.done{v}:
      v
    case _:
      Fl.Val.nil{}

def Whole() -> Fl.Val:
  Fl.Val.tup{Bk.Quan.Q1{}, X.One(), X.Two()}

def First() -> Fl.Step:
  Ss.Call.step(X.Blocks(), X.Run(1n, Nil{}))

def known() -> {Fl.State.run(20n, X.Blocks(), First()) == Fl.Step.done{Whole()} : Fl.Step}:
  {==}

def same.end(+n: Nat, +s: Fl.Step, +over: {Rf.is_next(s) == False{} : Bool}, +e: {Fl.State.run(n, X.Blocks(), First()) == s : Fl.Step}) -> {s == Fl.Step.done{Whole()} : Fl.Step}:
  Equal.trans(Fl.Step, s, Fl.State.run(n, X.Blocks(), First()), Fl.Step.done{Whole()}, Equal.sym(Fl.Step, Fl.State.run(n, X.Blocks(), First()), s, e),
    Rf.run.same(n, 20n, X.Blocks(), First(), (%Equal.sym(Fl.Step, Fl.State.run(n, X.Blocks(), First()), s, e) : {Rf.is_next(_) == False{} : Bool}; over), {==}))

def is_wrong(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

def only.of(+v: Fl.Val, h: P.Gone(X.Blocks(), X.Run(1n, Nil{}), Ss.Call.done{v})) -> {v == Whole() : Fl.Val}:
  match h:
    case Inl{Tuple{+n, +e}}:
      K.ft({v == Whole() : Fl.Val}, Equal.cong(Fl.Step, Bool, s => is_wrong(s), Fl.Step.wrong{}, Fl.Step.done{Whole()}, same.end(n, Fl.Step.wrong{}, {==}, e)))
    case Inr{Tuple{+n, +e}}:
      Equal.cong(Fl.Step, Fl.Val, s => End.val(s), Fl.Step.done{v}, Fl.Step.done{Whole()}, same.end(n, Fl.Step.done{v}, {==}, e))

def only.fst(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, -a: L.At, +v: Fl.Val, h: P.Answer(Has, X.Blocks(), a, X.Run(1n, Nil{}), v)) -> {v == Whole() : Fl.Val}:
  (_, g) = h
  only.of(v, g)

def only(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, +ns: List<&2, Nt.Fun>, +t: L.Trace, +a: L.At, +v: Fl.Val, runs: L.Trace.is(Has, X.Blocks(), ns, t, a, X.Run(1n, Nil{}), Nil{}),
  ends: {L.Trace.call(t, X.Run(1n, Nil{})) == Ss.Call.done{v} : Ss.Call}) -> {v == Whole() : Fl.Val}:
  only.fst(Has, L.Trace.at(t, a), v, L.lanes_give_the_answer_of_one_lane(Has, X.Blocks(), ns, t, a, X.Run(1n, Nil{}), v, runs, ends))

# 5. TWICE, OR TOO LATE: after it took the value the owner is not where the value of the first call came back, and at the
# frame 6 it is no more in the call beside: so it can not take this value again, or for a frame that it has left
def Call.no(c: Ss.Call) -> Nat:
  match c:
    case Ss.Call.block{Nt.Fn.def{_, _, u}, _, _, _}:
      u
    case _:
      0n

def twice.no(e: {Next() == L.Fork.back(X.Outer()) : Ss.Call}) -> Empty:
  K.ff(Empty, Equal.cong(Ss.Call, Bool, c => Nat.is_eq(Call.no(c), 3n), Next(), L.Fork.back(X.Outer()), e))

def left.no(e: {Next() == L.Fork.late(X.Outer()) : Ss.Call}) -> Empty:
  K.ff(Empty, Equal.cong(Ss.Call, Bool, c => Nat.is_eq(Call.no(c), 4n), Next(), L.Fork.late(X.Outer()), e))

# 6. AN ARRAY WORD: a word of a flat array never crosses, whatever value it is said to hold
def array.no(+y: Fl.Val, +o: Ss.Go, +m: X.Wds(), +gs: X.Wds(), h: L.Crosses(L.At{o, [Nt.Wd.arr{8n, 0n, 1n, False{}}], Nt.State{m, gs, 1n, 1n, Nil{}}}, Fl.Val.ctor{Nil{}, Fl.Val.con{y, Fl.Val.nil{}}})) -> Empty:
  (_, e) = h
  e
