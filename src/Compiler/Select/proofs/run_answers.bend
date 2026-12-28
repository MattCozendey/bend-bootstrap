# selection: the turns of a run, one after the other
# ==================================================
#
# How the ends of turns make the end of a run, in both languages.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./spec.bend as Sp
import ./sim_good.bend as Sg
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_words.bend as Wo
import ./run_flow.bend as Rf
import ./run_goes.bend as Rg
import ./run_open.bend as Op
import ./run_input.bend as Ri
import ./run_turn.bend as Tu

# A request before the rest
# -------------------------

def after.said(+q: List<&2, Word(8n)>, e: Nt.End) -> {Sp.End.said(Nt.End.after(q, e)) == Nt.End.after(q, Sp.End.said(e)) : Nt.End}:
  match e:
    case Nt.End.halt{+qs, +out}:
      {==}
    case Nt.End.yield{+qs}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

def after.is(+q: List<&2, Word(8n)>, e: Nt.End) -> {Sp.End.is_said(Nt.End.after(q, e)) == Sp.End.is_said(e) : Bool}:
  match e:
    case Nt.End.halt{+qs, +out}:
      {==}
    case Nt.End.yield{+qs}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

# what is said needs no more steps
def said.more(e: Nt.End, h: {Sp.End.is_said(e) == True{} : Bool}) -> {Rf.End.is_more(Sp.End.said(e)) == False{} : Bool}:
  match e:
    case Nt.End.halt{+qs, +out}:
      {==}
    case Nt.End.yield{+qs}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      K.ff({Rf.End.is_more(Sp.End.said(Nt.End.more{})) == False{} : Bool}, h)

# the first turn asks q after m steps, and the rest ends with e, with m2 steps for each turn
def turns.lift(+bs: List<&2, Fl.Block>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +q: List<&2, Word(8n)>, +k: Fl.Val, +e: Nt.End, +m: Nat, +m2: Nat, +a: {Fs.Flow.turn(m, bs, f, i) == Fs.Turn.ask{q, k} : Fs.Turn}, +b: {Fs.Flow.turns(rest, Fs.Flow.turn(m2, bs, Some{k}, r), m2, bs) == e : Nt.End}, no: {Rf.End.is_more(e) == False{} : Bool}) ->
  {Fs.Flow.turns(Con{r, rest}, Fs.Flow.turn(Nat.add(m, m2), bs, f, i), Nat.add(m, m2), bs) == Nt.End.after(q, e) : Nt.End}:
  %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(m, m2), bs, f, i), Fs.Turn.ask{q, k}, Equal.trans(Fs.Turn, Fs.Flow.turn(Nat.add(m, m2), bs, f, i), Fs.Flow.turn(m, bs, f, i), Fs.Turn.ask{q, k}, Rf.turn.stays(m, m2, bs, f, i, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, bs, f, i), Fs.Turn.ask{q, k}, a) : {Rf.Turn.is_more(_) == False{} : Bool}; {==})), a)) :
    {Fs.Flow.turns(Con{r, rest}, _, Nat.add(m, m2), bs) == Nt.End.after(q, e) : Nt.End}
  %K.add.comm(m2, m) : {Nt.End.after(q, Fs.Flow.turns(rest, Fs.Flow.turn(_, bs, Some{k}, r), _, bs)) == Nt.End.after(q, e) : Nt.End}
  Equal.cong(Nt.End, Nt.End, z => Nt.End.after(q, z), Fs.Flow.turns(rest, Fs.Flow.turn(Nat.add(m2, m), bs, Some{k}, r), Nat.add(m2, m), bs), e,
    Equal.trans(Nt.End, Fs.Flow.turns(rest, Fs.Flow.turn(Nat.add(m2, m), bs, Some{k}, r), Nat.add(m2, m), bs), Fs.Flow.turns(rest, Fs.Flow.turn(m2, bs, Some{k}, r), m2, bs), e, Rf.flow.stays(m2, m, bs, Some{k}, r, rest, (%Equal.sym(Nt.End, Fs.Flow.turns(rest, Fs.Flow.turn(m2, bs, Some{k}, r), m2, bs), e, b) : {Rf.End.is_more(_) == False{} : Bool}; no)), b))

# By the steps of the low language
# --------------------------------

# what the end e of a run in the low language says, Flow says too with some number of steps
def Says(+bs: List<&2, Fl.Block>, +rs: List<&2, List<&2, Word(8n)>>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +e: Nt.End) -> Data:
  Gc.Alt(Hp.Ex(Nat, m => {Fs.Flow.turns(rs, Fs.Flow.turn(m, bs, f, i), m, bs) == Nt.End.wrong{} : Nt.End}), Gc.Alt({e == Nt.End.more{} : Nt.End}, Gc.Alt({e == Nt.End.memory{} : Nt.End},
    Hp.Ex(Nat, m => Gc.And({Fs.Flow.turns(rs, Fs.Flow.turn(m, bs, f, i), m, bs) == Sp.End.said(e) : Nt.End}, {Sp.End.is_said(e) == True{} : Bool})))))

def says.said(+bs: List<&2, Fl.Block>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +q: List<&2, Word(8n)>, +k: Fl.Val, +m: Nat, +a: {Fs.Flow.turn(m, bs, f, i) == Fs.Turn.ask{q, k} : Fs.Turn}, +e: Nt.End, +m2: Nat, g: {Fs.Flow.turns(rest, Fs.Flow.turn(m2, bs, Some{k}, r), m2, bs) == Sp.End.said(e) : Nt.End}, +said: {Sp.End.is_said(e) == True{} : Bool}) -> Says(bs, Con{r, rest}, f, i, Nt.End.after(q, e)):
  Inr{Inr{Inr{(Nat.add(m, m2), ((%Equal.sym(Nt.End, Sp.End.said(Nt.End.after(q, e)), Nt.End.after(q, Sp.End.said(e)), after.said(q, e)) : {Fs.Flow.turns(Con{r, rest}, Fs.Flow.turn(Nat.add(m, m2), bs, f, i), Nat.add(m, m2), bs) == _ : Nt.End}; turns.lift(bs, f, i, r, rest, q, k, Sp.End.said(e), m, m2, a, g, said.more(e, said))),
    (%Equal.sym(Bool, Sp.End.is_said(Nt.End.after(q, e)), Sp.End.is_said(e), after.is(q, e)) : {_ == True{} : Bool}; said)))}}}

# the first turn asks q, and e is the end of the rest
def says.after(+bs: List<&2, Fl.Block>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +q: List<&2, Word(8n)>, +k: Fl.Val, +m: Nat, +a: {Fs.Flow.turn(m, bs, f, i) == Fs.Turn.ask{q, k} : Fs.Turn}, +e: Nt.End, h: Says(bs, rest, Some{k}, r, e)) -> Says(bs, Con{r, rest}, f, i, Nt.End.after(q, e)):
  match h:
    case Inl{Tuple{+m2, w}}:
      Inl{(Nat.add(m, m2), turns.lift(bs, f, i, r, rest, q, k, Nt.End.wrong{}, m, m2, a, w, {==}))}
    case Inr{Inl{g}}:
      Inr{Inl{Equal.cong(Nt.End, Nt.End, z => Nt.End.after(q, z), e, Nt.End.more{}, g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{Equal.cong(Nt.End, Nt.End, z => Nt.End.after(q, z), e, Nt.End.memory{}, g)}}}
    case Inr{Inr{Inr{Tuple{+m2, Tuple{g, said}}}}}:
      says.said(bs, r, rest, f, i, q, k, m, a, e, m2, g, said)

# By the steps of Flow
# --------------------

# a run of n steps ends with e, which is what Flow says, z, once it has b steps; or it ends for
# want of memory
def Goes(+q: Gc.Lim, +z: Nt.End, +e: Nt.End, +n: Nat, +b: Nat) -> Data:
  Gc.Alt(Gc.And({e == Nt.End.more{} : Nt.End}, Gc.Lt(n, b)), Gc.Alt(Gc.And({e == Nt.End.memory{} : Nt.End}, {Hp.Lim.is_none(q) == True{} : Bool}), {Sp.End.said(e) == z : Nt.End}))

def goes.after(+q: Gc.Lim, +a: List<&2, Word(8n)>, +z: Nt.End, +e: Nt.End, +n: Nat, +b: Nat, +c: Nat, h: Goes(q, z, e, n, c)) -> Goes(q, Nt.End.after(a, z), Nt.End.after(a, e), n, Nat.add(b, c)):
  match h:
    case Inl{Tuple{g, lt}}:
      Inl{(Equal.cong(Nt.End, Nt.End, y => Nt.End.after(a, y), e, Nt.End.more{}, g), K.lt.le.lt(n, c, Nat.add(b, c), lt, L.le.up(b, c)))}
    case Inr{Inl{Tuple{g, none}}}:
      Inr{Inl{(Equal.cong(Nt.End, Nt.End, y => Nt.End.after(a, y), e, Nt.End.memory{}, g), none)}}
    case Inr{Inr{g}}:
      Inr{Inr{Equal.trans(Nt.End, Sp.End.said(Nt.End.after(a, e)), Nt.End.after(a, Sp.End.said(e)), Nt.End.after(a, z), after.said(a, e), Equal.cong(Nt.End, Nt.End, y => Nt.End.after(a, y), Sp.End.said(e), z, g))}}

# What is known of the memory
# ---------------------------

# it allows for w words in each state of Flow, and for the inputs is
def Known(q: Gc.Lim, +w: Nat, +is0: List<&2, List<&2, Word(8n)>>) -> Data:
  match q:
    case Gc.Lim.none{}:
      Unit
    case Gc.Lim.most{+l, +k}:
      Gc.And(Gc.Le(w, l), Gc.And(Gc.Le(Fs.Inputs.room(is0), k), Ss.T(Nt.Nat.fits(Fs.Inputs.room(is0)))))

def known.rest(q: Gc.Lim, +w: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, h: Known(q, w, Con{r, rest})) -> Known(q, w, rest):
  match q h:
    case Gc.Lim.none{} _:
      Unit{}
    case Gc.Lim.most{+l, +k} Tuple{le, Tuple{room, fits}}:
      +m = Rf.max.r(Fs.Input.room(r), Fs.Inputs.room(rest))
      (le, (K.le.trans(Fs.Inputs.room(rest), Nat.max(Fs.Input.room(r), Fs.Inputs.room(rest)), k, m, room), Sg.fits.less(Fs.Inputs.room(rest), Nat.max(Fs.Input.room(r), Fs.Inputs.room(rest)), m, fits)))

def double(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, z => 2n+z, Nat.double(p), Nat.add(p, p), double(p))

# the host asks for the words that Prog.room counts for an input
def input.room(+n: Nat) -> {Nat.add(Nat.double(n), Nt.Byte.words(n)) == Gc.Alloc.words(n) : Nat}:
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), double(n)) : {Nat.add(_, Nt.Byte.words(n)) == Gc.Alloc.words(n) : Nat}
  K.add.comm(Nat.add(n, n), Nt.Byte.words(n))

def len.room(+n: Nat) -> Gc.Le(n, Nat.add(Nat.double(n), Nt.Byte.words(n))):
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), double(n)) : Gc.Le(n, Nat.add(_, Nt.Byte.words(n)))
  L.lin([n, Nt.Byte.words(n)], L.V{0n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, Nil{}, Unit{}, {==})

def known.input(q: Gc.Lim, +w: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, h: Known(q, w, Con{i, rs}), few: Gc.Le(Gc.Tree.words(Op.Next.tree(f)), w)) -> Ri.Lim.input(q, f, i):
  match q h:
    case Gc.Lim.none{} _:
      Unit{}
    case Gc.Lim.most{+l, +k} Tuple{le, Tuple{room, fits}}:
      +m = Rf.max.l(Fs.Input.room(i), Fs.Inputs.room(rs))
      (Sg.fits.less(List.length(&2, Word(8n), i), Nat.max(Fs.Input.room(i), Fs.Inputs.room(rs)), K.le.trans(List.length(&2, Word(8n), i), Fs.Input.room(i), Nat.max(Fs.Input.room(i), Fs.Inputs.room(rs)), len.room(List.length(&2, Word(8n), i)), m), fits),
        (K.le.trans(Gc.Tree.words(Op.Next.tree(f)), w, l, few, le), (%input.room(List.length(&2, Word(8n), i)) : Gc.Le(_, k); K.le.trans(Fs.Input.room(i), Nat.max(Fs.Input.room(i), Fs.Inputs.room(rs)), k, m, room))))

# the function that waits is among the words of the turn that calls it
def next.words(f: Maybe<&2, Fl.Val>, +bs: List<&2, Fl.Block>, +i: List<&2, Word(8n)>, +j: Nat, +w: Nat, good: Ss.T(Op.Next.is_good(f)), ww: Gc.Le(Fs.Turn.words(1n+j, bs, f, i), w)) -> Gc.Le(Gc.Tree.words(Op.Next.tree(f)), w):
  match f:
    case None{}:
      K.le.of_zero(w)
    case Some{+k}:
      +s = {Fs.Turn.start(Some{k}, i) : Fl.State}
      %Equal.sym(Nat, Gc.Tree.words(Re.Tree.of(k)), Fs.Val.words(k, False{}), Wo.value(k, K.and.r(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good))) : Gc.Le(_, w)
      K.le.trans(Fs.Val.words(k, False{}), Fs.State.words(s), w, L.lin([Fs.Val.words(k, False{}), Fs.Val.words(Fs.Bytes.val(i), False{})], L.V{0n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.C{0n}}, Nil{}, Unit{}, {==}),
        K.le.trans(Fs.State.words(s), Fs.Turn.words(1n+j, bs, Some{k}, i), w, Rf.max.l(Fs.State.words(s), Fs.Run.words(j, bs, Fl.State.step(bs, s))), ww))

# Enough steps
# ------------

def Turn.bound(+x: Ss.Fix, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +m: Nat) -> Nat:
  Tu.Bound(x, i, m, Fl.State.run(m, Ss.Fix.bs(x), Fl.Step.next{Fs.Turn.start(f, i)}))

# for the turns after one that ended with t
def Turns.bound(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, +x: Ss.Fix, +m: Nat) -> Nat:
  match rs t:
    case Con{+r, rest} Fs.Turn.ask{_, +k}:
      Nat.add(Turn.bound(x, Some{k}, r, m), Turns.bound(rest, Fs.Flow.turn(m, Ss.Fix.bs(x), Some{k}, r), x, m))
    case _ _:
      0n
