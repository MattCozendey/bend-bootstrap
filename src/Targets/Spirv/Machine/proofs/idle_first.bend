import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./assign.bend as A
import ./board_text.bend as Bt
import ./lets.bend as L
import ./rooms.bend as Ro
import ./takes_text.bend as X
import ./takes.bend as Tk
import ./takes_run.bend as Tr

# Nobody offers and nobody is free
# ================================
#
# Then a lane that has read the board gives nothing and takes nothing, whatever its own old board says (X.Works of ./takes_text.bend).

def Xs() -> Data:
  List<&2, U32>

# no lane that counts shows anything
def Calm(xs: Xs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2({U32.and(x, 29) == 0 : U32}, Calm(rest))

def calm.nth(n: Nat, xs: Xs(), h: Calm(xs)) -> {U32.and(Gr.Nth(n, xs), 29) == 0 : U32}:
  match n xs h:
    case +n Nil{} _:
      %Equal.sym(U32, Gr.Nth(n, Nil{}), 0, A.nth.nil(n)) : {U32.and(_, 29) == 0 : U32}
      {==}
    case 0n Con{+x, _} Tuple{a, _}:
      a
    case 1n+n Con{_, rest} Tuple{_, b}:
      calm.nth(n, rest, b)

def nothing(+xs: Xs(), +l: Nat, +h: Calm(xs)) -> K.P2({A.Free(Gr.Nth(l, xs)) == False{} : Bool}, {A.Open(Gr.Nth(l, xs)) == 0n : Nat}):
  Tk.quiet(Gr.Nth(l, xs), (%Equal.sym(U32, U32.and(Gr.Nth(l, xs), 29), 0, calm.nth(l, xs, h)) : {U32.is_ne(_, 0) == False{} : Bool}; {==}))

# what it knows. e: its epoch. w: the word of its own board
def Reader(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +w: U32) -> Data:
  K.P2(K.P2(A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), K.P2(A.Yes(Nat.is_lt(l, 64n)), Calm(xs))), K.P2(K.P2(Bt.Knows(vs, bs, two, l, b, e), Bt.Board.read(vs, xs)), K.P2(K.P2(Bt.Vars.has(vs, G.Fc(), 0), Bt.Vars.has(vs, G.Aside(), 0)), K.P2(Bt.Shown(xs, 0n, bs, two, b, e), Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w)))))

def stays.if(+q: Bool, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +xs: Xs(), +e: {q == False{} : Bool}, x: X.Outcome(q, vs, bs, bs, two, l, b, 0n, xs)) -> X.Stays(vs, bs, bs, l, 0n, xs):
  (%e : X.Outcome(_, vs, bs, bs, two, l, b, 0n, xs); x)

def no.right(q: Bool) -> {q && False{} == False{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def goes.not(+xs: Xs(), +l: Nat, +nf: {A.Free(Gr.Nth(l, xs)) == False{} : Bool}) -> {X.Goes(xs, l, 0) == False{} : Bool}:
  +q = Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs))
  +z = U32.is_ne(U32.or(Gr.U(l), 0), 0)
  %Equal.sym(Bool, A.Free(Gr.Nth(l, xs)), False{}, nf) : {z && (_ && q) == False{} : Bool}
  no.right(z)

def stays.of(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +w: U32, +y: Reader(vs, bs, two, l, b, e, xs, w)) -> X.Stays(vs, bs, bs, l, 0n, xs):
  match y:
    case Tuple{Tuple{+len, Tuple{+l64, +ca}}, Tuple{Tuple{+k, +bo}, Tuple{Tuple{+fc, +ap}, Tuple{+sh, +hw}}}}:
      +no = nothing(xs, l, ca)
      +nf = K.p2.fst({A.Free(Gr.Nth(l, xs)) == False{} : Bool}, {A.Open(Gr.Nth(l, xs)) == 0n : Nat}, no)
      +op = K.p2.snd({A.Free(Gr.Nth(l, xs)) == False{} : Bool}, {A.Open(Gr.Nth(l, xs)) == 0n : Nat}, no)
      stays.if(X.Goes(xs, l, 0), vs, bs, two, l, b, xs, goes.not(xs, l, nf),
        Tr.works()(vs)(bs)(bs)(two)(l)(b)(e)(xs)(0n)(0)(w)(len)(l64)((%Equal.sym(Nat, A.Open(Gr.Nth(l, xs)), 0n, op) : A.Yes(Nat.is_le(_, 4n)); {==}))((%Equal.sym(Bool, A.Free(Gr.Nth(l, xs)), False{}, nf) : {_ && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}; {==}))(k)(bo)(fc)(ap)(sh)(hw)((%Equal.sym(Nat, A.Gives(xs, l), 0n, Tk.none.given(xs, l, op)) : {Bt.Marked(_, 0n, bs, two, l) == Some{bs} : Maybe<&2, Mm.Buffers>}; {==})))

def stays.ws(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), x: X.Stays(vs, bs, bs, l, 0n, xs)) -> Xs():
  match x:
    case (+ws, (_, (_, _))):
      ws

def stays.run(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), x: X.Stays(vs, bs, bs, l, 0n, xs)) -> {Me.Code.run(G.Group.slice(X.First()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{stays.ws(vs, bs, l, xs, x), bs}} : Maybe<&2, Me.St>}:
  match x:
    case (+ws, (run, (_, _))):
      run

def stays.fc(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), x: X.Stays(vs, bs, bs, l, 0n, xs)) -> Bt.Vars.has(stays.ws(vs, bs, l, xs, x), G.Fc(), Gr.U(A.Gives(xs, l))):
  match x:
    case (+ws, (_, (fc, _))):
      fc

def stays.keep(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), x: X.Stays(vs, bs, bs, l, 0n, xs), +i: U32, +v: U32, h: Bt.Vars.has(vs, i, v), g: {Bt.Numbers.has(X.First.vars(), i) == False{} : Bool}) -> Bt.Vars.has(stays.ws(vs, bs, l, xs, x), i, v):
  match x:
    case (+ws, (_, (_, but))):
      L.keep.one(X.First.vars(), vs, ws, i, v, but, h, g)

def stays.keeps(kp: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +w: U32, +y: Reader(vs, bs, two, l, b, e, xs, w), hk: L.Has.all(kp, vs), hn: L.Sets.not(kp, X.First.vars())) -> L.Has.all(kp, stays.ws(vs, bs, l, xs, stays.of(vs, bs, two, l, b, e, xs, w, y))):
  match kp hk hn:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +v}, +rest} Tuple{x, more} Tuple{z, mores}:
      (stays.keep(vs, bs, l, xs, stays.of(vs, bs, two, l, b, e, xs, w, y), i, v, x, z), stays.keeps(rest, vs, bs, two, l, b, e, xs, w, y, more, mores))

# THE FIRST PART OF Work.start CHANGES NOTHING THAT COUNTS. kp: what it knew before
def First.calm(+kp: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +l: Nat) -> Data:
  Sigma<&2, &2, Xs(), ws => K.P2({Me.Code.run(G.Group.slice(X.First()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}, K.P2(L.Room(ws), K.P2(Bt.Vars.has(ws, G.Fc(), 0), L.Has.all(kp, ws))))>

def calm(+kp: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +w: U32, +r: L.Room(vs), +y: Reader(vs, bs, two, l, b, e, xs, w), +ca: Calm(xs), +hk: L.Has.all(kp, vs), +hn: L.Sets.not(kp, X.First.vars())) -> First.calm(kp, vs, bs, l):
  +ws = stays.ws(vs, bs, l, xs, stays.of(vs, bs, two, l, b, e, xs, w, y))
  +run = stays.run(vs, bs, l, xs, stays.of(vs, bs, two, l, b, e, xs, w, y))
  +op = K.p2.snd({A.Free(Gr.Nth(l, xs)) == False{} : Bool}, {A.Open(Gr.Nth(l, xs)) == 0n : Nat}, nothing(xs, l, ca))
  (ws, (run, (Ro.room(G.Group.slice(X.First()), Gr.U(l), 0, 0, vs, bs, ws, bs, r, run), ((%Tk.none.given(xs, l, op) : Bt.Vars.has(ws, G.Fc(), Gr.U(_)); stays.fc(vs, bs, l, xs, stays.of(vs, bs, two, l, b, e, xs, w, y))), stays.keeps(kp, vs, bs, two, l, b, e, xs, w, y, hk, hn)))))
