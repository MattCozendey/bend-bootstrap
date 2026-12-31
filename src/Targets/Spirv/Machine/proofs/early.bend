import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./early_text.bend as X

# Early is a computation
# ======================

# its questions, after At.need is written
def Tail(+little: Bool, +no: Bool, +new: Bool, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +need: U32, +short: U32, +full: U32) -> Maybe<&2, R.State>:
  Maybe.bind(&2, R.State, R.State, Bool.pick(Maybe<&2, R.State>, U32.is_ne(Me.Bit(little), 0), Maybe.bind(&2, R.State, R.State, Bool.pick(Maybe<&2, R.State>, U32.is_ne(Me.Bit(no), 0), Some{R.State{[V.Fact{G.Wish(), A.Num{1}}], X.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)}}, Maybe.bind(&2, R.State, R.State, Maybe.bind(&2, R.State, R.State, Bool.pick(Maybe<&2, R.State>, U32.is_ne(Me.Bit(no), 0), Some{R.State{Nil{}, X.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, 1)}}, Maybe.bind(&2, R.State, R.State, Bool.pick(Maybe<&2, R.State>, U32.is_ne(Me.Bit(new), 0), Some{R.State{Nil{}, X.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, 1, full)}}, Some{R.State{Nil{}, X.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)}}), +z => Some{R.State{R.State.us(z), R.State.ps(z)}})), +z => Some{R.State{R.State.us(z), R.State.ps(z)}}), +z => Some{R.State{R.State.us(z), R.State.ps(z)}})), +z => Some{R.State{R.State.us(z), R.State.ps(z)}}), Some{R.State{Nil{}, X.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)}}), +z => Some{R.State{R.State.us(z), R.State.ps(z)}})

def tail(little: Bool, no: Bool, new: Bool, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +need: U32, +short: U32, +full: U32) -> {Tail(little, no, new, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full) == Some{X.After.of(little, no, new, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)} : Maybe<&2, R.State>}:
  match little no new:
    case False{} _ _:
      {==}
    case True{} True{} _:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}

def goes(+s: U32, +links: Nat, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +old: U32, +short: U32, +full: U32) -> {R.Go(G.Early(), Nil{}, X.Facts(s, piece), X.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, old, short, full), X.Areas(links)) == Some{X.After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full)} : Maybe<&2, R.State>}:
  +need = X.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece)
  tail(U32.is_ge(need, all), U32.is_eq(short, 3), U32.is_eq(short, 0), top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)

def proven() -> X.Earlies():
  +vs => +bs => +links => +s => +l => +top => +hp => +end => +start => +lim => +all => +used => +base => +many => +ground => +hole => +piece => +old => +short => +full => +i => +j => +fi => +r => +ha => +al => +mi =>
    R.go(G.Early(), l, Nil{}, vs, X.Facts(s, piece), X.Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, old, short, full), bs, X.After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full), X.Areas(links), s, i, j, r, fi, (ha, ({==}, (V.known(X.Facts(s, piece), vs, G.Base(), A.Num{s}, X.Areas(links), ha, {==}), al))), mi, goes(s, links, top, hp, end, start, lim, all, used, base, many, ground, hole, piece, old, short, full))
